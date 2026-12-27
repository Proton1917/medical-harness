//! 一次选择涵盖整组要求。高支能保留的极小解，须不含任何低支可行子集。
//! 证书反向以集合族的向上闭包核验，允许含去药条件等非单调的整方约束。
use super::{Diagram, Index, Node, Op, Zdd, compile_spec, describe_limit, volume};
use crate::{
    certificate, config,
    value::{Set, atom, list, number, strings},
};
use anyhow::{Context, Result, ensure};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::collections::{BTreeMap, HashMap, HashSet};

#[derive(Deserialize, Serialize, Debug)]
#[serde(deny_unknown_fields)]
pub struct World {
    pub id: String,
    /// 一项要求对应若干可选的药组，同组必须全取。
    pub needs: BTreeMap<String, Vec<Vec<String>>>,
    #[serde(default)]
    pub blocks: Vec<Vec<String>>,
}
#[derive(Deserialize, Serialize, Debug)]
#[serde(deny_unknown_fields)]
pub struct Problem {
    pub worlds: Vec<World>,
    #[serde(default)]
    pub blocks: Vec<Vec<String>>,
    #[serde(default)]
    pub items: Vec<String>,
    #[serde(default)]
    pub limit: Option<usize>,
    #[serde(default)]
    pub nth: Option<usize>,
}

impl Problem {
    pub(crate) fn validate(&self) -> Result<()> {
        self.spec().map(drop)
    }
    fn spec(&self) -> Result<Value> {
        let mut ids = HashSet::new();
        let mut available = Set::new();
        let mut order = vec![];
        let mut rules = json!({});
        ensure!(!self.worlds.is_empty(), "须先确定病史解释域非空");
        for item in &self.items {
            ensure!(available.insert(item.clone()), "选择号重复");
            order.push(item.clone());
        }
        let mut every = vec![];
        for (i, w) in self.worlds.iter().enumerate() {
            ensure!(!w.id.is_empty() && ids.insert(&w.id), "解释号空缺或重复");
            let mut matches = vec![];
            for (j, (goal, bundles)) in w.needs.iter().enumerate() {
                ensure!(!goal.is_empty(), "要求缺名");
                for b in bundles {
                    ensure!(
                        !b.is_empty() && b.iter().collect::<HashSet<_>>().len() == b.len(),
                        "药组为空或含有重复药位"
                    );
                    for k in b {
                        let name = atom(k);
                        if available.insert(name.to_string()) {
                            order.push(name.to_string());
                        }
                    }
                }
                let gate = format!("@g{i}.{j}");
                rules[&gate] = json!({"kind":"要求","any":bundles});
                matches.push(gate);
            }
            let deny = format!("@b{i}");
            let forbidden: Vec<_> = self.blocks.iter().chain(&w.blocks).collect();
            rules[&deny] = json!({"kind":"排除","any":forbidden});
            matches.push(format!("!{deny}"));
            let gate = format!("@w{i}");
            // 空的治疗依据不能产生任意选择。明示的停服、暂缓可以作为独立行动编码。
            let choices = if w.needs.is_empty() {
                vec![]
            } else {
                vec![matches]
            };
            rules[&gate] = json!({"kind":"整方","any":choices});
            every.push(gate);
        }
        ensure!(
            order
                .iter()
                .all(|s| !s.is_empty() && !s.starts_with(['!', '@'])),
            "选择号缺失或与内部判断号混用"
        );
        for clause in self
            .blocks
            .iter()
            .chain(self.worlds.iter().flat_map(|w| &w.blocks))
        {
            ensure!(
                clause.iter().all(|k| available.contains(atom(k))),
                "约束中有未声明的选择"
            );
        }
        rules["@some"] =
            json!({"kind":"至少一解","any":every.iter().map(|k|[k]).collect::<Vec<_>>()});
        rules["@every"] = json!({"kind":"每解共用","any":[every]});
        Ok(json!({"inputs":order,"rules":rules}))
    }
    pub(crate) fn accepts(&self, w: &World, chosen: &Set) -> bool {
        !w.needs.is_empty()
            && w.needs.values().all(|groups| {
                groups.iter().any(|a| {
                    a.iter()
                        .all(|k| chosen.contains(atom(k)) != k.starts_with('!'))
                })
            })
            && !self.blocks.iter().chain(&w.blocks).any(|clause| {
                clause
                    .iter()
                    .all(|t| chosen.contains(atom(t)) != t.starts_with('!'))
            })
    }
    pub fn explain(&self, chosen: &Set) -> Value {
        let mut out = json!({});
        for w in &self.worlds {
            let mut coverage = json!({});
            for (goal, bundles) in &w.needs {
                coverage[goal] = json!(
                    bundles
                        .iter()
                        .enumerate()
                        .filter_map(|(j, b)| b
                            .iter()
                            .all(|k| chosen.contains(atom(k)) != k.starts_with('!'))
                            .then_some(j))
                        .collect::<Vec<_>>()
                );
            }
            let failed: Vec<_> = self
                .blocks
                .iter()
                .chain(&w.blocks)
                .filter(|c| {
                    c.iter()
                        .all(|t| chosen.contains(atom(t)) != t.starts_with('!'))
                })
                .collect();
            out[&w.id] = json!({"meets":self.accepts(w,chosen),"uses":coverage,"blocked":failed});
        }
        out
    }
}

fn minima(nodes: &[Node], root: usize) -> Value {
    let mut z = Zdd::default();
    let mut roots = vec![0, 1];
    for &[i, lo, hi] in nodes.iter().take(root.saturating_sub(1)) {
        let keep = z.without(roots[hi], roots[lo]);
        roots.push(z.node(2 * i + 1, roots[lo], keep));
    }
    z.compact(roots[root])
}

impl Diagram {
    fn and(&mut self, a: usize, b: usize) -> usize {
        self.gate(Op::All, vec![a, b])
    }
    fn or(&mut self, a: usize, b: usize) -> usize {
        self.gate(Op::Any, vec![a, b])
    }
    fn not(&mut self, a: usize) -> usize {
        self.gate(Op::Not, vec![a])
    }
}

/// 从提交的零抑制族重建三种指示函数，依次是成员、含有某成员、严格含有某成员。
/// 至少有一位在后两张表中要单独处理，跳位只在零抑制族中表示未取。
struct Family<'a> {
    rows: &'a [Node],
    width: usize,
    d: Diagram,
    cache: HashMap<(usize, usize), [usize; 3]>,
}
impl Family<'_> {
    fn read(&mut self, u: usize, i: usize) -> Result<[usize; 3]> {
        if u == 0 {
            return Ok([0, 0, 0]);
        }
        if i == self.width {
            ensure!(u == 1, "药位越界");
            return Ok([1, 1, 0]);
        }
        if let Some(&a) = self.cache.get(&(u, i)) {
            return Ok(a);
        }
        let (lo, hi) = if u == 1 {
            (1, 0)
        } else {
            let [j, l, h] = self.rows[u - 2];
            ensure!(j % 2 == 1 && j / 2 >= i, "药位族中有否定或重复选择");
            if j / 2 == i { (l, h) } else { (u, 0) }
        };
        let [l, ll, ls] = self.read(lo, i + 1)?;
        let [h, hh, hs] = self.read(hi, i + 1)?;
        let either = self.d.or(ll, hh);
        let strict = self.d.or(ll, hs);
        let values = [
            self.d.split(i, l, h),
            self.d.split(i, ll, either),
            self.d.split(i, ls, strict),
        ];
        self.cache.insert((u, i), values);
        Ok(values)
    }
}

fn verify_minima(c: &Value, nodes: &[Node], u: usize, submitted: &Value) -> Result<()> {
    let index = Index::read(c, submitted)?;
    let mut live = HashSet::from([index.root]);
    let mut seen = HashSet::new();
    for (i, row) in index.nodes.iter().enumerate().rev() {
        ensure!(
            live.contains(&(i + 2)) && seen.insert(row),
            "极小族含孤立节点或重复分支"
        );
        live.extend([row[1], row[2]]);
    }
    let mut f = Family {
        rows: &index.nodes,
        width: index.keys.len(),
        d: Diagram::default(),
        cache: HashMap::new(),
    };
    for (j, &[i, l, h]) in nodes.iter().enumerate() {
        ensure!(f.d.split(i, l, h) == j + 2, "原图重复节点");
    }
    let [listed, covers, strict] = f.read(index.root, 0)?;
    let not_ok = f.d.not(u);
    let missed = f.d.not(covers);
    ensure!(f.d.and(listed, not_ok) == 0, "列入了不合条件的方案");
    ensure!(f.d.and(listed, strict) == 0, "所列方案含有可删部分");
    ensure!(f.d.and(u, missed) == 0, "尚有方案未被极小族覆盖");
    Ok(())
}

pub fn solve(p: &Problem, proof: Option<&Value>) -> Result<Value> {
    let spec = p.spec()?;
    let cert = if let Some(old) = proof {
        old["certificate"].clone()
    } else {
        compile_spec(&spec, &Set::new())?
    };
    certificate::check_diagram(&spec, &Set::new(), &cert)?;
    let nodes = Vec::<Node>::deserialize(&cert["nodes"])?;
    let limit = match p.limit {
        Some(x) => x,
        None => number(&config::json("diagram.json")?["display_limit"])?,
    };
    let mut cache: HashMap<usize, Value> = HashMap::new();
    let mut answer = |gate: &str, old: &Value| -> Result<Value> {
        let root = number(&cert["queries"][gate][1])?;
        if let Some(label) = cache.get(&root) {
            return Ok(label.clone());
        }
        let family = if proof.is_some() {
            old["family"].clone()
        } else {
            minima(&nodes, root)
        };
        verify_minima(&cert, &nodes, root, &family)?;
        let mut out = describe_limit(&cert, &family, limit)?;
        out["all_count"] =
            volume(&json!({"order":cert["order"],"nodes":cert["nodes"],"domain":root}))?.into();
        if let Some(i) = p.nth {
            let z = Index::read(&cert, &family)?;
            if z.counts[z.root].small().is_none_or(|n| i < n) {
                out["at"] = json!(z.at(i, false)?);
            }
        }
        out["root"] = root.into();
        cache.insert(root, out.clone());
        Ok(out)
    };
    let old = proof.unwrap_or(&Value::Null);
    let mut per = json!({});
    for (i, w) in p.worlds.iter().enumerate() {
        per[&w.id] = answer(&format!("@w{i}"), &old["by_world"][&w.id])?;
        if !per[&w.id]["one"].is_null() {
            ensure!(
                p.accepts(w, &strings(&per[&w.id]["one"])?),
                "原方义回代失败"
            );
        }
    }
    let every = answer("@every", &old["common"])?;
    let some = answer("@some", &old["possible"])?;
    let state = if every["root"] != 0 {
        "有共同方案"
    } else if p.worlds.iter().any(|w| per[&w.id]["root"] == 0) {
        "有解释缺少可行方案"
    } else {
        "逐份有解，不能共选"
    };
    let mut result = json!({"status":state,"order":list(&cert["order"])?,"by_world":per,"common":every,"possible":some});
    for k in ["common", "possible"] {
        let key = if p.nth.is_some() { "at" } else { "one" };
        if !result[k][key].is_null() {
            let chosen = strings(&result[k][key])?;
            result[k]["reason"] = p.explain(&chosen);
        }
    }
    result["certificate"] = cert;
    if let Some(p) = proof {
        ensure!(result == *p, "极小方案、计数或解释不符");
    }
    Ok(result)
}
pub fn query(req: &Value) -> Result<Value> {
    run(req, None)
}
pub fn verify(req: &Value, out: &Value) -> Result<()> {
    ensure!(
        run(req, Some(out)).context("整方核对")? == *out,
        "完整解读回不同"
    );
    Ok(())
}

pub fn selection(p: &Problem, out: &Value, q: &Value) -> Result<Value> {
    let v = q.as_object().context("指定方案须为对象")?;
    ensure!(
        v.keys()
            .all(|s| matches!(s.as_str(), "scope" | "world" | "index" | "chosen"))
            && v.contains_key("index") != v.contains_key("chosen"),
        "给完整序号或实际所选项之一"
    );
    let scope = if let Some(w) = q.get("world") {
        ensure!(!v.contains_key("scope"), "不能混用分支与全体");
        out["by_world"]
            .get(w.as_str().context("解释号")?)
            .context("未知解释号")?
    } else {
        let key = q
            .get("scope")
            .map(crate::value::string)
            .transpose()?
            .unwrap_or("common");
        ensure!(
            matches!(key, "common" | "possible"),
            "应指定 common 或 possible"
        );
        &out[key]
    };
    let u = number(&scope["root"])?;
    let cert = &out["certificate"];
    let chosen = if let Some(n) = q.get("index") {
        strings(&super::index::select(cert, u, n)?)?
    } else {
        strings(&q["chosen"])?
    };
    let rank = super::index::rank(cert, u, &chosen)?;
    if let Some(n) = &rank {
        ensure!(
            strings(&super::index::select(cert, u, &json!(n))?)? == chosen,
            "序号回读不符"
        );
    }
    Ok(
        json!({"all_count":scope["all_count"],"index":rank,"chosen":chosen,"accepted":rank.is_some(),"proof":p.explain(&chosen)}),
    )
}

fn run(request: &Value, proof: Option<&Value>) -> Result<Value> {
    let mut req = request.clone();
    let inspect = req
        .as_object_mut()
        .context("缺整方问题")?
        .shift_remove("inspect");
    let mut old = proof.cloned();
    if let Some(obj) = old.as_mut().and_then(Value::as_object_mut) {
        obj.shift_remove("inspection");
    }
    let p = Problem::deserialize(&req)?;
    let mut out = solve(&p, old.as_ref())?;
    if let Some(q) = inspect {
        out["inspection"] = selection(&p, &out, &q)?;
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn same_plan_not_same_reason() -> Result<()> {
        let case = json!({"worlds":[{"id":"a","needs":{"i":[["m"],["x"]]}},{"id":"b","needs":{"j":[["m"],["y"]]}}]});
        let mut out = query(&case)?;
        assert_eq!(out["common"]["minimal"], json!([["m"], ["x", "y"]]));
        assert_eq!(out["possible"]["minimal"], json!([["m"], ["x"], ["y"]]));
        verify(&case, &out)?;
        out["common"]["family"]["root"] = 0.into();
        assert!(verify(&case, &out).is_err());
        Ok(())
    }
    #[test]
    fn whole_plan_deletions() -> Result<()> {
        let case = json!({"worlds":[{"id":"a","needs":{"i":[["m"]]},"blocks":[["x","!y"],["y","!x"]]}],"items":["x","y"]});
        let out = query(&case)?;
        assert_eq!(out["common"]["minimal"], json!([["m"]]));
        assert_eq!(out["common"]["all_count"], "2");
        let mixed = json!({"worlds":[{"id":"a","needs":{"i":[["x"]]}},{"id":"b","needs":{"i":[["y"]]}}],"blocks":[["x","y"]]});
        let two = query(&mixed)?;
        assert_eq!(two["status"], "逐份有解，不能共选");
        Ok(())
    }
}
