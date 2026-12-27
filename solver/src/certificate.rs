//! 从原条件和提交的根号逐门核对。补证另用三值报告的真值函数判断，
//! 不调用二元图编译、补证求解或候选清单展开。

use anyhow::{Context, Result, ensure};
use serde::Deserialize;
use serde_json::Value;
use std::collections::{BTreeSet, HashMap, HashSet};

type Row = [usize; 3];

/// 统一把两端点放在表首。先检查全部索引及严格的变量次序，之后才沿边读表。
fn checked_nodes(raw: &Value, width: usize, family: bool) -> Result<Vec<Row>> {
    let mut rows = vec![[width, 0, 0], [width, 1, 1]];
    let mut seen = HashSet::new();
    for row in raw.as_array().context("缺少分叉表")? {
        let [k, l, h] = Row::deserialize(row)?;
        ensure!(
            l < rows.len() && h < rows.len() && k < rows[l][0].min(rows[h][0]),
            "分叉 {} 越界或次序错误",
            rows.len()
        );
        if family {
            ensure!(h != 0, "补证取值支为空族");
        } else {
            ensure!(
                l != h && seen.insert([k, l, h]),
                "冗余或重复的分叉 {}",
                rows.len()
            );
        }
        rows.push([k, l, h]);
    }
    Ok(rows)
}

fn reachable(nodes: &[Row], roots: &[usize]) -> Result<Vec<bool>> {
    let mut live = vec![false; nodes.len()];
    for &root in roots {
        ensure!(root < nodes.len(), "根号越界 {root}");
        live[root] = true;
    }
    for i in (2..nodes.len()).rev() {
        if live[i] {
            let [_, lo, hi] = nodes[i];
            live[lo] = true;
            live[hi] = true;
        }
    }
    Ok(live)
}

struct Gates {
    nodes: Vec<Row>,
    roots: std::vec::IntoIter<usize>,
    terms: HashMap<String, usize>,
    negations: HashSet<(usize, usize)>,
    checked: HashSet<(bool, Vec<usize>, usize)>,
}

impl Gates {
    fn take(&mut self) -> Result<usize> {
        self.roots.next().context("缺根号")
    }

    fn term(&mut self, literal: &str) -> Result<usize> {
        if let Some(&r) = self.terms.get(literal) {
            return Ok(r);
        }
        let base = literal
            .strip_prefix('!')
            .and_then(|t| self.terms.get(t))
            .copied()
            .with_context(|| format!("未知前件 {literal}"))?;
        let negative = self.take()?;
        let mut todo = vec![(base, negative)];
        while let Some((a, b)) = todo.pop() {
            if !self.negations.insert((a, b)) {
                continue;
            }
            if a < 2 || b < 2 {
                ensure!(a < 2 && b == 1 - a, "反面错误 {literal}");
            } else {
                let [k, lo, hi] = self.nodes[a];
                let [j, l, h] = self.nodes[b];
                ensure!(k == j, "反面分叉不一致 {literal}");
                todo.extend([(lo, l), (hi, h)]);
            }
        }
        self.terms.insert(literal.to_owned(), negative);
        Ok(negative)
    }

    /// 合取的决定值为假，析取的决定值为真。否则按输入与输出中最早出现的
    /// 自由项同时下行，两侧都须成立。空合取为真，空析取为假。
    fn verify(&mut self, any: bool, args: Vec<usize>) -> Result<usize> {
        let root = self.take()?;
        let decisive = usize::from(any);
        let mut work = vec![(args, root)];
        while let Some((inputs, out)) = work.pop() {
            if inputs.contains(&decisive) {
                ensure!(out == decisive, "门根 {root} 与决定值相反");
                continue;
            }
            if inputs.iter().all(|&a| a < 2) {
                ensure!(out == 1 - decisive, "门根 {root} 与输入相反");
                continue;
            }
            let key = (any, inputs, out);
            if self.checked.contains(&key) {
                continue;
            }
            let rank = key
                .1
                .iter()
                .fold(self.nodes[out][0], |k, &a| k.min(self.nodes[a][0]));
            for side in 1..=2 {
                let child = |i: usize| {
                    let row = self.nodes[i];
                    if row[0] == rank { row[side] } else { i }
                };
                work.push((key.1.iter().copied().map(child).collect(), child(out)));
            }
            self.checked.insert(key);
        }
        Ok(root)
    }
}

/// 输入、肯否相容、规则前件、解释域及逐题正反两支，依次消耗证书中的门根。
pub fn check_diagram(spec: &Value, given: &BTreeSet<String>, cert: &Value) -> Result<()> {
    let inputs = Vec::<&str>::deserialize(&spec["inputs"])?;
    let rules = spec["rules"].as_object().context("缺少规则表")?;
    let order = Vec::<&str>::deserialize(&cert["order"])?;
    ensure!(cert.as_object().is_some_and(|m| m.len() == 5), "图字段不符");
    let expected = inputs
        .iter()
        .copied()
        .filter(|&x| !given.contains(x) && !given.contains(&format!("!{x}")));
    ensure!(expected.eq(order.iter().copied()), "自由输入不符");
    let nodes = checked_nodes(&cert["nodes"], order.len(), false)?;
    let roots = Vec::<usize>::deserialize(&cert["roots"])?;
    ensure!(
        reachable(&nodes, &roots)?[2..].iter().all(|&v| v),
        "与题目无关的分叉"
    );
    let mut gates = Gates {
        nodes,
        roots: roots.into_iter(),
        terms: HashMap::new(),
        negations: HashSet::new(),
        checked: HashSet::new(),
    };
    let mut free = 0;
    for x in inputs {
        let r = gates.take()?;
        if order.get(free).copied() == Some(x) {
            ensure!(r > 1 && gates.nodes[r] == [free, 0, 1], "输入错误 {x}");
            free += 1;
        } else {
            ensure!(r == usize::from(given.contains(x)), "给证错误 {x}");
        }
        ensure!(
            gates.terms.insert(x.to_owned(), r).is_none(),
            "输入重复 {x}"
        );
    }
    let consistent = gates.take()?;
    ensure!(
        consistent == usize::from(!given.iter().any(|x| given.contains(&format!("!{x}")))),
        "肯否相抵核对失败"
    );
    let mut valid = vec![consistent];
    for (name, rule) in rules {
        let mut clauses = Vec::new();
        for body in Vec::<Vec<&str>>::deserialize(&rule["any"])? {
            let args = body
                .into_iter()
                .map(|s| gates.term(s))
                .collect::<Result<Vec<_>>>()?;
            clauses.push(gates.verify(false, args)?);
        }
        let r = gates.verify(true, clauses)?;
        gates.terms.insert(name.clone(), r);
        if rule["kind"].as_str().context("缺少规则类别")? == "约束" {
            valid.push(r);
        }
    }
    let domain = gates.verify(false, valid)?;
    ensure!(domain == usize::deserialize(&cert["domain"])?, "解释域错误");
    let queries = cert["queries"].as_object().context("缺少问题根号")?;
    ensure!(queries.len() == rules.len(), "问题数量错误");
    for name in rules.keys() {
        let raw = gates.term(name)?;
        let yes = gates.verify(false, vec![domain, raw])?;
        let opposite = gates.term(&format!("!{name}"))?;
        let no = gates.verify(false, vec![domain, opposite])?;
        let row = Row::deserialize(
            queries
                .get(name)
                .with_context(|| format!("缺少问题 {name}"))?,
        )?;
        ensure!(row == [raw, yes, no], "问题根号错误 {name}");
    }
    ensure!(gates.roots.next().is_none(), "多余门根");
    Ok(())
}

/// 独立回代完整补全。未选的自由项在这份见证中取假，原来给定的项不变。
pub fn evaluate(
    spec: &Value,
    given: &BTreeSet<String>,
    order: &Value,
    positive: &Value,
) -> Result<BTreeSet<String>> {
    let keys = BTreeSet::<&str>::deserialize(order)?;
    let mut yes = given.clone();
    for x in Vec::<&str>::deserialize(positive)? {
        ensure!(
            keys.contains(x) && yes.insert(x.into()),
            "见证补入了重复或错误的值 {x}"
        );
    }
    ensure!(
        !yes.iter().any(|x| yes.contains(&format!("!{x}"))),
        "见证肯否相抵"
    );
    for (name, rule) in spec["rules"].as_object().context("缺少规则表")? {
        let clauses = Vec::<Vec<&str>>::deserialize(&rule["any"])?;
        let holds = clauses.iter().any(|terms| {
            terms.iter().all(|&s| match s.strip_prefix('!') {
                Some(t) => !yes.contains(t),
                None => yes.contains(s),
            })
        });
        if holds {
            yes.insert(name.clone());
        } else {
            ensure!(
                rule["kind"].as_str().context("缺少规则类别")? != "约束",
                "见证违背 {name}"
            );
        }
    }
    Ok(yes)
}

/// 三支依次为未记、明否、明见。编号最低位表示整棵子图取反，故相反
/// 函数只差这一位。建节点时固定未记支的最低位为零，保证表示唯一。
struct Truth {
    width: usize,
    rows: Vec<[usize; 4]>,
    unique: HashMap<[usize; 4], usize>,
    intersections: HashMap<(usize, usize), usize>,
}

impl Truth {
    fn new(width: usize) -> Self {
        Self {
            width,
            rows: vec![[width, 0, 0, 0]],
            unique: HashMap::new(),
            intersections: HashMap::new(),
        }
    }

    fn node(&mut self, k: usize, [u, l, h]: Row) -> usize {
        if u == l && l == h {
            return u;
        }
        let bit = u & 1;
        let row = [k, u ^ bit, l ^ bit, h ^ bit];
        let id = *self.unique.entry(row).or_insert_with(|| {
            let i = self.rows.len();
            self.rows.push(row);
            2 * i
        });
        id ^ bit
    }

    fn at(&self, k: usize, root: usize) -> Row {
        let [j, u, l, h] = self.rows[root / 2];
        if j == k {
            let bit = root & 1;
            [u ^ bit, l ^ bit, h ^ bit]
        } else {
            [root; 3]
        }
    }

    fn known(&self, a: usize, b: usize) -> Option<usize> {
        if a == 0 || b == 0 || a == (b ^ 1) {
            return Some(0);
        }
        if a == 1 || a == b {
            return Some(b);
        }
        if b == 1 {
            return Some(a);
        }
        self.intersections.get(&(a.min(b), a.max(b))).copied()
    }

    /// 逐层计算交集，子问题放在显式栈上，不按证书深度递归。
    fn both(&mut self, left: usize, right: usize) -> usize {
        if let Some(r) = self.known(left, right) {
            return r;
        }
        let mut todo = vec![(left, right)];
        while let Some(&(a, b)) = todo.last() {
            if self.known(a, b).is_some() {
                todo.pop();
                continue;
            }
            let k = self.rows[a / 2][0].min(self.rows[b / 2][0]);
            let xs = self.at(k, a);
            let ys = self.at(k, b);
            let mut children = [0; 3];
            let mut ready = true;
            for j in 0..3 {
                if let Some(r) = self.known(xs[j], ys[j]) {
                    children[j] = r;
                } else {
                    todo.push((xs[j], ys[j]));
                    ready = false;
                    break;
                }
            }
            if ready {
                let out = self.node(k, children);
                self.intersections.insert((a.min(b), a.max(b)), out);
                todo.pop();
            }
        }
        self.intersections[&(left.min(right), left.max(right))]
    }

    /// 只处理目标涉及的两棵子图。cut 表示给定三值报告后已排除整支。
    fn sufficient(
        &mut self,
        graph: &[Row],
        askable: &[bool],
        yes: usize,
        no: usize,
    ) -> Result<usize> {
        let live = reachable(graph, &[yes, no])?;
        let mut cut = vec![0; graph.len()];
        cut[0] = 1;
        for i in 2..graph.len() {
            if live[i] {
                let [k, l, h] = graph[i];
                let unknown = self.both(cut[l], cut[h]);
                cut[i] = if askable[k] {
                    self.node(k, [unknown, cut[l], cut[h]])
                } else {
                    unknown
                };
            }
        }
        // 正例仍有，反例全无。解释域本已为空时两者不能同时成立。
        Ok(self.both(cut[yes] ^ 1, cut[no]))
    }

    /// 从两种独立来源构造特征函数。第一种从充分条件逐位撤项，
    /// 第二种仅按证书所列的正反文字读取。跳位时后者必须补未记分支。
    fn characteristic(&mut self, root: usize, family: Option<&[Row]>) -> Result<usize> {
        let mut done = HashMap::new();
        let mut work = vec![(root, 0)];
        while let Some(&(r, k)) = work.last() {
            if r == 0 || k == self.width {
                ensure!(r < 2, "补证键越界或兼取肯否");
                done.insert((r, k), r);
                work.pop();
                continue;
            }
            let branches = match family {
                None => self.at(k, r),
                Some(rows) => {
                    let (free, negative) = separate(rows, r, 2 * k)?;
                    let (empty, positive) = separate(rows, free, 2 * k + 1)?;
                    [empty, negative, positive]
                }
            };
            if let Some(&child) = branches.iter().find(|&&c| !done.contains_key(&(c, k + 1))) {
                work.push((child, k + 1));
                continue;
            }
            let mut checked = branches.map(|child| done[&(child, k + 1)]);
            if family.is_none() {
                // 明否、明见两支均要求删掉本位后不再充分。后续各列也须逐项必要。
                checked[1] = self.both(checked[1], branches[0] ^ 1);
                checked[2] = self.both(checked[2], branches[0] ^ 1);
            }
            let out = self.node(k, checked);
            done.insert((r, k), out);
            work.pop();
        }
        Ok(done[&(root, 0)])
    }
}

fn separate(rows: &[Row], root: usize, k: usize) -> Result<(usize, usize)> {
    if root < 2 {
        return Ok((root, 0));
    }
    let [j, l, h] = rows[root];
    ensure!(j >= k, "同一项不能兼取肯否");
    Ok(if j == k { (l, h) } else { (root, 0) })
}

/// 先由正反例根求充分且逐项必要的全部报告，再独立读取提交族并比较整张函数。
pub fn check_supplements(
    cert: &Value,
    key: &str,
    allowed: &BTreeSet<String>,
    basis: &Value,
) -> Result<()> {
    let keys = Vec::<&str>::deserialize(&cert["order"])?;
    let graph = checked_nodes(&cert["nodes"], keys.len(), false)?;
    let [raw, yes, no] =
        Row::deserialize(&cert["queries"][key]).with_context(|| format!("缺少补证问题 {key}"))?;
    ensure!(raw < graph.len(), "原判断根号越界");
    ensure!(
        basis.as_object().is_some_and(|m| m.len() == 2),
        "补证字段不符"
    );
    let rows = checked_nodes(&basis["nodes"], 2 * keys.len(), true)?;
    let root = usize::deserialize(&basis["root"])?;
    ensure!(
        reachable(&rows, &[root])?[2..].iter().all(|&v| v),
        "补证有孤立结点"
    );
    let askable: Vec<_> = keys.iter().map(|&name| allowed.contains(name)).collect();
    let mut t = Truth::new(keys.len());
    let enough = t.sufficient(&graph, &askable, yes, no)?;
    let target = t.characteristic(enough, None)?;
    let listed = t.characteristic(root, Some(&rows))?;
    ensure!(target == listed, "补证不充分、非极小或不完整 {key}");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    /// 由 application.diagram 在空给定下编译，约束为 a 蕴含 b，目标为 a 或非 c。
    fn python_case() -> (Value, Value, Value) {
        let spec = json!({"inputs":["a","b","c"],"rules":{
            "r":{"kind":"约束","any":[["!a"],["b"]]},
            "q":{"kind":"提问","any":[["a"],["!c"]]}
        }});
        let cert = json!({
            "order":["a","b","c"],
            "nodes":[[0,0,1],[1,0,1],[2,0,1],[0,1,0],[0,1,3],[2,1,0],
                [0,7,1],[1,1,0],[0,0,9],[0,7,3],[0,4,0]],
            "roots":[2,3,4,1,5,5,3,6,2,7,7,8,6,6,10,0,11,12,12],
            "domain":6,"queries":{"r":[6,6,0],"q":[8,11,12]}
        });
        (spec, cert, json!({"nodes":[[4,0,1],[1,2,1]],"root":3}))
    }

    fn menu() -> BTreeSet<String> {
        ["a", "b", "c"].map(String::from).into()
    }

    #[test]
    fn python_certificate_and_witnesses() -> Result<()> {
        let (spec, c, b) = python_case();
        let given = BTreeSet::new();
        check_diagram(&spec, &given, &c)?;
        check_supplements(&c, "q", &menu(), &b)?;
        let order = &c["order"];
        assert!(evaluate(&spec, &given, order, &json!(["a", "b", "c"]))?.contains("q"));
        assert!(!evaluate(&spec, &given, order, &json!(["c"]))?.contains("q"));
        for bad in [json!(["a"]), json!(["c", "c"]), json!(["d"]), json!(true)] {
            assert!(evaluate(&spec, &given, order, &bad).is_err());
        }
        Ok(())
    }

    #[test]
    fn reject_gate_changes() {
        let (spec, c, _) = python_case();
        let given = BTreeSet::new();
        for (path, replacement) in [
            ("/domain", json!(0)),
            ("/order/0", json!("b")),
            ("/queries/q/1", json!(8)),
            ("/roots/4", json!(2)),
            ("/roots/5", json!(1)),
            ("/roots/11", json!(7)),
            ("/roots/15", json!(1)),
            ("/nodes/10/2", json!(1)),
            ("/roots/0", json!(true)),
            ("/roots/6", json!(-1)),
            ("/nodes/2/1", json!(u64::MAX)),
            ("/nodes/3/0", json!(2)),
        ] {
            let mut bad = c.clone();
            *bad.pointer_mut(path).unwrap() = replacement;
            assert!(check_diagram(&spec, &given, &bad).is_err(), "{path}");
        }
        let mut bad = c.clone();
        bad["nodes"].as_array_mut().unwrap().push(json!([0, 4, 1]));
        assert!(check_diagram(&spec, &given, &bad).is_err());
        let mut missing = c;
        missing["roots"].as_array_mut().unwrap().pop();
        assert!(check_diagram(&spec, &given, &missing).is_err());
    }

    #[test]
    fn reject_incomplete_insufficient_or_redundant() -> Result<()> {
        let (_, c, b) = python_case();
        let limited = ["a".to_owned()].into();
        let only_a = json!({"nodes":[[1,0,1]],"root":2});
        check_supplements(&c, "q", &limited, &only_a)?;
        assert!(check_supplements(&c, "q", &limited, &b).is_err());
        for wrong in [
            only_a,
            json!({"nodes":[[3,0,1]],"root":2}),
            json!({"nodes":[[4,0,1],[5,1,1],[1,2,3]],"root":4}),
            json!({"nodes":[[1,0,1],[0,0,2]],"root":3}),
            json!({"nodes":[[4,0,1],[1,2,1],[0,0,1]],"root":3}),
            json!({"nodes":[[4,0,1],[1,2,1]],"root":u64::MAX}),
        ] {
            assert!(
                check_supplements(&c, "q", &menu(), &wrong).is_err(),
                "{wrong}"
            );
        }
        let mut invalid = c;
        invalid["queries"]["q"][2] = json!(u64::MAX);
        assert!(check_supplements(&invalid, "q", &menu(), &b).is_err());
        Ok(())
    }

    #[test]
    fn reject_invalid_indices_at_every_position() {
        let (spec, c, b) = python_case();
        let bad = [
            json!(null),
            json!(false),
            json!(-1),
            json!(1.5),
            json!("0"),
            json!([]),
            json!({}),
            json!(u64::MAX),
        ];
        let indices = |v: &Value| {
            (0..v["nodes"].as_array().unwrap().len())
                .flat_map(|i| (0..3).map(move |j| format!("/nodes/{i}/{j}")))
        };
        let roots = (0..c["roots"].as_array().unwrap().len()).map(|i| format!("/roots/{i}"));
        let queries = ["r", "q"]
            .into_iter()
            .flat_map(|key| (0..3).map(move |j| format!("/queries/{key}/{j}")));
        for path in indices(&c)
            .chain(roots)
            .chain(queries)
            .chain(["/domain".into()])
        {
            let mut changed = c.clone();
            for val in &bad {
                *changed.pointer_mut(&path).unwrap() = val.clone();
                assert!(
                    check_diagram(&spec, &BTreeSet::new(), &changed).is_err(),
                    "{path}={val}"
                );
            }
        }
        for path in indices(&b).chain(["/root".into()]) {
            let mut changed = b.clone();
            for val in &bad {
                *changed.pointer_mut(&path).unwrap() = val.clone();
                assert!(
                    check_supplements(&c, "q", &menu(), &changed).is_err(),
                    "{path}={val}"
                );
            }
        }
    }

    #[test]
    fn no_positive_model_is_not_the_empty_supplement() -> Result<()> {
        let mut c = json!({"order":[],"nodes":[],"queries":{"q":[1,1,0]}});
        let none = json!({"nodes":[],"root":0});
        let empty = json!({"nodes":[],"root":1});
        check_supplements(&c, "q", &menu(), &empty)?;
        c["queries"]["q"][1] = json!(0);
        check_supplements(&c, "q", &menu(), &none)?;
        assert!(check_supplements(&c, "q", &menu(), &empty).is_err());
        Ok(())
    }
}
