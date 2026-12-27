//! 布尔立方上的整数多线性表示。逐目标覆盖与整方约束分开变换。
//! 分支 (i,L,H) 表示 L+x_i H。跳过某个位置表示没有含该位置的项。
use crate::{
    certificate, config,
    diagram::{self, cover::Problem},
    value::{array, atom, list, number, obj, string},
    versions::Versions,
};
use anyhow::{Context, Result, ensure};
use serde::Deserialize;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

type Row = [usize; 3];

// 变换、逆变换及分阶计数只需整数加减。用任意长十进制表示避免机器字长截断。
fn add(a: &str, b: &str, subtract: bool) -> String {
    let mut neg = a.starts_with('-');
    let same = neg == (b.starts_with('-') ^ subtract);
    let (mut a, mut b) = (a.trim_start_matches('-'), b.trim_start_matches('-'));
    if !same && (a.len(), a) < (b.len(), b) {
        std::mem::swap(&mut a, &mut b);
        neg = !neg;
    }
    let mut result = String::new();
    let mut carry = 0i16;
    let mut rhs = b.bytes().rev();
    for c in a
        .bytes()
        .rev()
        .chain(std::iter::repeat(b'0'))
        .take(a.len().max(b.len()))
    {
        let d = i16::from(rhs.next().unwrap_or(b'0') - b'0');
        let s = i16::from(c - b'0') + carry + if same { d } else { -d };
        result.push((b'0' + s.rem_euclid(10) as u8) as char);
        carry = s.div_euclid(10);
    }
    if carry > 0 {
        result.push('1');
    }
    while result.ends_with('0') {
        result.pop();
    }
    if result.is_empty() {
        return "0".into();
    }
    if neg {
        result.push('-');
    }
    result.chars().rev().collect()
}

#[derive(Clone, Hash, Eq, PartialEq)]
enum Node {
    Constant(String),
    Split(Row),
}
struct Polynomials {
    nodes: Vec<Node>,
    index: HashMap<Node, usize>,
    cache: HashMap<(usize, usize, bool), usize>,
    budget: usize,
}
impl Polynomials {
    fn new(limit: usize) -> Result<Self> {
        let mut p = Self {
            nodes: vec![],
            index: HashMap::new(),
            cache: HashMap::new(),
            budget: limit,
        };
        p.intern(Node::Constant("0".into()))?;
        p.intern(Node::Constant("1".into()))?;
        Ok(p)
    }
    fn intern(&mut self, v: Node) -> Result<usize> {
        if let Some(i) = self.index.get(&v) {
            return Ok(*i);
        }
        let i = self.nodes.len();
        ensure!(i < self.budget, "稀疏分支数超过已配置范围，未完成变换");
        self.nodes.push(v.clone());
        self.index.insert(v, i);
        Ok(i)
    }
    fn split(&mut self, k: usize, lo: usize, hi: usize) -> Result<usize> {
        if hi == 0 {
            return Ok(lo);
        }
        self.intern(Node::Split([k, lo, hi]))
    }
    fn variable(&self, i: usize) -> usize {
        match self.nodes[i] {
            Node::Constant(_) => usize::MAX,
            Node::Split(r) => r[0],
        }
    }
    fn parts(&self, i: usize, k: usize) -> (usize, usize) {
        match self.nodes[i] {
            Node::Split([j, l, h]) if k == j => (l, h),
            _ => (i, 0),
        }
    }
    fn combine(&mut self, a: usize, b: usize, minus: bool) -> Result<usize> {
        if b == 0 {
            return Ok(a);
        }
        if a == b && minus {
            return Ok(0);
        }
        if a == 0 && !minus {
            return Ok(b);
        }
        let key = (a, b, minus);
        if let Some(&i) = self.cache.get(&key) {
            return Ok(i);
        }
        let i = match (&self.nodes[a], &self.nodes[b]) {
            (Node::Constant(x), Node::Constant(y)) => {
                self.intern(Node::Constant(add(x, y, minus)))?
            }
            _ => {
                let k = self.variable(a).min(self.variable(b));
                let (al, ah) = self.parts(a, k);
                let (bl, bh) = self.parts(b, k);
                let lo = self.combine(al, bl, minus)?;
                let hi = self.combine(ah, bh, minus)?;
                self.split(k, lo, hi)?
            }
        };
        self.cache.insert(key, i);
        Ok(i)
    }
    fn transform(&mut self, truth: &[Row]) -> Result<Vec<usize>> {
        let mut roots = vec![0, 1];
        for &[k, l, h] in truth {
            let delta = self.combine(roots[h], roots[l], true)?;
            roots.push(self.split(k, roots[l], delta)?);
        }
        Ok(roots)
    }
    // 逆向令 x_k 分别取零、一。只遍历出现过的状态对，终点须分别为整数零、一。
    fn check(&mut self, truth: &[Row], root: usize, p: usize) -> Result<()> {
        let mut stack = vec![(root, p)];
        let mut seen = HashSet::new();
        while let Some((t, u)) = stack.pop() {
            if !seen.insert((t, u)) {
                continue;
            }
            if t < 2 {
                ensure!(t == u, "逆变换的常量不合");
            } else {
                let [k, low, high] = truth[t - 2];
                ensure!(self.variable(u) == k, "逆变换首个非平凡位置不合");
                let (l, h) = self.parts(u, k);
                stack.push((low, l));
                stack.push((high, self.combine(l, h, false)?));
            }
        }
        Ok(())
    }
    /// 从提交的非零项或稀疏图重建整数多项式，不调用正向变换。
    fn read(&mut self, data: &Value, items: &[String]) -> Result<usize> {
        let integer = |c: &str| -> Result<Node> {
            let digits = c.strip_prefix('-').unwrap_or(c);
            ensure!(
                !digits.is_empty()
                    && digits.bytes().all(|b| b.is_ascii_digit())
                    && (!digits.starts_with('0') || c == "0"),
                "整数系数格式错误"
            );
            Ok(Node::Constant(c.into()))
        };
        if let Some(raw) = data.get("terms") {
            let mut root = 0;
            for term in array(raw)? {
                let mut t = self.intern(integer(string(&term["coef"])?)?)?;
                for x in list(&term["items"])?.into_iter().rev() {
                    let k = items
                        .iter()
                        .position(|name| name == x)
                        .context("未知药位")?;
                    ensure!(k < self.variable(t), "药位次序错误或重复");
                    t = self.split(k, 0, t)?;
                }
                root = self.combine(root, t, false)?;
            }
            return Ok(root);
        }
        let mut ids = vec![];
        for node in array(&data["nodes"])? {
            let u = if let Some(c) = node.as_str() {
                self.intern(integer(c)?)?
            } else {
                let [k, l, h] = Row::deserialize(node)?;
                ensure!(
                    k < items.len() && l < ids.len() && h < ids.len(),
                    "系数图索引越界"
                );
                ensure!(
                    k < self.variable(ids[l]).min(self.variable(ids[h])),
                    "变量次序不合"
                );
                self.split(k, ids[l], ids[h])?
            };
            ids.push(u);
        }
        ids.get(number(&data["root"])?)
            .copied()
            .context("系数根号越界")
    }
    fn describe(&self, root: usize, items: &[String], limit: usize) -> Result<Value> {
        let mut seen = BTreeSet::new();
        let mut stack = vec![(root, false)];
        let mut ordered = vec![];
        while let Some((i, done)) = stack.pop() {
            if done {
                ordered.push(i);
            } else if seen.insert(i) {
                stack.push((i, true));
                if let Node::Split([_, l, h]) = self.nodes[i] {
                    stack.extend([(h, false), (l, false)]);
                }
            }
        }
        let mut ids = HashMap::new();
        let mut graph = vec![];
        let mut sizes: HashMap<usize, Vec<String>> = HashMap::new();
        for i in ordered {
            ids.insert(i, graph.len());
            match &self.nodes[i] {
                Node::Constant(x) => {
                    sizes.insert(i, if x == "0" { vec![] } else { vec!["1".into()] });
                    graph.push(json!(x));
                }
                Node::Split([k, l, h]) => {
                    let mut sum = sizes[l].clone();
                    let high = &sizes[h];
                    sum.resize(sum.len().max(high.len() + 1), "0".into());
                    for (j, num) in high.iter().enumerate() {
                        sum[j + 1] = add(&sum[j + 1], num, false);
                    }
                    graph.push(json!([k, ids[l], ids[h]]));
                    sizes.insert(i, sum);
                }
            }
        }
        let counts = &sizes[&root];
        let total = counts
            .iter()
            .fold(String::from("0"), |sum, t| add(&sum, t, false));
        let mut result =
            json!({"degree":counts.len().checked_sub(1),"orders":counts,"count":total});
        if total.parse::<usize>().is_ok_and(|n| n <= limit) {
            let mut terms = vec![];
            let mut pending = vec![(root, Vec::<&String>::new())];
            while let Some((i, mut names)) = pending.pop() {
                if i == 0 {
                    continue;
                }
                match &self.nodes[i] {
                    Node::Constant(c) => terms.push(json!({"items":names,"coef":c})),
                    Node::Split([k, l, h]) => {
                        pending.push((*l, names.clone()));
                        names.push(&items[*k]);
                        pending.push((*h, names));
                    }
                }
            }
            result["terms"] = Value::Array(terms);
        } else {
            result["nodes"] = Value::Array(graph);
            result["root"] = json!(ids[&root]);
        }
        Ok(result)
    }
}

fn settings() -> Result<&'static Value> {
    config::json("interaction.json")
}

fn circuit(p: &Problem) -> Result<Value> {
    let mut names = BTreeSet::new();
    let mut items = vec![];
    for x in &p.items {
        ensure!(names.insert(x.clone()), "重复选择号");
        items.push(x.clone());
    }
    let mut ids = HashSet::new();
    let mut rules = json!({});
    ensure!(!p.worlds.is_empty(), "解释域为空");
    for (i, w) in p.worlds.iter().enumerate() {
        ensure!(!w.id.is_empty() && ids.insert(&w.id), "解释号空缺或重复");
        let mut all = vec![];
        for (j, (name, groups)) in w.needs.iter().enumerate() {
            ensure!(!name.is_empty(), "缺目标");
            for group in groups {
                ensure!(
                    !group.is_empty() && group.iter().collect::<HashSet<_>>().len() == group.len(),
                    "空组或重复文字"
                );
                for t in group {
                    if names.insert(atom(t).to_owned()) {
                        items.push(atom(t).to_owned());
                    }
                }
            }
            let gate = format!("@h{i}.{j}");
            rules[&gate] = json!({"kind":"H","any":groups});
            all.push(gate);
        }
        let forbidden = p.blocks.iter().chain(&w.blocks).collect::<Vec<_>>();
        rules[format!("@b{i}")] = json!({"kind":"B","any":forbidden});
        rules[format!("@c{i}")] = json!({"kind":"C","any":[[format!("!@b{i}")]]});
        all.push(format!("@c{i}"));
        let yes = if w.needs.is_empty() {
            vec![]
        } else {
            vec![all]
        };
        rules[format!("@a{i}")] = json!({"kind":"A","any":yes});
    }
    ensure!(
        items
            .iter()
            .all(|x| !x.is_empty() && !x.starts_with(['!', '@'])),
        "非法选择号"
    );
    for group in p
        .blocks
        .iter()
        .chain(p.worlds.iter().flat_map(|w| &w.blocks))
    {
        ensure!(
            group.iter().all(|k| names.contains(atom(k))),
            "约束含未声明的位置"
        );
    }
    ensure!(
        items.len() <= number(&settings()?["width"])?,
        "位置数超过配置的检验范围"
    );
    Ok(json!({"inputs":items,"rules":rules}))
}

fn juices(data: &Value) -> Result<(Value, Value)> {
    let groups = array(&data["groups"])?;
    let mut items = vec![];
    for g in groups {
        items.extend(list(&g["items"])?);
    }
    let mut worlds = vec![];
    for mode in array(&data["modes"])? {
        let mut needs: BTreeMap<&str, Vec<Vec<&str>>> = BTreeMap::new();
        let mut blocked = vec![];
        let mut previous = vec![];
        for g in groups {
            let members = list(&g["items"])?;
            if g["transfer"] == true && mode["transfer"] != true {
                blocked.extend(members.iter().map(|s| vec![s.to_string()]));
                continue;
            }
            let goals = needs.entry(string(&g["goal"])?).or_default();
            if mode["split"] == true {
                goals.extend(members.iter().map(|&m| vec![m]));
            } else {
                goals.push(members.clone());
                for &a in &members {
                    for &b in &members {
                        if a != b {
                            blocked.push(vec![a.into(), format!("!{b}")]);
                        }
                    }
                }
            }
            if mode["single"] == true {
                for old in &previous {
                    for new in &members {
                        blocked.push(vec![String::from(*old), new.to_string()]);
                    }
                }
            }
            previous.extend(members);
        }
        worlds.push(json!({"id":mode["id"],"needs":needs,"blocks":blocked}));
    }
    Ok((json!({"items":items,"worlds":worlds}), data.clone()))
}

type Position = (String, String);
type Tuple = Vec<Position>;

fn extensions(rows: &BTreeSet<Tuple>, target: &Tuple, names: &[&str]) -> Vec<Vec<String>> {
    let mut terms = BTreeSet::new();
    for row in rows {
        let omitted: Vec<_> = row
            .iter()
            .zip(target)
            .zip(names)
            .filter(|((a, b), _)| a != b)
            .map(|(_, name)| format!("!{name}"))
            .collect();
        if omitted.is_empty() {
            return vec![vec![names[0].into()], vec![format!("!{}", names[0])]];
        }
        terms.insert(omitted);
    }
    terms.into_iter().collect()
}

fn triples(spec: &Value) -> Result<(Value, Value)> {
    let names = list(&spec["positions"])?;
    ensure!(names.len() > 2, "需多于两位");
    let versions = Versions::load(config::root())?;
    let mut rows: BTreeMap<Tuple, Vec<Value>> = BTreeMap::new();
    let mut count = 0;
    for v in versions.iter() {
        let slots = array(&v["slots"])?;
        if slots.len() != names.len() {
            continue;
        }
        let r = slots
            .iter()
            .map(|s| Ok((string(&s["material"])?.into(), string(&s["role"])?.into())))
            .collect::<Result<Tuple>>()?;
        rows.entry(r)
            .or_default()
            .push(json!({"book":v["book"],"line":v["line"],"name":v["name"]}));
        count += 1;
    }
    let exact: BTreeSet<_> = rows.keys().cloned().collect();
    let mut candidates = vec![vec![]];
    for j in 0..names.len() {
        let column: BTreeSet<_> = exact.iter().map(|r| &r[j]).collect();
        let mut next = vec![];
        for start in candidates {
            for &item in &column {
                if (0..j).all(|i| exact.iter().any(|r| r[i] == start[i] && r[j] == *item)) {
                    let mut t = start.clone();
                    t.push(item.clone());
                    next.push(t);
                }
            }
        }
        candidates = next;
    }
    let joined: BTreeSet<_> = candidates.into_iter().collect();
    ensure!(exact.is_subset(&joined), "投影遗漏药列");
    let mut worlds = vec![];
    let mut extra = vec![];
    for (n, r) in joined.difference(&exact).enumerate() {
        let mut witnesses = vec![];
        for j in 1..names.len() {
            for i in 0..j {
                let sources = rows
                    .iter()
                    .filter(|(t, _)| t[i] == r[i] && t[j] == r[j])
                    .flat_map(|(_, v)| v)
                    .collect::<Vec<_>>();
                ensure!(!sources.is_empty(), "缺两位见证");
                witnesses.push(json!({"positions":[names[i],names[j]],"sources":sources}));
            }
        }
        let id = format!("{}", n + 1);
        let mut needs = json!({});
        needs[string(&spec["whole"])?] = json!(extensions(&exact, r, &names));
        needs[string(&spec["local"])?] = json!(extensions(&joined, r, &names));
        extra.push(json!({"id":id,"row":r,"pairs":witnesses}));
        worlds.push(json!({"id":id,"needs":needs}));
    }
    let evidence = json!({"scope":spec["scope"],"versions":count,"original":exact.len(),"joined":joined.len(),"extra":extra});
    Ok((json!({"items":names,"worlds":worlds}), evidence))
}

fn domain(input: Option<&Value>, items: &[String], p: &Problem) -> Result<Value> {
    let Some(data) = input else {
        return Ok(json!({"full":true,"unique":true}));
    };
    ensure!(obj(data)?.len() == 1, "限制域只读取 rows");
    let mut rows = BTreeSet::new();
    for raw in array(&data["rows"])? {
        let mut r = vec![false; items.len()];
        for x in list(raw)? {
            let i = items
                .iter()
                .position(|k| k == x)
                .context("域中出现未声明位置")?;
            ensure!(!r[i], "同一行的位置重复");
            r[i] = true;
        }
        rows.insert(r);
    }
    ensure!(!rows.is_empty(), "限制域为空");
    // 从零开始逐一越过已给行。最多检查行数加一份赋值，不生成额外立方。
    let mut missing = vec![false; items.len()];
    while rows.contains(&missing) {
        let Some(i) = missing.iter().rposition(|&x| !x) else {
            return Ok(json!({"full":true,"unique":true,"listed":rows.len()}));
        };
        missing[i] = true;
        missing[i + 1..].fill(false);
    }
    let selected: BTreeSet<_> = items
        .iter()
        .zip(&missing)
        .filter_map(|(x, &take)| take.then_some(x.clone()))
        .collect();
    let indicator: Vec<_> = items
        .iter()
        .zip(&missing)
        .map(|(k, &b)| if b { k.clone() } else { format!("!{k}") })
        .collect();
    let mut delta = vec![];
    for w in &p.worlds {
        let old = p.accepts(w, &selected);
        delta.push(json!({"id":w.id,"accepted":[old,!old],"factor":if old{-1}else{1}}));
    }
    Ok(
        json!({"full":false,"unique":false,"listed":rows.len(),"missing":selected,"indicator":indicator,"counterexamples":delta}),
    )
}

fn run(req: &Value, submitted: Option<&Value>) -> Result<Value> {
    let mut problem = req.clone();
    let args = problem.as_object_mut().context("须为条件表")?;
    let restricted = args.remove("domain");
    let cfg = settings()?;
    let mut evidence = Value::Null;
    if let Some(example) = args.remove("example") {
        ensure!(args.is_empty(), "示例不与自定义条件混用");
        (problem, evidence) = match string(&example)? {
            "juices" => juices(&cfg["juices"])?,
            "triples" => triples(&cfg["triples"])?,
            _ => anyhow::bail!("未知示例"),
        };
    }
    let p = Problem::deserialize(&problem)?;
    let spec = circuit(&p)?;
    let items = Vec::<String>::deserialize(&spec["inputs"])?;
    let restriction = domain(restricted.as_ref(), &items, &p)?;
    let gates = diagram::compile_spec(&spec, &BTreeSet::new())?;
    certificate::check_diagram(&spec, &BTreeSet::new(), &gates)?;
    let truth = Vec::<Row>::deserialize(&gates["nodes"])?;
    let mut poly = Polynomials::new(number(&cfg["node_limit"])?)?;
    let roots = if submitted.is_none() {
        poly.transform(&truth)?
    } else {
        vec![]
    };
    let mut expand = |name: &str, recorded: Option<&Value>| -> Result<Value> {
        let t = number(&gates["queries"][name][0])?;
        let root = match recorded {
            Some(data) => poly.read(data, &items)?,
            None => roots[t],
        };
        poly.check(&truth, t, root)?;
        poly.describe(root, &items, number(&cfg["display_limit"])?)
    };
    let mut worlds = vec![];
    for (i, w) in p.worlds.iter().enumerate() {
        let mut coverage = json!({});
        let record = submitted.map(|s| &s["worlds"][i]);
        for (j, goal) in w.needs.keys().enumerate() {
            coverage[goal] = expand(&format!("@h{i}.{j}"), record.map(|r| &r["H"][goal]))?;
        }
        worlds.push(
            json!({"id":w.id,"H":coverage,"C":expand(&format!("@c{i}"),record.map(|r|&r["C"]))?,
            "accepted":expand(&format!("@a{i}"),record.map(|r|&r["accepted"]))?}),
        );
    }
    let mut out = json!({"items":items,"domain":restriction,"worlds":worlds});
    if !evidence.is_null() {
        out["evidence"] = evidence;
    }
    Ok(out)
}

pub fn query(req: &Value) -> Result<Value> {
    run(req, None)
}
pub fn verify(req: &Value, out: &Value) -> Result<()> {
    ensure!(
        run(req, Some(out))? == *out,
        "整数系数、分阶计数或证书来源不合"
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn signed_terms_and_restriction() -> Result<()> {
        let q = json!({"items":["甲","乙","丙"],"worlds":[{"id":"同诊","needs":{"目标":[["甲","!乙"],["丙"]]},"blocks":[["丙"]]}],
            "domain":{"rows":[[],["甲"],["乙"]]}});
        let mut r = query(&q)?;
        verify(&q, &r)?;
        ensure!(r["domain"]["unique"] == false && r["domain"]["missing"] == json!(["丙"]));
        let w = &mut r["worlds"][0];
        ensure!(
            w["H"]["目标"]["degree"] == 3
                && w["C"]["degree"] == 1
                && w["accepted"]["orders"] == json!(["0", "1", "2", "1"])
        );
        w["H"]["目标"]["terms"][0]["coef"] = json!("-200");
        ensure!(verify(&q, &r).is_err());
        Ok(())
    }
    #[test]
    fn sparse_negative_and_compressed() -> Result<()> {
        let items: Vec<_> = (0..12).map(|j| format!("k{j}")).collect();
        let options = items.iter().map(|k| vec![k]).collect::<Vec<_>>();
        let q = json!({"items":items,"worlds":[{"id":"x","needs":{"g":options,"h":[["!k1"]]}},{"id":"y","needs":{}}]});
        let mut r = query(&q)?;
        verify(&q, &r)?;
        let a = &mut r["worlds"];
        ensure!(a[0]["H"]["g"]["count"] == "4095" && a[1]["accepted"]["count"] == "0");
        let graph = &mut a[0]["H"]["g"];
        if graph.get("nodes").is_some() {
            graph["root"] = json!(0);
            ensure!(verify(&q, &r).is_err());
        }
        ensure!(
            add("99999999999999999999999999999999999999999", "1", false)
                == "100000000000000000000000000000000000000000"
        );
        ensure!(add("-31", "-78", true) == "47");
        Ok(())
    }
    #[test]
    fn real_tables() -> Result<()> {
        for ex in ["juices", "triples"] {
            let q = json!({"example":ex});
            let out = query(&q)?;
            verify(&q, &out)?;
            if ex == "triples" {
                ensure!(
                    out["evidence"]["original"] == 70
                        && out["evidence"]["joined"] == 72
                        && out["worlds"][0]["H"]["整列可扩充"]["orders"]
                            == json!(["1", "0", "0", "1"])
                );
            } else {
                ensure!(
                    out["worlds"][0]["H"]["清表热"]["degree"] == 2
                        && out["worlds"][0]["accepted"]["count"] == "0"
                );
            }
        }
        Ok(())
    }
}
