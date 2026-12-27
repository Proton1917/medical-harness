//! 多方共用药位时的比例保持。每方取一个正倍率，已对齐的同位只给一份。
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};

// 倍率只做乘除。按因子交叉约分，长链不需要把连乘积塞入一个机器整数。
#[derive(Clone, Default)]
struct Ratio {
    num: Vec<u64>,
    den: Vec<u64>,
}
fn absorb(mut x: u64, opposite: &mut Vec<u64>, side: &mut Vec<u64>) {
    if x == 1 {
        return;
    }
    for y in opposite.iter_mut() {
        let (mut a, mut b) = (x, *y);
        while b != 0 {
            (a, b) = (b, a % b);
        }
        x /= a;
        *y /= a;
        if x == 1 {
            break;
        }
    }
    opposite.retain(|n| *n != 1);
    if x != 1 {
        side.push(x);
    }
}
fn decimal(factors: &[u64]) -> String {
    let mut digits = vec![1u64];
    for &factor in factors {
        let mut carry = 0u128;
        for x in &mut digits {
            let v = (*x as u128) * (factor as u128) + carry;
            *x = (v % 1_000_000_000) as u64;
            carry = v / 1_000_000_000;
        }
        while carry > 0 {
            digits.push((carry % 1_000_000_000) as u64);
            carry /= 1_000_000_000;
        }
    }
    let mut out = digits.pop().unwrap().to_string();
    for x in digits.iter().rev() {
        out.push_str(&format!("{x:09}"));
    }
    out
}
impl Ratio {
    fn parse(s: &str) -> Result<Self> {
        let number = |x: &str| -> Result<u64> {
            ensure!(
                !x.is_empty() && x.bytes().all(|b| b.is_ascii_digit()),
                "量须为正有理数"
            );
            let n = x.parse::<u64>().context("单个量的整数超界")?;
            ensure!(n > 0, "量须为正有理数");
            Ok(n)
        };
        let (n, d) = if let Some((a, b)) = s.split_once('/') {
            (number(a)?, number(b)?)
        } else if let Some((a, b)) = s.split_once('.') {
            ensure!(!a.is_empty() && !b.is_empty(), "小数须给出整数和小数部分");
            let denom = 10u64
                .checked_pow(u32::try_from(b.len())?)
                .context("小数位超界")?;
            (number(&format!("{a}{b}"))?, denom)
        } else {
            (number(s)?, 1)
        };
        let mut result = Self::default();
        absorb(n, &mut result.den, &mut result.num);
        absorb(d, &mut result.num, &mut result.den);
        Ok(result)
    }
    fn one(&self) -> bool {
        self.num.is_empty() && self.den.is_empty()
    }
    fn times(&mut self, q: &Self, invert: bool) {
        let (num, den) = if invert {
            (&q.den, &q.num)
        } else {
            (&q.num, &q.den)
        };
        for &n in num {
            absorb(n, &mut self.den, &mut self.num);
        }
        for &d in den {
            absorb(d, &mut self.num, &mut self.den);
        }
    }
    fn repr(&self) -> String {
        if self.den.is_empty() {
            decimal(&self.num)
        } else {
            format!("{}/{}", decimal(&self.num), decimal(&self.den))
        }
    }
}

fn label(x: &Value) -> Result<Option<&str>> {
    if x.is_null() {
        return Ok(None);
    }
    let s = x.as_str().context("标识须为字符串")?.trim();
    let unknown = crate::config::json("blend.json")?["unknown"]
        .as_array()
        .context("缺证标识表")?;
    Ok((!s.is_empty() && !unknown.iter().any(|x| x == s)).then_some(s))
}
fn amount(x: &Value) -> Result<Option<Ratio>> {
    if let Some(n) = x.as_u64() {
        return Ratio::parse(&n.to_string()).map(Some);
    }
    label(x)?.map(Ratio::parse).transpose()
}
fn keys(v: &Value, allowed: &[&str]) -> Result<()> {
    for k in v.as_object().context("须为对象")?.keys() {
        ensure!(allowed.contains(&k.as_str()), "未知字段 {k}");
    }
    Ok(())
}
fn entries(v: &Value) -> Result<&[Value]> {
    let arr = v.as_array().context("须为列表")?;
    ensure!(!arr.is_empty(), "原方和药位均须非空");
    Ok(arr)
}

struct Slot {
    part: usize,
    position: usize,
    amount: Ratio,
}
struct Shared<'a> {
    item: &'a str,
    unit: &'a str,
    prep: &'a str,
    slots: Vec<Slot>,
}
#[derive(Default)]
struct Variants<'a> {
    fields: [BTreeSet<&'a str>; 2],
    refs: [Vec<Value>; 2],
}
struct Input<'a> {
    names: Vec<&'a str>,
    groups: Vec<Shared<'a>>,
    gaps: Vec<Value>,
}
impl<'a> Input<'a> {
    fn new(q: &'a Value) -> Result<Self> {
        keys(q, &["parts"])?;
        let mut names = Vec::new();
        let mut ids = BTreeSet::new();
        let mut groups = Vec::new();
        let mut group_ids = HashMap::new();
        let mut variants = Vec::new();
        let mut item_ids = HashMap::new();
        let mut gaps = Vec::new();
        for (i, p) in entries(&q["parts"])?.iter().enumerate() {
            keys(p, &["id", "slots"])?;
            let name = label(&p["id"])?.context("原方缺标识")?;
            ensure!(ids.insert(name), "原方标识重复 {name}");
            names.push(name);
            for (j, s) in entries(&p["slots"])?.iter().enumerate() {
                keys(s, &["item", "unit", "prep", "amount"])?;
                let item = label(&s["item"])?;
                let unit = label(&s["unit"])?;
                let prep = label(&s["prep"])?;
                let quant = amount(&s["amount"])?;
                let position = j + 1;
                let source = json!({"part":name,"position":position});
                for (missing, issue) in [
                    (item.is_none(), "名实未定"),
                    (unit.is_none(), "单位未定"),
                    (prep.is_none(), "制法未定"),
                    (quant.is_none(), "量未定"),
                ] {
                    if missing {
                        gaps.push(json!({"issue":issue,"refs":[source]}));
                    }
                }
                if let Some(item) = item {
                    let idx = *item_ids.entry(item).or_insert_with(|| {
                        variants.push(Variants::default());
                        variants.len() - 1
                    });
                    for (n, x) in [unit, prep].into_iter().enumerate() {
                        if let Some(raw) = x {
                            variants[idx].fields[n].insert(raw);
                            variants[idx].refs[n].push(source.clone());
                        }
                    }
                }
                if let (Some(item), Some(unit), Some(prep), Some(amount)) =
                    (item, unit, prep, quant)
                {
                    let g = *group_ids.entry((item, unit, prep)).or_insert_with(|| {
                        groups.push(Shared {
                            item,
                            unit,
                            prep,
                            slots: Vec::new(),
                        });
                        groups.len() - 1
                    });
                    groups[g].slots.push(Slot {
                        part: i,
                        position,
                        amount,
                    });
                }
            }
        }
        for v in variants {
            for (j, issue) in ["同名异单位", "同名异制"].iter().enumerate() {
                if v.fields[j].len() > 1 {
                    gaps.push(json!({"issue":issue,"refs":v.refs[j]}));
                }
            }
        }
        Ok(Self {
            names,
            groups,
            gaps,
        })
    }
    fn edges(&self) -> Vec<Vec<Edge>> {
        let mut graph = vec![Vec::new(); self.names.len()];
        for (g, group) in self.groups.iter().enumerate() {
            for next in 1..group.slots.len() {
                let edge = Edge { g, x: 0, y: next };
                graph[group.slots[0].part].push(edge);
                graph[group.slots[next].part].push(edge.reverse());
            }
        }
        graph
    }
    fn solution(&self, roots: &[usize], scale: &[Ratio]) -> Result<Value> {
        let mut components = BTreeMap::new();
        for (i, &root) in roots.iter().enumerate() {
            let row = components
                .entry(root)
                .or_insert_with(|| json!({"root":self.names[root],"scales":{},"slots":[]}));
            row["scales"][self.names[i]] = json!(scale[i].repr());
        }
        for g in &self.groups {
            let anchor = &g.slots[0];
            let root = roots[anchor.part];
            let mut total = scale[anchor.part].clone();
            total.times(&anchor.amount, false);
            let mut refs = Vec::new();
            for s in &g.slots {
                let mut test = scale[s.part].clone();
                test.times(&s.amount, false);
                test.times(&total, true);
                ensure!(test.one() && roots[s.part] == root, "有药位不保持原方比例");
                refs.push(json!({"part":self.names[s.part],"position":s.position}));
            }
            let slot = json!({"item":g.item,"unit":g.unit,"prep":g.prep,"amount":total.repr(),"refs":refs});
            components.get_mut(&root).context("分量")?["slots"]
                .as_array_mut()
                .context("药位")?
                .push(slot);
        }
        let status = if self.gaps.is_empty() {
            "solved"
        } else {
            "incomplete"
        };
        Ok(
            json!({"status":status,"gaps":self.gaps,"components":components.into_values().collect::<Vec<_>>(),"cycle":[],"product":null}),
        )
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Edge {
    g: usize,
    x: usize,
    y: usize,
}
impl Edge {
    fn reverse(self) -> Self {
        Self {
            g: self.g,
            x: self.y,
            y: self.x,
        }
    }
    fn pair<'a>(self, data: &'a Input<'_>) -> (&'a Slot, &'a Slot) {
        let slots = &data.groups[self.g].slots;
        (&slots[self.x], &slots[self.y])
    }
    fn apply(self, data: &Input<'_>, mut q: Ratio) -> Ratio {
        let (s, t) = self.pair(data);
        q.times(&s.amount, false);
        q.times(&t.amount, true);
        q
    }
    fn record(self, data: &Input<'_>) -> Value {
        let g = &data.groups[self.g];
        let (s, t) = self.pair(data);
        json!({"from":data.names[s.part],"to":data.names[t.part],"item":g.item,"unit":g.unit,
              "prep":g.prep,"left":s.position,"right":t.position,"ratio":self.apply(data,Ratio::default()).repr()})
    }
}

fn contradiction(data: &Input<'_>, edge: Edge, parents: &[Option<Edge>]) -> Result<Value> {
    let trace = |mut i: usize| {
        let mut path = Vec::new();
        while let Some(e) = parents[i] {
            path.push(e);
            i = e.pair(data).0.part;
        }
        path
    };
    let (s, t) = edge.pair(data);
    let (mut a, mut b) = (trace(s.part), trace(t.part));
    // 去掉两条树路的公共前段，余下的路和不合的边组成一条闭路。
    while !a.is_empty() && a.last() == b.last() {
        a.pop();
        b.pop();
    }
    let mut product = Ratio::default();
    let mut cycle = Vec::new();
    for e in std::iter::once(edge)
        .chain(b.into_iter().map(Edge::reverse))
        .chain(a.into_iter().rev())
    {
        product = e.apply(data, product);
        cycle.push(e.record(data));
    }
    ensure!(!product.one(), "闭路未给出反证");
    Ok(
        json!({"status":"conflict","gaps":data.gaps,"components":[],"cycle":cycle,"product":product.repr()}),
    )
}

pub fn query(request: &Value) -> Result<Value> {
    let data = Input::new(request)?;
    let graph = data.edges();
    let n = data.names.len();
    let mut parents = vec![None; n];
    let mut roots = vec![usize::MAX; n];
    let mut scale = vec![Ratio::default(); n];
    for root in 0..n {
        if roots[root] != usize::MAX {
            continue;
        }
        roots[root] = root;
        let mut queue = VecDeque::from([root]);
        while let Some(i) = queue.pop_front() {
            for &e in &graph[i] {
                let j = e.pair(&data).1.part;
                let mut next = e.apply(&data, scale[i].clone());
                if roots[j] != usize::MAX {
                    next.times(&scale[j], true);
                    if !next.one() {
                        return contradiction(&data, e, &parents);
                    }
                } else {
                    roots[j] = root;
                    scale[j] = next;
                    parents[j] = Some(e);
                    queue.push_back(j);
                }
            }
        }
    }
    data.solution(&roots, &scale)
}

/// 可行时按药位关联反向回代倍率，不依赖广度优先树。反例直接逐边核对原位与闭路积。
pub fn verify(request: &Value, result: &Value) -> Result<()> {
    let data = Input::new(request)?;
    let n = data.names.len();
    if result["status"] == "conflict" {
        keys(
            result,
            &["status", "cycle", "components", "product", "gaps"],
        )?;
        ensure!(
            result["gaps"] == json!(data.gaps) && result["components"] == json!([]),
            "反例范围"
        );
        let path = entries(&result["cycle"])?;
        let mut start = &path[0]["from"];
        let mut product = Ratio::default();
        let graph = data.edges();
        let ids: HashMap<_, _> = data
            .names
            .iter()
            .enumerate()
            .map(|(i, &s)| (s, i))
            .collect();
        for step in path {
            ensure!(*start == step["from"], "闭路断开");
            let i = *ids.get(start.as_str().context("起点")?).context("原方")?;
            let e = graph[i]
                .iter()
                .find(|&&edge| edge.record(&data) == *step)
                .context("闭路含非原位关系")?;
            product = e.apply(&data, product);
            start = &step["to"];
        }
        ensure!(
            *start == path[0]["from"] && !product.one() && result["product"] == product.repr(),
            "闭路积不足以反证"
        );
        return Ok(());
    }

    let mut incident = vec![Vec::new(); n];
    for (g, group) in data.groups.iter().enumerate() {
        for s in &group.slots {
            incident[s.part].push((g, &s.amount));
        }
    }
    let mut roots = vec![usize::MAX; n];
    let mut scales = vec![Ratio::default(); n];
    let mut expanded = vec![false; data.groups.len()];
    for root in 0..n {
        if roots[root] != usize::MAX {
            continue;
        }
        roots[root] = root;
        let mut stack = vec![root];
        while let Some(i) = stack.pop() {
            for &(g, q) in &incident[i] {
                if expanded[g] {
                    continue;
                }
                expanded[g] = true;
                let mut total = scales[i].clone();
                total.times(q, false);
                for s in &data.groups[g].slots {
                    if roots[s.part] != usize::MAX {
                        continue;
                    }
                    scales[s.part] = total.clone();
                    scales[s.part].times(&s.amount, true);
                    roots[s.part] = root;
                    stack.push(s.part);
                }
            }
        }
    }
    ensure!(
        data.solution(&roots, &scales)? == *result,
        "分量、倍率、共用量或缺项不符"
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    fn slot(x: &str, n: u64) -> Value {
        json!({"item":x,"unit":"u","prep":"p","amount":n})
    }
    fn triangle(x: u64) -> Value {
        json!({"parts":[{"id":"A","slots":[slot("x",1),slot("y",1)]},
                       {"id":"B","slots":[slot("y",1),slot("z",1)]},
                       {"id":"C","slots":[slot("z",1),slot("x",x)]}]})
    }
    #[test]
    fn three_sources() -> Result<()> {
        let q = triangle(2);
        let mut out = query(&q)?;
        assert_eq!(out["product"], "1/2");
        verify(&q, &out)?;
        out["cycle"][0]["left"] = json!(8);
        assert!(verify(&q, &out).is_err());
        for i in 0..3 {
            let mut pair = q.clone();
            pair["parts"].as_array_mut().unwrap().remove(i);
            let answer = query(&pair)?;
            assert_eq!(answer["status"], "solved");
            verify(&pair, &answer)?;
        }
        Ok(())
    }
    #[test]
    fn ambiguous_and_separate() -> Result<()> {
        let mut q = triangle(1);
        q["parts"][1]["slots"][0]["prep"] = json!("different");
        q["parts"][2]["slots"][0]["unit"] = json!("different");
        q["parts"][0]["slots"][0]["amount"] = Value::Null;
        let mut out = query(&q)?;
        assert_eq!(out["status"], "incomplete");
        assert_eq!(out["gaps"].as_array().unwrap().len(), 3);
        assert_eq!(out["components"].as_array().unwrap().len(), 3);
        verify(&q, &out)?;
        out["components"][0]["scales"]["A"] = json!("2");
        assert!(verify(&q, &out).is_err());
        Ok(())
    }
    #[test]
    fn parallel_and_self_loop() -> Result<()> {
        let mut q = json!({"parts":[{"id":"A","slots":[slot("x",3),slot("y",2)]},
                                  {"id":"B","slots":[slot("x",2),slot("y",1)]}]});
        let out = query(&q)?;
        verify(&q, &out)?;
        assert_eq!(out["product"], "4/3");
        q["parts"][0]["slots"][1]["item"] = json!("x");
        let out = query(&q)?;
        verify(&q, &out)?;
        assert_eq!(out["cycle"].as_array().unwrap().len(), 1);
        Ok(())
    }
    #[test]
    fn many_sources() -> Result<()> {
        let mut parts = Vec::new();
        for i in 0..101 {
            parts.push(json!({"id":i.to_string(),"slots":[slot(&i.to_string(),1),slot(&(i+1).to_string(),10)]}));
        }
        let q = json!({"parts":parts});
        let answer = query(&q)?;
        verify(&q, &answer)?;
        assert_eq!(
            answer["components"][0]["scales"]["100"],
            format!("1{}", "0".repeat(100))
        );
        Ok(())
    }
}
