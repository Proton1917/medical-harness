//! 二元图按输入顺序分叉，跳过的位置取值不限。补证族按同一顺序逐项先否后肯，
//! 跳过的位置不选。两张图都用 0、1 作端点，从 2 起按子节点在前的顺序编号。

use anyhow::{Context, Result, ensure};
use serde::Deserialize;
use serde_json::{Map, Value, json};
use std::collections::{BTreeSet, HashMap};
use std::fmt::Write;
pub mod cover;
pub mod directions;
pub mod index;
pub mod optimum;

type Node = [usize; 3];

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Op {
    Not,
    All,
    Any,
}

#[derive(Default)]
struct Diagram {
    nodes: Vec<Node>,
    index: HashMap<Node, usize>,
    cache: HashMap<(Op, Vec<usize>), usize>,
}

impl Diagram {
    fn split(&mut self, k: usize, lo: usize, hi: usize) -> usize {
        if lo == hi {
            return lo;
        }
        let node = [k, lo, hi];
        *self.index.entry(node).or_insert_with(|| {
            self.nodes.push(node);
            self.nodes.len() + 1
        })
    }

    fn gate(&mut self, op: Op, mut args: Vec<usize>) -> usize {
        if op == Op::Not {
            if args[0] < 2 {
                return 1 - args[0];
            }
        } else {
            let neutral = usize::from(op == Op::All);
            if args.contains(&(1 - neutral)) {
                return 1 - neutral;
            }
            args.retain(|&a| a != neutral);
            args.sort_unstable();
            args.dedup();
            if args.len() < 2 {
                return args.first().copied().unwrap_or(neutral);
            }
        }
        let key = (op, args);
        if let Some(&r) = self.cache.get(&key) {
            return r;
        }
        // 此时各参数均非端点。先建低支再建高支，门内生成的分叉也保留编号。
        let k = key.1.iter().map(|&r| self.nodes[r - 2][0]).min().unwrap();
        let mut follow = |side: usize| {
            let children = key
                .1
                .iter()
                .map(|&r| {
                    let row = self.nodes[r - 2];
                    if row[0] == k { row[side] } else { r }
                })
                .collect();
            self.gate(op, children)
        };
        let lo = follow(1);
        let hi = follow(2);
        let root = self.split(k, lo, hi);
        self.cache.insert(key, root);
        root
    }
}

#[derive(Default)]
struct Circuit {
    graph: Diagram,
    roots: Vec<usize>,
    names: HashMap<String, usize>,
}

impl Circuit {
    fn gate(&mut self, op: Op, args: Vec<usize>) -> usize {
        let r = self.graph.gate(op, args);
        self.roots.push(r);
        r
    }

    fn term(&mut self, s: &str) -> Result<usize> {
        if let Some(&r) = self.names.get(s) {
            return Ok(r);
        }
        let base = s
            .strip_prefix('!')
            .and_then(|t| self.names.get(t))
            .copied()
            .with_context(|| format!("未声明的前件 {s}"))?;
        let r = self.gate(Op::Not, vec![base]);
        self.names.insert(s.to_owned(), r);
        Ok(r)
    }
}

/// 逐门编译。相同的根也须逐次记录，反面只在首次使用时建门。
pub fn compile_spec(spec: &Value, given: &BTreeSet<String>) -> Result<Value> {
    let inputs: Vec<&str> = Deserialize::deserialize(&spec["inputs"])?;
    let rules = spec["rules"].as_object().context("缺少规则表")?;
    let mut order = Vec::new();
    let mut c = Circuit::default();
    for x in inputs {
        let positive = given.contains(x);
        let root = if positive || given.contains(&format!("!{x}")) {
            usize::from(positive)
        } else {
            order.push(x);
            c.graph.split(order.len() - 1, 0, 1)
        };
        ensure!(c.names.insert(x.into(), root).is_none(), "自由项重复 {x}");
        c.roots.push(root);
    }
    let consistent = usize::from(!given.iter().any(|s| given.contains(&format!("!{s}"))));
    c.roots.push(consistent);
    let mut compatible = vec![consistent];
    for (name, rule) in rules {
        let clauses: Vec<Vec<&str>> = Deserialize::deserialize(&rule["any"])?;
        let mut options = Vec::new();
        for clause in clauses {
            let args = clause
                .into_iter()
                .map(|s| c.term(s))
                .collect::<Result<_>>()?;
            options.push(c.gate(Op::All, args));
        }
        let root = c.gate(Op::Any, options);
        c.names.insert(name.clone(), root);
        if rule["kind"].as_str().context("缺少规则类别")? == "约束" {
            compatible.push(root);
        }
    }
    let domain = c.gate(Op::All, compatible);
    let mut queries = Map::new();
    for name in rules.keys() {
        let raw = c.names[name];
        let yes = c.gate(Op::All, vec![domain, raw]);
        let opposite = c.term(&format!("!{name}"))?;
        let no = c.gate(Op::All, vec![domain, opposite]);
        queries.insert(name.clone(), json!([raw, yes, no]));
    }
    Ok(
        json!({"order": order, "nodes": c.graph.nodes, "roots": c.roots,
        "domain": domain, "queries": queries}),
    )
}

fn number(value: &Value) -> Result<usize> {
    Ok(usize::deserialize(value)?)
}

fn nodes(data: &Value, width: usize, family: bool) -> Result<Vec<Node>> {
    let rows = Vec::<Node>::deserialize(&data["nodes"])?;
    for (i, &[k, lo, hi]) in rows.iter().enumerate() {
        ensure!(
            k < width
                && (if family { hi != 0 } else { lo != hi })
                && [lo, hi]
                    .into_iter()
                    .all(|r| r < 2 || (r - 2 < i && rows[r - 2][0] > k)),
            "非法分叉 {}",
            i + 2
        );
    }
    Ok(rows)
}

/// 固定先走可行的低支。只返回自由项中取真的位置，不重复给定值。
pub fn witness(cert: &Value, mut root: usize) -> Result<Value> {
    if root == 0 {
        return Ok(Value::Null);
    }
    let mut chosen = Vec::new();
    while root > 1 {
        let [k, lo, hi] = Node::deserialize(&cert["nodes"][root - 2])?;
        ensure!(lo < root && hi < root && lo != hi, "非法分叉 {root}");
        let name = cert["order"][k].as_str().context("自由项越界")?;
        if lo == 0 {
            chosen.push(name);
            root = hi;
        } else {
            root = lo;
        }
    }
    Ok(json!(chosen))
}

// 按十进制每九位一段。全域计数只需移位和加法，补证计数还需与输出上限比较。
#[derive(Clone, Default)]
struct Count(Vec<u32>);

impl Count {
    const BASE: u64 = 1_000_000_000;

    fn one() -> Self {
        Self(vec![1])
    }

    fn add(&mut self, other: &Self) {
        self.0.resize(self.0.len().max(other.0.len()), 0);
        let mut carry = 0;
        for (i, d) in self.0.iter_mut().enumerate() {
            let n = u64::from(*d) + u64::from(other.0.get(i).copied().unwrap_or(0)) + carry;
            *d = (n % Self::BASE) as u32;
            carry = n / Self::BASE;
        }
        if carry != 0 {
            self.0.push(carry as u32);
        }
    }

    fn shifted(&self, mut bits: usize) -> Self {
        let mut result = self.clone();
        while bits > 0 && !result.0.is_empty() {
            let step = bits.min(29);
            let mut carry = 0;
            for d in &mut result.0 {
                let n = (u64::from(*d) << step) + carry;
                *d = (n % Self::BASE) as u32;
                carry = n / Self::BASE;
            }
            if carry != 0 {
                result.0.push(carry as u32);
            }
            bits -= step;
        }
        result
    }

    fn decimal(&self) -> String {
        let Some((last, rest)) = self.0.split_last() else {
            return "0".into();
        };
        let mut s = last.to_string();
        for d in rest.iter().rev() {
            write!(s, "{d:09}").unwrap();
        }
        s
    }

    // 与完整赋值计数一致，超出 JSON 整数范围时保留无损十进制串。
    fn value(&self) -> Value {
        let digits = self.decimal();
        match digits.parse::<u64>() {
            Ok(n) => Value::from(n),
            Err(_) => Value::String(digits),
        }
    }

    fn small(&self) -> Option<usize> {
        self.0.iter().rev().try_fold(0usize, |n, &d| {
            n.checked_mul(Self::BASE as usize)?.checked_add(d as usize)
        })
    }
}

/// 分叉及根之前每跳过一位，完整赋值数加倍。直接返回十进制串。
pub fn volume(cert: &Value) -> Result<String> {
    let total = cert["order"].as_array().context("缺少自由项")?.len();
    let rows = nodes(cert, total, false)?;
    let root = number(&cert["domain"])?;
    ensure!(root < rows.len() + 2, "解释域根号越界");
    let mut rank = vec![total, total];
    let mut count = vec![Count::default(), Count::one()];
    for [k, lo, hi] in rows {
        let mut n = count[lo].shifted(rank[lo] - k - 1);
        n.add(&count[hi].shifted(rank[hi] - k - 1));
        rank.push(k);
        count.push(n);
    }
    Ok(count[root].shifted(rank[root]).decimal())
}

/// 非空集合族从 1 开始，1 只含空集。零抑制只消去取值支为空族的分叉。
#[derive(Default)]
struct Zdd {
    nodes: Vec<Node>,
    unique: HashMap<Node, usize>,
    cuts: HashMap<(usize, usize), usize>,
}

impl Zdd {
    fn node(&mut self, k: usize, lo: usize, hi: usize) -> usize {
        if hi == 0 {
            return lo;
        }
        let node = [k, lo, hi];
        *self.unique.entry(node).or_insert_with(|| {
            self.nodes.push(node);
            self.nodes.len() + 1
        })
    }

    // 在 a 中删去含有 b 任一成员的集合，包含相等情形。
    fn without(&mut self, a: usize, mut b: usize) -> usize {
        if a == 0 || b == 1 || a == b {
            return 0;
        }
        if b == 0 || a == 1 {
            return a;
        }
        let [k, al, ah] = self.nodes[a - 2];
        while b > 1 && self.nodes[b - 2][0] < k {
            b = self.nodes[b - 2][1];
        }
        if b == 0 {
            return a;
        }
        if b == 1 || a == b {
            return 0;
        }
        if let Some(&r) = self.cuts.get(&(a, b)) {
            return r;
        }
        let [j, bl, bh] = self.nodes[b - 2];
        let (lo, hi) = if k == j {
            let lo = self.without(al, bl);
            let rest = self.without(ah, bh);
            (lo, self.without(rest, bl))
        } else {
            (self.without(al, b), self.without(ah, b))
        };
        let out = self.node(k, lo, hi);
        self.cuts.insert((a, b), out);
        out
    }

    // 从族根先低后高作后序遍历，只保留可达节点。
    fn compact(&self, root: usize) -> Value {
        fn visit(src: &[Node], r: usize, seen: &mut [usize], out: &mut Vec<Node>) -> usize {
            if r < 2 {
                return r;
            }
            if seen[r] == 0 {
                let [k, lo, hi] = src[r - 2];
                let left = visit(src, lo, seen, out);
                let right = visit(src, hi, seen, out);
                out.push([k, left, right]);
                seen[r] = out.len() + 1;
            }
            seen[r]
        }
        let mut out = Vec::new();
        let mut seen = vec![0; self.nodes.len() + 2];
        let root = visit(&self.nodes, root, &mut seen, &mut out);
        json!({"nodes": out, "root": root})
    }
}

struct Cuts {
    graph: Diagram,
    family: Zdd,
    allowed: Vec<bool>,
    cache: HashMap<usize, usize>,
}

impl Cuts {
    fn cut(&mut self, root: usize) -> usize {
        if root < 2 {
            return 1 - root;
        }
        if let Some(&id) = self.cache.get(&root) {
            return id;
        }
        let [k, lo, hi] = self.graph.nodes[root - 2];
        // 不补这一项时，两边的反例均须排除。能省略的文字不能进入极小补证。
        let union = self.graph.gate(Op::Any, vec![lo, hi]);
        let either = self.cut(union);
        let answer = if self.allowed[k] {
            let yes = self.cut(hi);
            let positive = self.family.without(yes, either);
            let omit = self.family.node(2 * k + 1, either, positive);
            let no = self.cut(lo);
            let negative = self.family.without(no, either);
            self.family.node(2 * k, omit, negative)
        } else {
            either
        };
        self.cache.insert(root, answer);
        answer
    }
}

pub fn supplements(cert: &Value, query: &str, allowed: &BTreeSet<String>) -> Result<Value> {
    let [_, yes, no] = Node::deserialize(&cert["queries"][query])
        .with_context(|| format!("未列的补证目标 {query}"))?;
    let keys = Vec::<&str>::deserialize(&cert["order"])?;
    let mut graph = Diagram::default();
    for (i, [k, lo, hi]) in nodes(cert, keys.len(), false)?.into_iter().enumerate() {
        ensure!(graph.split(k, lo, hi) == i + 2, "重复分叉");
    }
    ensure!(yes.max(no) < graph.nodes.len() + 2, "补证目标根号越界");
    let mut cuts = Cuts {
        graph,
        family: Zdd::default(),
        allowed: keys.iter().map(|&k| allowed.contains(k)).collect(),
        cache: HashMap::new(),
    };
    let exclude_counter = cuts.cut(no);
    let exclude_support = cuts.cut(yes);
    // 排除反例的同时至少保留一个正例。
    let root = cuts.family.without(exclude_counter, exclude_support);
    let basis = cuts.family.compact(root);
    describe(cert, &basis)
}

struct Index<'a> {
    keys: Vec<&'a str>,
    nodes: Vec<Node>,
    root: usize,
    counts: Vec<Count>,
    size: Vec<usize>,
    shortest: Vec<Count>,
}

impl<'a> Index<'a> {
    fn read(cert: &'a Value, basis: &Value) -> Result<Self> {
        ensure!(
            basis.as_object().is_some_and(|m| m.len() == 2),
            "补证字段不符"
        );
        let keys = Vec::<&str>::deserialize(&cert["order"])?;
        let nodes = nodes(basis, 2 * keys.len(), true)?;
        let root = number(&basis["root"])?;
        ensure!(root < nodes.len() + 2, "补证族根号越界");
        let mut size = vec![keys.len() + 1, 0];
        let mut counts = vec![Count::default(), Count::one()];
        let mut shortest = counts.clone();
        for &[_, lo, hi] in &nodes {
            let best = size[lo].min(size[hi] + 1);
            let mut n = counts[lo].clone();
            n.add(&counts[hi]);
            counts.push(n);
            let mut s = Count::default();
            if size[lo] == best {
                s.add(&shortest[lo]);
            }
            if size[hi] + 1 == best {
                s.add(&shortest[hi]);
            }
            shortest.push(s);
            size.push(best);
        }
        Ok(Self {
            keys,
            nodes,
            root,
            counts,
            size,
            shortest,
        })
    }

    fn at(&self, mut i: usize, shortest: bool) -> Result<Vec<String>> {
        let counts = if shortest {
            &self.shortest
        } else {
            &self.counts
        };
        let mut r = self.root;
        ensure!(counts[r].small().is_none_or(|n| i < n), "集合或根编号越界");
        let mut out = Vec::new();
        while r > 1 {
            let [k, lo, hi] = self.nodes[r - 2];
            let left = if shortest && self.size[lo] != self.size[r] {
                Some(0)
            } else {
                counts[lo].small()
            };
            if let Some(n) = left.filter(|&n| i >= n) {
                i -= n;
                let prefix = if k % 2 == 0 { "!" } else { "" };
                out.push(format!("{prefix}{}", self.keys[k / 2]));
                r = hi;
            } else {
                r = lo;
            }
        }
        ensure!(r == 1 && i == 0, "无效的集合序号");
        out.sort_unstable();
        Ok(out)
    }

    fn listing(&self, shortest: bool, limit: usize) -> Result<Value> {
        let counts = if shortest {
            &self.shortest
        } else {
            &self.counts
        };
        let Some(n) = counts[self.root].small().filter(|&n| n <= limit) else {
            return Ok(Value::Null);
        };
        let mut items = (0..n)
            .map(|i| self.at(i, shortest))
            .collect::<Result<Vec<_>>>()?;
        items.sort_unstable_by(|a, b| a.len().cmp(&b.len()).then_with(|| a.cmp(b)));
        Ok(json!(items))
    }
}

/// 从压缩族直接取得计数与最短解。one 使用图遍历顺序，清单另按长度和字典序展示。
pub fn describe(cert: &Value, family: &Value) -> Result<Value> {
    let limit = number(&crate::config::json("diagram.json")?["display_limit"])
        .context("补证清单展开上限须为非负整数")?;
    describe_limit(cert, family, limit)
}

fn describe_limit(cert: &Value, family: &Value, limit: usize) -> Result<Value> {
    let index = Index::read(cert, family)?;
    let u = index.root;
    let one = if u == 0 {
        None
    } else {
        Some(index.at(0, true)?)
    };
    Ok(json!({"minimal": index.listing(false, limit)?,
        "size": (u != 0).then_some(index.size[u]), "shortest": index.listing(true, limit)?,
        "count": index.counts[u].value(), "shortest_count": index.shortest[u].value(),
        "one": one, "family": family}))
}

/// 按压缩族的先低后高顺序读取，从零计数。与展示清单的排序无关。
pub fn nth(cert: &Value, result: &Value, i: usize) -> Result<Value> {
    Ok(json!(Index::read(cert, &result["family"])?.at(i, false)?))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn set(names: &[&str]) -> BTreeSet<String> {
        names.iter().map(|&k| k.to_string()).collect()
    }

    #[test]
    fn gate_order_and_skips() -> Result<()> {
        let spec = json!({"inputs": ["甲", "乙", "丙", "丁"], "rules": {
            "域": {"kind": "约束", "any": [["乙", "!丁"]]},
            "问": {"kind": "提问", "any": [["域"], ["!丁"]]}
        }});
        let cert = compile_spec(&spec, &set(&["丙"]))?;
        assert_eq!(cert["order"], json!(["甲", "乙", "丁"]));
        assert_eq!(
            cert["roots"],
            json!([2, 3, 1, 4, 1, 5, 6, 6, 6, 5, 5, 6, 6, 7, 0, 6, 4, 0])
        );
        assert_eq!(cert["queries"]["问"], json!([5, 6, 0]));
        assert_eq!(witness(&cert, 6)?, json!(["乙"]));
        assert_eq!(witness(&cert, 0)?, Value::Null);
        assert_eq!(volume(&cert)?, "2");
        let conflict = compile_spec(&spec, &set(&["丙", "!丙"]))?;
        assert_eq!(volume(&conflict)?, "0");
        Ok(())
    }

    #[test]
    fn family_order_and_shortest() -> Result<()> {
        let spec = json!({"inputs":["x","y","z"], "rules":{
            "q":{"kind":"提问", "any":[["x"], ["!y", "z"]]}
        }});
        let c = compile_spec(&spec, &set(&[]))?;
        let answer = supplements(&c, "q", &set(&["x", "y", "z"]))?;
        assert_eq!(answer["minimal"], json!([["x"], ["!y", "z"]]));
        assert_eq!(answer["shortest"], json!([["x"]]));
        assert_eq!(answer["one"], json!(["x"]));
        let idx = Index::read(&c, &answer["family"])?;
        assert!(idx.listing(false, 1)?.is_null());
        assert_eq!(idx.listing(true, 1)?, json!([["x"]]));
        assert_eq!(nth(&c, &answer, 0)?, json!(["!y", "z"]));
        assert_eq!(nth(&c, &answer, 1)?, json!(["x"]));
        assert!(nth(&c, &answer, 2).is_err());
        let limited = supplements(&c, "q", &set(&["y", "z"]))?;
        assert_eq!(limited["size"], 2);
        let none = supplements(&c, "q", &set(&[]))?;
        assert_eq!(none["count"], 0);
        assert!(none["size"].is_null());
        let forced = compile_spec(&spec, &set(&["x"]))?;
        let empty = supplements(&forced, "q", &set(&[]))?;
        assert_eq!(empty["minimal"], json!([[]]));
        assert_eq!(empty["size"], 0);
        Ok(())
    }

    #[test]
    fn preserve_large_counts() -> Result<()> {
        let order: Vec<_> = (0..200).map(|i| format!("x{i}")).collect();
        let cert = json!({"order":order, "domain":1, "nodes":[]});
        assert_eq!(
            volume(&cert)?,
            "1606938044258990275541962092341162602522202993782792835301376"
        );
        // 逐对恰取一项。每个后缀只存一次，全部 2^100 项均最短。
        let mut nodes = Vec::new();
        let mut r = 1;
        for pair in (0..100).rev() {
            nodes.push([4 * pair + 3, 0, r]);
            nodes.push([4 * pair + 1, nodes.len() + 1, r]);
            r = nodes.len() + 1;
        }
        let result = describe(&cert, &json!({"nodes":nodes, "root":r}))?;
        assert_eq!(result["count"], "1267650600228229401496703205376");
        assert_eq!(result["shortest_count"], result["count"]);
        assert_eq!(result["size"], 100);
        assert!(result["minimal"].is_null() && result["shortest"].is_null());
        assert_eq!(
            nth(&cert, &result, usize::MAX)?.as_array().unwrap().len(),
            100
        );
        Ok(())
    }

    #[test]
    fn invalid_nodes_and_terms() {
        let wrong = json!({"order":["a"], "domain":2, "nodes":[[0,0,2]]});
        assert!(witness(&wrong, 2).is_err());
        assert!(volume(&wrong).is_err());
        assert!(describe(&wrong, &json!({"root":2,"nodes":[[0,0,0]]})).is_err());
        let spec = json!({"inputs":[], "rules":{"q":{"kind":"提问","any":[["!z"]]}}});
        assert!(compile_spec(&spec, &set(&[])).is_err());
    }
}
