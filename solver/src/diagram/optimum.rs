//! 给定非负整数方向，在完整可行域上逐味数求最大点积。各组并列解与全局
//! 并列解共用一张二元图，根号可以直接交给 index 的正查与反查。

use super::{Count, Diagram, Node, Op, nodes, number, witness};
use anyhow::{Context, Result, ensure};
use serde::Deserialize;
use serde_json::{Value, json};
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet, HashSet};

// 点积最多为自由项数乘 u64::MAX，平方、平方和与交叉积可能超过 u128。
fn wide(mut value: u128) -> Count {
    let mut digits = vec![];
    while value != 0 {
        digits.push((value % Count::BASE as u128) as u32);
        value /= Count::BASE as u128;
    }
    Count(digits)
}

fn times(a: &Count, b: &Count) -> Count {
    if a.0.is_empty() || b.0.is_empty() {
        return Count::default();
    }
    let mut digits = vec![0; a.0.len() + b.0.len()];
    for (i, &x) in a.0.iter().enumerate() {
        let mut carry = 0;
        for (j, &y) in b.0.iter().enumerate() {
            let t = u64::from(x) * u64::from(y) + u64::from(digits[i + j]) + carry;
            digits[i + j] = (t % Count::BASE) as u32;
            carry = t / Count::BASE;
        }
        digits[i + b.0.len()] = carry as u32;
    }
    if digits.last() == Some(&0) {
        digits.pop();
    }
    Count(digits)
}

fn square(x: u128) -> Count {
    let a = wide(x);
    times(&a, &a)
}

fn compare(a: &Count, b: &Count) -> Ordering {
    a.0.len()
        .cmp(&b.0.len())
        .then_with(|| a.0.iter().rev().cmp(b.0.iter().rev()))
}

/// 先求精确差再转浮点，避免接近平行时相减损失精度。
fn gap(den: &Count, num: &Count) -> Result<f64> {
    ensure!(compare(den, num) != Ordering::Less, "点积平方超出范数乘积");
    let mut borrow = 0;
    let mut result = Count::default();
    for (i, &v) in den.0.iter().enumerate() {
        let y = u64::from(num.0.get(i).copied().unwrap_or(0)) + borrow;
        borrow = u64::from(u64::from(v) < y);
        result
            .0
            .push((u64::from(v) + borrow * Count::BASE - y) as u32);
    }
    Ok(result
        .0
        .iter()
        .rev()
        .fold(0.0, |n, &d| n * Count::BASE as f64 + f64::from(d)))
}

fn divmod(text: &str, by: u128) -> Result<(String, u128)> {
    let mut remainder = 0u128;
    let mut quotient = String::new();
    for ch in text.bytes() {
        let next = remainder
            .checked_mul(10)
            .and_then(|n| n.checked_add(u128::from(ch - b'0')))
            .context("分数约分超界")?;
        let digit = (next / by) as u8;
        if digit != 0 || !quotient.is_empty() {
            quotient.push(char::from(b'0' + digit))
        }
        remainder = next % by;
    }
    Ok((quotient, remainder))
}

/// 分子是两个点积的乘积，分两次与分母约去公因子。
fn fraction(dot: u128, den: &Count) -> Result<Value> {
    if dot == 0 {
        return Ok(json!(["0", "1"]));
    }
    let mut denominator = den.decimal();
    let mut factors = [dot, dot];
    for x in &mut factors {
        let mut a = *x;
        let mut b = divmod(&denominator, a)?.1;
        while b != 0 {
            (a, b) = (b, a % b);
        }
        *x /= a;
        denominator = divmod(&denominator, a)?.0;
    }
    Ok(json!([
        times(&wide(factors[0]), &wide(factors[1])).decimal(),
        denominator
    ]))
}

#[derive(Clone, Copy)]
struct Entry {
    dot: u128,
    root: usize,
}

/// 层 i 只保留原图中可能到达的根。跳位处两支通向同一后缀，选入时仍要计数和计重。
fn optimize(rows: &[Node], root: usize, weight: &[u64]) -> (Diagram, Vec<Option<Entry>>) {
    let mut layers = vec![BTreeSet::from([root])];
    let branches = |i: usize, r: usize| {
        let [j, lo, hi] = rows[r];
        if i == j { [lo, hi] } else { [r, r] }
    };
    for i in 0..weight.len() {
        let mut next = BTreeSet::new();
        for &r in &layers[i] {
            next.extend(branches(i, r));
        }
        layers.push(next);
    }
    let mut table = BTreeMap::from([(0, vec![None]), (1, vec![Some(Entry { dot: 0, root: 1 })])]);
    let mut diagram = Diagram::default();
    for i in (0..weight.len()).rev() {
        let mut layer = BTreeMap::new();
        for &r in &layers[i] {
            let [lo, hi] = branches(i, r);
            let low = &table[&lo];
            let high = &table[&hi];
            let mut best = Vec::with_capacity(low.len() + 1);
            for k in 0..=low.len() {
                let left = low.get(k).copied().flatten();
                let right = if k == 0 {
                    None
                } else {
                    high[k - 1].map(|e| Entry {
                        dot: e.dot + u128::from(weight[i]),
                        ..e
                    })
                };
                let winner = left.iter().chain(right.iter()).map(|e| e.dot).max();
                best.push(winner.map(|dot| {
                    let child = |s: Option<Entry>| s.filter(|e| e.dot == dot).map_or(0, |e| e.root);
                    Entry {
                        dot,
                        root: diagram.split(i, child(left), child(right)),
                    }
                }));
            }
            layer.insert(r, best);
        }
        table = layer;
    }
    (diagram, table.remove(&root).unwrap())
}

/// 剔除不在任何结果路径上的临时子图，保留子节点先编号的性质。
fn compact(
    graph: Diagram,
    solutions: &mut [Option<Entry>],
    joint: &mut usize,
) -> (Vec<Node>, Vec<Count>) {
    let mut live = vec![false; graph.nodes.len() + 2];
    live[*joint] = true;
    for e in solutions.iter().flatten() {
        live[e.root] = true;
    }
    for i in (2..live.len()).rev() {
        if live[i] {
            let [_, l, h] = graph.nodes[i - 2];
            live[l] = true;
            live[h] = true;
        }
    }
    let mut remap = vec![0, 1];
    let mut out = vec![];
    let mut count = vec![Count::default(), Count::one()];
    // solutions 中每个根都只含一个味数，因此其可达路径从不跳位。
    // 跨味数联合根可有跳位，其总数另按互斥的味数组相加。
    for (i, [k, l, h]) in graph.nodes.into_iter().enumerate() {
        if live[i + 2] {
            let l = remap[l];
            let h = remap[h];
            let mut ways = count[l].clone();
            ways.add(&count[h]);
            count.push(ways);
            out.push([k, l, h]);
            remap.push(out.len() + 1);
        } else {
            remap.push(0);
        }
    }
    for e in solutions.iter_mut().flatten() {
        e.root = remap[e.root];
    }
    *joint = remap[*joint];
    (out, count)
}

fn winners(table: &[Option<Entry>]) -> Vec<usize> {
    let mut best = vec![];
    let mut square_max = Count::default();
    for (k, entry) in table.iter().enumerate() {
        let Some(e) = entry else { continue };
        let sq = square(e.dot);
        let ordering = if let Some(&old) = best.first() {
            compare(
                &times(&sq, &wide(old as u128)),
                &times(&square_max, &wide(k as u128)),
            )
        } else {
            Ordering::Greater
        };
        if ordering == Ordering::Greater {
            best.clear();
            square_max = sq;
        }
        if ordering != Ordering::Less {
            best.push(k);
        }
    }
    best
}

pub fn query(req: &Value) -> Result<Value> {
    let family = &req["family"];
    let keys = Vec::<&str>::deserialize(&family["order"])?;
    let mut seen = HashSet::new();
    ensure!(
        keys.iter().all(|&s| !s.trim().is_empty() && seen.insert(s)),
        "药名为空或重复"
    );
    let root = number(&family["root"])?;
    let mut rows = vec![[keys.len(), 0, 0], [keys.len(), 1, 1]];
    rows.extend(nodes(family, keys.len(), false)?);
    ensure!(root < rows.len(), "根号越界");
    ensure!(
        rows[2..].iter().collect::<HashSet<_>>().len() == rows.len() - 2,
        "分叉重复"
    );
    let weights = BTreeMap::<&str, u64>::deserialize(&req["weights"])?;
    ensure!(weights.keys().all(|s| !s.trim().is_empty()), "权重项缺名");
    let mut norm = Count::default();
    for &w in weights.values() {
        norm.add(&square(u128::from(w)));
    }
    let ordered: Vec<_> = keys
        .iter()
        .map(|s| weights.get(s).copied().unwrap_or(0))
        .collect();
    let (mut graph, mut table) = optimize(&rows, root, &ordered);
    let empty = table[0].take().is_some();
    let defined = !norm.0.is_empty();
    let sizes = if defined { winners(&table) } else { vec![] };
    let mut joint = graph.gate(
        Op::Any,
        sizes
            .iter()
            .filter_map(|&k| table[k].map(|e| e.root))
            .collect(),
    );
    let (nodes, counts) = compact(graph, &mut table, &mut joint);
    let graph = json!({"order":keys,"nodes":nodes});
    let mut by_size = vec![];
    let mut best = Value::Null;
    for (k, entry) in table.iter().enumerate() {
        let Some(e) = entry else { continue };
        let mut cos2 = Value::Null;
        let mut degrees = Value::Null;
        if defined {
            let den = times(&norm, &wide(k as u128));
            cos2 = fraction(e.dot, &den)?;
            degrees = json!(
                gap(&den, &square(e.dot))?
                    .sqrt()
                    .atan2(e.dot as f64)
                    .to_degrees()
            );
        }
        if sizes.first() == Some(&k) {
            let mut ties = Count::default();
            for &j in &sizes {
                if let Some(w) = table[j] {
                    ties.add(&counts[w.root]);
                }
            }
            best = json!({"sizes":sizes,"root":joint,"count":ties.decimal(),"cos2":cos2,
                "degrees":degrees,"witness":witness(&graph,joint)?});
        }
        by_size.push(
            json!({"k":k,"dot":e.dot.to_string(),"cos2":cos2,"degrees":degrees,
            "root":e.root,"count":counts[e.root].decimal(),"witness":witness(&graph,e.root)?}),
        );
    }
    Ok(json!({"norm2":norm.decimal(),"empty":empty,"graph":graph,"by_size":by_size,"best":best}))
}

pub fn verify(req: &Value, out: &Value) -> Result<()> {
    let mut expected = query(req)?;
    let approx = |row: &mut Value, submitted: &Value| -> Result<()> {
        if let Some(angle) = row["degrees"].as_f64() {
            let degrees = submitted["degrees"].as_f64().context("缺少显示角度")?;
            ensure!((angle - degrees).abs() <= 1e-10, "显示角度不符");
            row["degrees"] = submitted["degrees"].clone();
        }
        Ok(())
    };
    approx(&mut expected["best"], &out["best"])?;
    for (i, row) in expected["by_size"]
        .as_array_mut()
        .context("缺少分组")?
        .iter_mut()
        .enumerate()
    {
        approx(row, &out["by_size"][i])?;
    }
    ensure!(expected == *out, "方向最优图、分组或见证错误");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::diagram::{
        compile_spec,
        index::{rank, select},
    };

    #[test]
    fn tied_sizes_and_omitted_sizes() -> Result<()> {
        // 恰可选第一项或全部。点积分别为 1、2，除以范数后方向并列。
        let spec = json!({"inputs":["a","b","c","d"],"rules":{
            "ok":{"kind":"约束","any":[["a","!b","!c","!d"],["a","b","c","d"]]}}});
        let mut family = compile_spec(&spec, &BTreeSet::new())?;
        family["root"] = family["domain"].clone();
        let req = json!({"family":family,"weights":{"a":1,"b":1}});
        let mut out = query(&req)?;
        assert_eq!(out["by_size"].as_array().unwrap().len(), 2);
        assert_eq!(out["best"]["sizes"], json!([1, 4]));
        assert_eq!(out["best"]["cos2"], json!(["1", "2"]));
        let r = number(&out["best"]["root"])?;
        assert_eq!(select(&out["graph"], r, &json!(0))?, json!(["a"]));
        assert_eq!(
            select(&out["graph"], r, &json!(1))?,
            json!(["a", "b", "c", "d"])
        );
        assert_eq!(rank(&out["graph"], r, &["b".into()].into())?, None);
        verify(&req, &out)?;
        out["best"]["count"] = json!("1");
        assert!(verify(&req, &out).is_err());
        Ok(())
    }

    #[test]
    fn zero_direction_outside_weight_and_empty_solution() -> Result<()> {
        let mut req = json!({"family":{"order":["x","y","z"],"root":1,"nodes":[]},"weights":{}});
        let out = query(&req)?;
        assert_eq!(out["empty"], true);
        assert!(out["best"].is_null());
        assert!(out["by_size"][0]["degrees"].is_null());
        assert_eq!(out["by_size"][1]["count"], "3");
        req["weights"] = json!({"other":1});
        let out = query(&req)?;
        assert_eq!(out["best"]["cos2"], json!(["0", "1"]));
        assert_eq!(out["best"]["count"], "7");
        assert_eq!(out["best"]["sizes"], json!([1, 2, 3]));
        req["family"] = json!({"order":[],"root":1,"nodes":[]});
        let out = query(&req)?;
        assert!(out["best"].is_null() && out["empty"] == true);
        req["family"]["root"] = json!(0);
        let out = query(&req)?;
        assert!(out["best"].is_null() && out["empty"] == false);
        Ok(())
    }

    #[test]
    fn full_width_weights_and_near_parallel() -> Result<()> {
        let m = u64::MAX;
        let mut req = json!({"family":{"order":["x","y"],"nodes":[],"root":1},
            "weights":{"x":m,"y":m,"z":m}});
        let out = query(&req)?;
        assert_eq!(out["norm2"], "1020847100762815390279443357853047324675");
        assert_eq!(out["by_size"][1]["dot"], "36893488147419103230");
        assert_eq!(out["best"]["cos2"], json!(["2", "3"]));
        req["weights"] = json!({"x":m,"y":m-1});
        let out = query(&req)?;
        assert!(out["best"]["degrees"].as_f64().unwrap() > 0.0);
        assert_eq!(out["by_size"][0]["witness"], json!(["x"]));
        Ok(())
    }

    #[test]
    fn all_two_hundred_fifty_positions() -> Result<()> {
        let order: Vec<_> = (0..250).map(|i| format!("x{i}")).collect();
        let req = json!({"family":{"order":order,"nodes":[],"root":1},"weights":{"outside":1}});
        let out = query(&req)?;
        assert_eq!(out["by_size"].as_array().unwrap().len(), 250);
        let bin = &out["by_size"][124];
        assert_eq!(
            bin["count"],
            "91208366928185711600087718663295946582847985411225264672245111235434562752"
        );
        assert_eq!(
            out["best"]["count"],
            "1809251394333065553493296640760748560207343510400633813116524750123642650623"
        );
        let r = number(&bin["root"])?;
        let i = json!("100000000000000000000000000000000");
        let answer = select(&out["graph"], r, &i)?;
        assert_eq!(answer.as_array().unwrap().len(), 125);
        assert_eq!(
            rank(&out["graph"], r, &BTreeSet::deserialize(&answer)?)?.as_deref(),
            i.as_str()
        );
        Ok(())
    }

    #[test]
    fn malformed() {
        let mut req =
            json!({"family":{"order":["x"],"nodes":[[0,0,2]],"root":2},"weights":{"x":2}});
        assert!(query(&req).is_err());
        req["family"]["nodes"][0][2] = json!(1);
        for value in [json!("1"), json!(false), json!(2.0), json!(-1)] {
            req["weights"]["x"] = value;
            assert!(query(&req).is_err());
        }
    }
}
