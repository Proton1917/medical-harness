//! 药名出现次数向量与各组方的方向。系数按入选数、同名点积分组，
//! 只保留每组的计数和一个见证。完整解的跳位可任选，极小族的跳位只能不选。
use super::{Count, Node, Zdd, nodes, number};
use anyhow::{Context, Result, ensure};
use serde::Deserialize;
use serde_json::{Value, json};
use std::cmp::Ordering;
use std::collections::{BTreeMap, HashMap, HashSet};

struct Family {
    rows: Vec<Node>,
    root: usize,
    minimal: bool,
}

impl Family {
    fn read(data: &Value, width: usize, minimal: bool) -> Result<Self> {
        let root = number(&data["root"])?;
        let mut rows = vec![[width, 0, 0], [width, 1, 1]];
        let mut unique = HashSet::new();
        for mut node in nodes(data, if minimal { 2 * width } else { width }, minimal)? {
            if minimal {
                ensure!(node[0] % 2 == 1, "药组不能包含否定药位");
                node[0] /= 2;
            }
            ensure!(unique.insert(node), "图中分叉重复");
            rows.push(node);
        }
        ensure!(root < rows.len(), "药组根号越界");
        Ok(Self {
            rows,
            root,
            minimal,
        })
    }

    /// 从完整解自底向上求极小解。高支去掉所有包含低支某个解的成员，
    /// 再将提交族读入同一张零抑制图，比较规范根号。
    fn check_minimal(&self, submitted: &Self) -> Result<()> {
        let mut z = Zdd::default();
        let mut ids = vec![0, 1];
        for &[k, l, h] in &self.rows[2..] {
            let keep = z.without(ids[h], ids[l]);
            ids.push(z.node(k, ids[l], keep));
        }
        let expected = ids[self.root];
        ids.truncate(2);
        for &[k, l, h] in &submitted.rows[2..] {
            ids.push(z.node(k, ids[l], ids[h]));
        }
        ensure!(expected == ids[submitted.root], "极小族与完整解不符");
        Ok(())
    }

    fn branches(&self, r: usize, i: usize) -> [usize; 2] {
        let [k, l, h] = self.rows[r];
        if k == i {
            [l, h]
        } else if self.minimal {
            [r, 0]
        } else {
            [r, r]
        }
    }

    fn distribution(&self, weights: &[usize]) -> BTreeMap<(usize, usize), Bin> {
        let mut states = HashMap::new();
        if self.root != 0 {
            states.insert(
                (self.root, 0, 0),
                Bin {
                    count: Count::one(),
                    path: vec![],
                },
            );
        }
        for (i, &weight) in weights.iter().enumerate() {
            let mut next = HashMap::new();
            for ((r, a, b), entry) in states {
                let [low, high] = self.branches(r, i);
                if low != 0 {
                    next.entry((low, a, b))
                        .or_insert_with(Bin::default)
                        .merge(&entry);
                }
                if high != 0 {
                    let mut taken = entry;
                    taken.path.push(i);
                    next.entry((high, a + 1, b + weight))
                        .or_insert_with(Bin::default)
                        .merge(&taken);
                }
            }
            states = next;
        }
        states
            .into_iter()
            .map(|((_, a, b), entry)| ((a, b), entry))
            .collect()
    }
}

#[derive(Default)]
struct Bin {
    count: Count,
    path: Vec<usize>,
}

impl Bin {
    fn merge(&mut self, other: &Self) {
        // 同一项数下，首个入选位置越靠后，按低支在先的次序越早。
        if self.count.0.is_empty() || self.path < other.path {
            self.path.clone_from(&other.path);
        }
        self.count.add(&other.count);
    }
}

fn gcd(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        (a, b) = (b, a % b)
    }
    a
}

fn product(x: u128, y: u128) -> Result<u128> {
    x.checked_mul(y).context("夹角有理数乘积超界")
}

type Bins = BTreeMap<(usize, usize), Bin>;

fn extreme(bins: &Bins, keys: &[&str], norm: u128, want: Ordering) -> Result<Value> {
    if norm == 0 {
        return Ok(Value::Null);
    }
    let mut best: Option<(usize, usize)> = None;
    let mut ties = Count::default();
    for (&(a, b), bin) in bins {
        if a == 0 {
            continue;
        }
        let comparison = if let Some((n, dot)) = best {
            // 参照列不变。按 b²/a 的精确大小比较，跨不同项数累加并列数。
            product((b as u128).pow(2), n as u128)?.cmp(&product((dot as u128).pow(2), a as u128)?)
        } else {
            want
        };
        if comparison == want {
            best = Some((a, b));
            ties = bin.count.clone();
        } else if comparison == Ordering::Equal {
            ties.add(&bin.count);
        }
    }
    let Some((a, b)) = best else {
        return Ok(Value::Null);
    };
    let top = (b as u128).pow(2);
    let bottom = product(a as u128, norm)?;
    ensure!(top <= bottom, "点积超过范数乘积");
    let div = gcd(top, bottom);
    let cos2 = [u64::try_from(top / div)?, u64::try_from(bottom / div)?];
    let degrees = ((bottom - top) as f64).sqrt().atan2(b as f64).to_degrees();
    let witness: Vec<_> = bins[&(a, b)].path.iter().map(|&i| keys[i]).collect();
    Ok(json!({"a":a,"b":b,"cos2":cos2,"degrees":degrees,"count":ties.decimal(),"witness":witness}))
}

fn describe(
    family: &Family,
    keys: &[&str],
    weights: &[usize],
    norm: u128,
    expected: Option<&Value>,
) -> Result<Value> {
    let bins = family.distribution(weights);
    let mut total = Count::default();
    let mut undefined = Count::default();
    let mut distribution = Vec::new();
    for (&(a, b), bin) in &bins {
        total.add(&bin.count);
        if a == 0 || norm == 0 {
            undefined.add(&bin.count);
        }
        distribution.push(json!([a, b, bin.count.decimal()]));
    }
    let count = total.decimal();
    if let Some(n) = expected {
        ensure!(
            n.as_str() == Some(count.as_str())
                || n.as_u64().is_some_and(|v| v.to_string() == count),
            "药组计数与图不符"
        );
    }
    Ok(
        json!({"count":count,"undefined":undefined.decimal(),"distribution":distribution,
        "best":extreme(&bins,keys,norm,Ordering::Greater)?,
        "worst":extreme(&bins,keys,norm,Ordering::Less)?}),
    )
}

pub fn query(req: &Value) -> Result<Value> {
    let family = &req["family"];
    let keys = Vec::<&str>::deserialize(&family["order"])?;
    let mut seen = HashSet::new();
    ensure!(
        keys.iter().all(|&k| !k.trim().is_empty() && seen.insert(k)),
        "药组名称重复或为空"
    );
    let mut counts = HashMap::new();
    for word in Vec::<&str>::deserialize(&req["reference"])? {
        ensure!(!word.trim().is_empty(), "参照药名为空");
        *counts.entry(word).or_insert(0usize) += 1;
    }
    // 参照列在候选图之外的药名也贡献平方范数。
    let norm: u128 = counts.values().map(|&n| (n as u128).pow(2)).sum();
    let weights: Vec<_> = keys
        .iter()
        .map(|k| counts.get(k).copied().unwrap_or(0))
        .collect();
    let main = Family::read(family, keys.len(), false)?;
    let minimal = if let Some(raw) = family.get("minimal") {
        let small = Family::read(raw, keys.len(), true)?;
        main.check_minimal(&small)?;
        describe(&small, &keys, &weights, norm, family.get("min_count"))?
    } else {
        ensure!(family.get("min_count").is_none(), "缺少极小族");
        Value::Null
    };
    let all = describe(&main, &keys, &weights, norm, family.get("count"))?;
    Ok(json!({"reference_norm2":u64::try_from(norm)?,"all":all,"minimal":minimal}))
}

/// 真值、计数、极值分数和见证逐项精确比较，仅反三角函数的显示值容许舍入误差。
pub fn verify(req: &Value, out: &Value) -> Result<()> {
    let mut expected = query(req)?;
    for kind in ["all", "minimal"] {
        for edge in ["best", "worst"] {
            if let Some(angle) = expected[kind][edge]["degrees"].as_f64() {
                let stated = out[kind][edge]["degrees"].as_f64().context("缺少角度")?;
                ensure!((angle - stated).abs() <= 1e-10, "角度与余弦平方不符");
                expected[kind][edge]["degrees"] = out[kind][edge]["degrees"].clone();
            }
        }
    }
    ensure!(expected == *out, "药组方向分布、计数或极值见证错误");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn skipped_positions_and_repeated_reference() -> Result<()> {
        // 乙必选。甲、丙在完整图上自由，在极小族内不取。
        let req = json!({"family":{"order":["甲","乙","丙"],"nodes":[[1,0,1]],"root":2,"count":"4",
            "minimal":{"nodes":[[3,0,1]],"root":2},"min_count":1},"reference":["乙","乙","甲","丁"]});
        let mut result = query(&req)?;
        assert_eq!(result["reference_norm2"], 6);
        assert_eq!(
            result["all"]["distribution"],
            json!([[1, 2, "1"], [2, 2, "1"], [2, 3, "1"], [3, 3, "1"]])
        );
        assert_eq!(result["all"]["best"]["witness"], json!(["甲", "乙"]));
        assert_eq!(result["all"]["best"]["cos2"], json!([3, 4]));
        assert_eq!(result["minimal"]["best"]["cos2"], json!([2, 3]));
        assert_eq!(result["minimal"]["count"], "1");
        verify(&req, &result)?;
        result["all"]["best"]["witness"] = json!(["丙"]);
        assert!(verify(&req, &result).is_err());
        Ok(())
    }

    #[test]
    fn empty_and_orthogonal() -> Result<()> {
        let mut req =
            json!({"family":{"order":["甲","乙"],"nodes":[],"root":1},"reference":["丙"]});
        let o = query(&req)?;
        assert_eq!(o["all"]["undefined"], "1");
        assert_eq!(o["all"]["worst"]["count"], "3");
        assert_eq!(o["all"]["best"]["cos2"], json!([0, 1]));
        assert_eq!(o["all"]["best"]["witness"], json!(["乙"]));
        assert!(o["minimal"].is_null());
        req["reference"] = json!([]);
        let o = query(&req)?;
        assert_eq!(o["all"]["undefined"], "4");
        assert!(o["all"]["best"].is_null());
        req["family"]["root"] = json!(0);
        let o = query(&req)?;
        assert_eq!(o["all"]["count"], "0");
        assert_eq!(o["all"]["undefined"], "0");
        assert_eq!(o["all"]["distribution"], json!([]));
        Ok(())
    }

    #[test]
    fn exact_large_coefficients() -> Result<()> {
        let names: Vec<_> = (0..200).map(|i| format!("m{i}")).collect();
        let req = json!({"family":{"order":names,"nodes":[],"root":1},"reference":["m0"]});
        let result = query(&req)?;
        let full = &result["all"];
        assert_eq!(
            full["count"],
            "1606938044258990275541962092341162602522202993782792835301376"
        );
        assert_eq!(full["best"]["witness"], json!(["m0"]));
        assert_eq!(
            full["worst"]["count"],
            "803469022129495137770981046170581301261101496891396417650687"
        );
        assert_eq!(full["distribution"].as_array().unwrap().len(), 400);
        Ok(())
    }

    #[test]
    fn invalid_input_and_incorrect_minimal_family() {
        let mut req = json!({"family":{"order":["a","b"],"nodes":[[0,0,1]],"root":2,
            "minimal":{"nodes":[[3,0,1]],"root":2},"min_count":1},"reference":["a"]});
        assert!(query(&req).is_err());
        req["family"]["minimal"]["nodes"][0][0] = json!(1);
        req["family"]["count"] = json!("1");
        assert!(query(&req).is_err());
        req["family"]["count"] = json!("2");
        assert!(query(&req).is_ok());
        req["family"]["order"][1] = json!("a");
        assert!(query(&req).is_err());
    }
}
