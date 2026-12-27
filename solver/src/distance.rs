//! 对每处参考制本，在全部极小药组中反求最少增删。
//! 只比较主列逐位显示名。计数相同的制本不因此取得相同适用证。
use crate::{value::*, versions::Versions};
use anyhow::{Context, Result, ensure};
use serde::Deserialize;
use serde_json::{Value, json};

pub fn members(v: &Value) -> Result<Vec<String>> {
    array(&v["slots"])?
        .iter()
        .filter(|s| s["role"] == "member")
        .map(|s| Ok(string(&s["material"])?.to_owned()))
        .collect()
}

pub fn difference(base: &[String], chosen: &Set) -> Value {
    let mut add = chosen.clone();
    let mut remove = vec![];
    let mut kept = vec![];
    for (position, item) in base.iter().enumerate() {
        if add.remove(item) {
            kept.push(position + 1);
        } else {
            remove.push(json!({"name":item,"position":position+1}));
        }
    }
    json!({"add":add,"remove":remove,"kept_positions":kept,"changes":remove.len()+add.len()})
}

struct Index<'a> {
    keys: Vec<&'a str>,
    nodes: Vec<[usize; 3]>,
    root: usize,
}
impl<'a> Index<'a> {
    fn read(out: &'a Value) -> Result<Self> {
        let keys = list(&out["order"])?;
        let family = &out["common"]["family"];
        let nodes = Vec::<[usize; 3]>::deserialize(&family["nodes"])?;
        let root = number(&family["root"])?;
        ensure!(root < nodes.len() + 2, "极小族根越界");
        for (j, &[k, l, h]) in nodes.iter().enumerate() {
            ensure!(
                k % 2 == 1 && k / 2 < keys.len() && l < j + 2 && h > 0 && h < j + 2,
                "药位族异常"
            );
        }
        Ok(Self { keys, nodes, root })
    }
    // 空列需要删去所有原位。从低支转到高支，若原列有此名便少删一位，否则须加一位。
    fn closest(&self, base: &[String]) -> Result<(usize, Set)> {
        let supplied = base.iter().collect::<std::collections::BTreeSet<_>>();
        let mut costs = vec![i64::MAX / 2, base.len() as i64];
        let mut take = vec![false, false];
        for &[k, l, h] in &self.nodes {
            let step = if supplied.iter().any(|x| x.as_str() == self.keys[k / 2]) {
                -1
            } else {
                1
            };
            let (lo, hi) = (costs[l], costs[h] + step);
            costs.push(lo.min(hi));
            take.push(hi < lo);
        }
        let mut u = self.root;
        let mut selected = Set::new();
        while u > 1 {
            let [k, l, h] = self.nodes[u - 2];
            if take[u] {
                selected.insert(self.keys[k / 2].into());
                u = h;
            } else {
                u = l;
            }
        }
        ensure!(u == 1, "没有可比较的药组");
        let d = usize::try_from(costs[self.root])?;
        ensure!(
            base.len() + selected.len() - 2 * selected.iter().filter(|s| base.contains(*s)).count()
                == d,
            "增删回代不合"
        );
        Ok((d, selected))
    }
}
pub fn nearest(versions: &Versions, out: &Value) -> Result<Value> {
    let index = Index::read(out)?;
    if index.root == 0 {
        return Ok(Value::Null);
    }
    let mut best = usize::MAX;
    let mut adjusted = vec![];
    let mut n = 0;
    for r in versions.iter() {
        n += 1;
        let baseline = members(r)?;
        let (cost, proposal) = index.closest(&baseline)?;
        if cost < best {
            adjusted.clear();
            best = cost;
        }
        if cost == best {
            let delta = difference(&baseline, &proposal);
            ensure!(number(&delta["changes"])? == best, "不同计数");
            adjusted.push(
                json!({"id":r["id"],"book":r["book"],"line":r["line"],"name":r["name"],
                "base":baseline,"witness":proposal,"delta":delta}),
            );
        }
    }
    ensure!(n > 0, "制本目录为空");
    Ok(json!({"compared":n,"minimum":best,"versions":adjusted}))
}

/// 对史案一一复算，不改变已有解域。每列单独保存一个同距见证。
pub fn from_examples(out: &Value, examples: &Value) -> Result<Value> {
    let index = Index::read(out)?;
    let mut comparisons = vec![];
    if index.root == 0 {
        return Ok(json!([]));
    }
    for row in array(examples)? {
        let labels = Vec::<String>::deserialize(&row["members"])?;
        let base = labels
            .into_iter()
            .filter(|s| !s.is_empty())
            .collect::<Vec<_>>();
        let (_, s) = index.closest(&base)?;
        comparisons.push(json!({"id":row.get("id").context("缺少原案号")?,"witness":s,"delta":difference(&base,&s)}));
    }
    Ok(json!(comparisons))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn multiplicity_and_shared_positions() -> Result<()> {
        let problem =
            json!({"worlds":[{"id":"t","needs":{"u":[["a"],["b","c"]],"v":[["d"],["c"]]}}]});
        let result = crate::diagram::cover::query(&problem)?;
        let i = Index::read(&result)?;
        for roster in [vec!["a", "a"], vec!["b", "c"], vec!["d", "c", "a"], vec![]] {
            let base = roster.iter().map(|x| x.to_string()).collect::<Vec<_>>();
            let (cost, solution) = i.closest(&base)?;
            let all = array(&result["common"]["minimal"])?;
            assert!(all.contains(&json!(solution)));
            assert_eq!(
                cost,
                all.iter()
                    .map(|s| number(&difference(&base, &strings(s).unwrap())["changes"]).unwrap())
                    .min()
                    .unwrap()
            );
        }
        Ok(())
    }
}
