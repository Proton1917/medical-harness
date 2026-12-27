//! 完整满足赋值的零基序号。依自由项次序先假后真，跳过的项也分别占两支。
//! 极小补证族跳过的项只能不取，不能使用这里的编号。

use super::{Count, Node, nodes};
use anyhow::{Context, Result, ensure};
use serde::Deserialize;
use serde_json::{Value, json};
use std::collections::{BTreeSet, HashSet};

impl Count {
    fn read_index(value: &Value) -> Result<Self> {
        let number;
        let text = if let Some(s) = value.as_str() {
            s
        } else {
            number = value
                .as_u64()
                .context("序号须为非负整数或十进制字符串")?
                .to_string();
            &number
        };
        ensure!(
            !text.is_empty() && text.bytes().all(|b| b.is_ascii_digit()),
            "序号须为非负十进制整数"
        );
        let words = text
            .trim_start_matches('0')
            .as_bytes()
            .rchunks(Self::BASE.ilog10() as usize)
            .map(|chunk| {
                chunk
                    .iter()
                    .fold(0u32, |n, &b| 10 * n + u32::from(b - b'0'))
            })
            .collect();
        Ok(Self(words))
    }

    fn less(&self, other: &Self) -> bool {
        self.0
            .len()
            .cmp(&other.0.len())
            .then_with(|| self.0.iter().rev().cmp(other.0.iter().rev()))
            .is_lt()
    }

    fn normalize(&mut self) {
        while self.0.last() == Some(&0) {
            self.0.pop();
        }
    }

    fn subtract(&mut self, smaller: &Self) -> Result<()> {
        ensure!(!self.less(smaller), "计数差为负");
        let mut borrow = 0;
        for (i, word) in self.0.iter_mut().enumerate() {
            let sub = u64::from(smaller.0.get(i).copied().unwrap_or(0)) + borrow;
            let x = u64::from(*word);
            borrow = u64::from(x < sub);
            *word = (x + borrow * Self::BASE - sub) as u32;
        }
        self.normalize();
        Ok(())
    }

    fn half(&self) -> Result<Self> {
        let mut result = self.clone();
        let mut carry = 0;
        for word in result.0.iter_mut().rev() {
            let n = carry * Self::BASE + u64::from(*word);
            *word = (n / 2) as u32;
            carry = n % 2;
        }
        ensure!(carry == 0, "自由分支未能等分");
        result.normalize();
        Ok(result)
    }
}

struct Table<'a> {
    order: Vec<&'a str>,
    rows: Vec<Node>,
    counts: Vec<Count>,
    root: usize,
}

impl<'a> Table<'a> {
    fn read(cert: &'a Value, root: usize) -> Result<Self> {
        let order = Vec::<&str>::deserialize(&cert["order"])?;
        let mut keys = HashSet::new();
        ensure!(
            order.iter().all(|&s| !s.is_empty() && keys.insert(s)),
            "自由项缺名或重复"
        );
        let n = order.len();
        let mut rows = vec![[n, 0, 0], [n, 1, 1]];
        rows.extend(nodes(cert, n, false)?);
        ensure!(root < rows.len(), "根号越界");
        let mut seen = HashSet::new();
        let mut live = vec![false; rows.len()];
        live[root] = true;
        for i in (2..rows.len()).rev() {
            ensure!(seen.insert(rows[i]), "重复分叉 {i}");
            if live[i] {
                let [_, lo, hi] = rows[i];
                live[lo] = true;
                live[hi] = true;
            }
        }

        // counts[r] 计从本节点所在位起的满足后缀。跳到子节点前的自由位单独乘入。
        let mut counts = vec![Count::default(); rows.len()];
        counts[1] = Count::one();
        for i in 2..rows.len() {
            if live[i] {
                let [k, lo, hi] = rows[i];
                let mut count = counts[lo].shifted(rows[lo][0] - k - 1);
                count.add(&counts[hi].shifted(rows[hi][0] - k - 1));
                counts[i] = count;
            }
        }
        Ok(Self {
            order,
            rows,
            counts,
            root,
        })
    }

    fn total(&self) -> Count {
        self.counts[self.root].shifted(self.rows[self.root][0])
    }

    /// 在当前前缀下，低支占连续的第一段，高支紧随其后。
    /// 连续跳位时直接将前缀的余量等分，不必从终点反复重算。
    fn walk(
        &self,
        mut remaining: Count,
        mut high: impl FnMut(&'a str, &Count) -> Result<bool>,
    ) -> Result<bool> {
        let mut r = self.root;
        for (i, &name) in self.order.iter().enumerate() {
            if r == 0 {
                return Ok(false);
            }
            let [k, lo, hi] = self.rows[r];
            let low = if k == i {
                self.counts[lo].shifted(self.rows[lo][0] - i - 1)
            } else {
                remaining.half()?
            };
            if high(name, &low)? {
                remaining.subtract(&low)?;
                if k == i {
                    r = hi;
                }
            } else {
                remaining = low;
                if k == i {
                    r = lo;
                }
            }
        }
        Ok(r == 1)
    }
}

/// 从完整满足赋值中读一行，按自由项的原次序返回取真的名称。
pub fn select(cert: &Value, root: usize, rank: &Value) -> Result<Value> {
    let table = Table::read(cert, root)?;
    let mut index = Count::read_index(rank)?;
    let total = table.total();
    ensure!(index.less(&total), "完整赋值序号越界");
    let mut selected = Vec::new();
    let ok = table.walk(total, |name, low| {
        let take = !index.less(low);
        if take {
            index.subtract(low)?;
            selected.push(name);
        }
        Ok(take)
    })?;
    ensure!(ok && index.0.is_empty(), "完整赋值序号与计数不符");
    Ok(json!(selected))
}

/// 其余自由项均取假。选择在自由项域内但不满足时无序号。
pub fn rank(cert: &Value, root: usize, chosen: &BTreeSet<String>) -> Result<Option<String>> {
    let table = Table::read(cert, root)?;
    let inside = table.order.iter().filter(|&&s| chosen.contains(s)).count();
    ensure!(inside == chosen.len(), "选择包含自由域外的名称");
    let mut index = Count::default();
    let ok = table.walk(table.total(), |name, low| {
        let take = chosen.contains(name);
        if take {
            index.add(low);
        }
        Ok(take)
    })?;
    Ok(ok.then(|| index.decimal()))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ordered_assignments_with_gaps() -> Result<()> {
        // 二位或四位取真，其余位自由。输入次序与字典序故意不同。
        let order = ["乙", "丁", "丙", "甲", "戊"];
        let cert = json!({"order":order,"nodes":[[3,0,1],[1,2,1]]});
        let mut n = 0;
        for bits in 0..32 {
            let names: Vec<_> = order
                .iter()
                .enumerate()
                .filter_map(|(i, &s)| (bits & (16 >> i) != 0).then_some(s))
                .collect();
            let chosen: BTreeSet<_> = names.iter().map(|&s| s.to_owned()).collect();
            let got = rank(&cert, 3, &chosen)?;
            if bits & 10 == 0 {
                assert_eq!(got, None);
            } else {
                assert_eq!(got, Some(n.to_string()));
                assert_eq!(select(&cert, 3, &json!(n))?, json!(names));
                n += 1;
            }
        }
        assert_eq!(n, 24);
        assert!(select(&cert, 3, &json!(n)).is_err());
        Ok(())
    }

    #[test]
    fn endpoints() -> Result<()> {
        let c = json!({"order":[],"nodes":[]});
        assert_eq!(rank(&c, 0, &BTreeSet::new())?, None);
        assert_eq!(rank(&c, 1, &BTreeSet::new())?, Some("0".into()));
        assert_eq!(select(&c, 1, &json!("000"))?, json!([]));
        assert!(select(&c, 0, &json!(0)).is_err());
        assert!(select(&c, 1, &json!(1)).is_err());
        Ok(())
    }

    #[test]
    fn large_index_and_borrow() -> Result<()> {
        let order: Vec<_> = (0..200).map(|i| format!("v{i}")).collect();
        let c = json!({"order":order,"nodes":[]});
        let last = "1606938044258990275541962092341162602522202993782792835301375";
        let bound = "1606938044258990275541962092341162602522202993782792835301376";
        assert_eq!(select(&c, 1, &json!(last))?, json!(order));
        assert_eq!(
            rank(&c, 1, &order.into_iter().collect())?.as_deref(),
            Some(last)
        );
        assert!(select(&c, 1, &json!(bound)).is_err());
        assert_eq!(
            select(&c, 1, &json!("18446744073709551616"))?,
            json!(["v135"])
        );
        let n = json!("1000000000000000000000000000000000000000000000");
        let row = select(&c, 1, &n)?;
        assert_eq!(
            rank(&c, 1, &BTreeSet::deserialize(&row)?)?.as_deref(),
            n.as_str()
        );
        Ok(())
    }

    #[test]
    fn reject_invalid_requests_and_graphs() {
        let c = json!({"order":["a"],"nodes":[[0,0,1]]});
        for bad in [
            json!(""),
            json!("+1"),
            json!(" 1"),
            json!("1.0"),
            json!(-1),
            json!(1.0),
            json!(false),
            json!(null),
            json!("０"),
        ] {
            assert!(select(&c, 2, &bad).is_err());
        }
        assert!(rank(&c, 2, &["b".to_owned()].into()).is_err());
        assert!(rank(&c, usize::MAX, &BTreeSet::new()).is_err());
        for invalid in [
            json!({"order":["a","a"],"nodes":[]}),
            json!({"order":["a"],"nodes":[[0,0,1],[0,0,1]]}),
            json!({"order":["a"],"nodes":[[0,0,1],[0,2,1]]}),
            json!({"order":["a"],"nodes":[[0,0,u64::MAX]]}),
            json!({"order":["a"],"nodes":[[0,1,1]]}),
        ] {
            assert!(select(&invalid, 1, &json!(0)).is_err());
            assert!(rank(&invalid, 1, &BTreeSet::new()).is_err());
        }
    }
}
