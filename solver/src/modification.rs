//! 条件在改方前判定。补全资料、逐支执行与全方复核分别进行。
//! 量按所给单位的正整数刻度表示，不默换药位、制法或单位。
use anyhow::{Context, Result, ensure};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

mod checks;
mod rules;

#[derive(Default, Clone, Copy, PartialEq, Deserialize, Serialize)]
#[serde(rename_all = "lowercase")]
enum Mode {
    #[default]
    Stack,
    Strict,
    Split,
}

#[derive(Clone, Debug, Eq, PartialEq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Slot {
    key: String,
    amount: u64,
    unit: String,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    prep: String,
}

#[derive(Clone, Debug, PartialEq, Deserialize)]
#[serde(tag = "op", rename_all = "lowercase", deny_unknown_fields)]
enum Edit {
    Remove {
        key: String,
    },
    Set(Slot),
    Add {
        key: String,
        amount: u64,
        unit: String,
    },
}

impl Edit {
    fn key(&self) -> &str {
        match self {
            Self::Remove { key } | Self::Add { key, .. } => key,
            Self::Set(slot) => &slot.key,
        }
    }

    fn compatible(&self, other: &Edit, strict: bool) -> bool {
        if self.key() != other.key() {
            return true;
        }
        match (self, other) {
            (Self::Remove { .. }, Self::Remove { .. }) => !strict,
            (Self::Add { unit: a, .. }, Self::Add { unit: b, .. }) => a == b,
            (Self::Set(a), Self::Set(b)) => a == b,
            _ => false,
        }
    }

    fn apply(&self, slots: &mut Vec<Slot>, strict: bool) -> Result<()> {
        let pos = slots.iter().position(|s| s.key == self.key());
        match self {
            Self::Remove { key } => {
                if let Some(i) = pos {
                    slots.remove(i);
                } else {
                    ensure!(!strict, "去药时缺位，{key}");
                }
            }
            Self::Set(slot) => {
                if let Some(i) = pos {
                    slots[i] = slot.clone();
                } else {
                    slots.push(slot.clone());
                }
            }
            Self::Add { key, amount, unit } => {
                if let Some(i) = pos {
                    let slot = &mut slots[i];
                    ensure!(slot.unit == *unit, "增量与原单位不合，{key}");
                    slot.amount = slot
                        .amount
                        .checked_add(*amount)
                        .context("合计量超出刻度范围")?;
                } else {
                    slots.push(Slot {
                        key: key.clone(),
                        amount: *amount,
                        unit: unit.clone(),
                        prep: String::new(),
                    });
                }
            }
        }
        Ok(())
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Branch {
    name: String,
    #[serde(default)]
    when: BTreeMap<String, bool>,
    edits: Vec<Edit>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Program {
    base: Vec<Slot>,
    branches: Vec<Branch>,
    #[serde(default)]
    yes: Vec<String>,
    #[serde(default)]
    no: Vec<String>,
    #[serde(default)]
    mode: Mode,
}

impl Program {
    fn observations(&self) -> Result<BTreeMap<&str, bool>> {
        let mut keys = BTreeSet::new();
        for s in &self.base {
            ensure!(
                !s.key.is_empty() && keys.insert(&s.key) && s.amount > 0 && !s.unit.is_empty(),
                "原方药位重复或缺量，{}",
                s.key
            );
        }
        let mut names = BTreeSet::new();
        for b in &self.branches {
            ensure!(
                !b.name.is_empty() && names.insert(&b.name) && !b.edits.is_empty(),
                "空支或重名，{}",
                b.name
            );
            ensure!(!b.when.contains_key(""), "观察名为空");
            for e in &b.edits {
                ensure!(!e.key().is_empty(), "药位名为空");
                if let Edit::Add { amount, unit, .. } | Edit::Set(Slot { amount, unit, .. }) = e {
                    ensure!(
                        *amount > 0 && !unit.is_empty(),
                        "用量须有正整数刻度与单位，{}",
                        e.key()
                    );
                }
            }
        }
        let mut given = BTreeMap::new();
        for (items, value) in [(&self.yes, true), (&self.no, false)] {
            for key in items {
                ensure!(
                    !key.is_empty() && *given.entry(key.as_str()).or_insert(value) == value,
                    "同次相反记录，{key}"
                );
            }
        }
        Ok(given)
    }

    // 每增加一个读数，剔除与之相反的分支。其余分支相同的部分赋值拥有同样的续答。
    fn solve(&self) -> Result<Value> {
        let given = self.observations()?;
        let fields: BTreeSet<_> = self.branches.iter().flat_map(|b| b.when.keys()).collect();
        let mut states =
            BTreeMap::from([((0..self.branches.len()).collect::<Vec<_>>(), given.clone())]);
        for field in fields {
            let mut next = BTreeMap::new();
            for (active, x) in states {
                for value in [false, true] {
                    if given.get(field.as_str()).is_some_and(|v| *v != value) {
                        continue;
                    }
                    let kept: Vec<_> = active
                        .iter()
                        .copied()
                        .filter(|&i| self.branches[i].when.get(field).is_none_or(|v| *v == value))
                        .collect();
                    next.entry(kept).or_insert_with(|| {
                        let mut y = x.clone();
                        y.insert(field.as_str(), value);
                        y
                    });
                }
            }
            states = next;
        }
        let mut rows = vec![];
        for (keys, x) in states {
            let actual = self.branches.iter().enumerate().filter_map(|(i, b)| {
                b.when
                    .iter()
                    .all(|(k, v)| x.get(k.as_str()) == Some(v))
                    .then_some(i)
            });
            ensure!(actual.eq(keys.iter().copied()), "分支触发条件回代不合");
            let active: Vec<_> = keys.iter().map(|&i| &self.branches[i]).collect();
            let alternatives = if self.mode == Mode::Split && !active.is_empty() {
                active.iter().map(std::slice::from_ref).collect::<Vec<_>>()
            } else {
                vec![active.as_slice()]
            };
            let cases = alternatives
                .into_iter()
                .map(|bs| self.execute(bs))
                .collect::<Result<Vec<_>>>()?;
            rows.push(json!({"见证":x,"触发":active.iter().map(|b| &b.name).collect::<Vec<_>>(),"分支":cases}));
        }
        Ok(json!({"原方":self.base,"读法":self.mode,"补全":rows}))
    }

    fn execute(&self, branches: &[&Branch]) -> Result<Value> {
        let strict = self.mode == Mode::Strict;
        let steps: Vec<_> = branches
            .iter()
            .flat_map(|b| b.edits.iter().map(move |e| (&b.name, e)))
            .collect();
        let mut slots = self.base.clone();
        let mut trace = vec![];
        let mut errors = vec![];
        for (i, (name, edit)) in steps.iter().enumerate() {
            for (j, (_, prior)) in steps[..i].iter().enumerate() {
                if !edit.compatible(prior, strict) {
                    errors.push(json!({"步骤":[j+1,i+1],"药位":edit.key()}));
                }
            }
            match edit.apply(&mut slots, strict) {
                Ok(()) => trace.push(json!({"支":name,"药位":edit.key(),"执行后":slots})),
                Err(e) => {
                    errors.push(json!({"步骤":[i+1],"药位":edit.key(),"原因":e.to_string()}));
                    break;
                }
            }
        }
        let out = if errors.is_empty() {
            // 独立按药位累加各增量，重新检查未涉及的制法、用量及位置。
            let mut expected = self.base.clone();
            let mut adds = BTreeMap::new();
            for (_, e) in steps {
                match e {
                    Edit::Remove { key } => expected.retain(|s| s.key != *key),
                    Edit::Set(s) => {
                        if let Some(i) = expected.iter().position(|v| v.key == s.key) {
                            expected[i] = s.clone();
                        } else {
                            expected.push(s.clone());
                        }
                    }
                    Edit::Add { key, amount, unit } => {
                        if !expected.iter().any(|s| s.key == *key) {
                            expected.push(Slot {
                                key: key.clone(),
                                amount: 0,
                                unit: unit.clone(),
                                prep: String::new(),
                            });
                        }
                        *adds.entry(key).or_insert(0_u128) += *amount as u128;
                    }
                }
            }
            for slot in &mut expected {
                slot.amount = (slot.amount as u128
                    + adds.get(&slot.key).copied().unwrap_or_default())
                .try_into()?;
            }
            ensure!(slots == expected, "全方回代不合");
            Some(slots)
        } else {
            None
        };
        Ok(json!({"执行":trace,"冲突":errors,"共同终方":out}))
    }
}

/// 缺省为数据表所列制本。给出 base 和 branches 时求解明确指定的药位表。
pub fn query(request: &Value) -> Result<Value> {
    ensure!(request.is_object(), "查询须为对象");
    if request.get("base").is_some() || request.get("branches").is_some() {
        return serde_json::from_value::<Program>(request.clone())?.solve();
    }
    if request.get("check") == Some(&Value::Bool(true)) {
        ensure!(
            request.as_object().is_some_and(|m| m.len() == 1),
            "全表复算不接受个案条件"
        );
        return checks::audit();
    }
    rules::solve(request)
}

/// 核对答案范围、见证及药位。另用直接展开的原句条件核验全部服前读数。
pub fn verify(request: &Value, result: &Value) -> Result<()> {
    let expected = query(request)?;
    ensure!(expected == *result, "加减证书与给定条件不合");
    // JSON 对象相等不保证药列次序相同。此处只核药位，其他字段无需固定键序。
    if let Some(plans) = expected["至少一解可取"].as_object() {
        for (label, slots) in plans {
            let source = slots.as_object().context("原药列缺失")?;
            let supplied = result["至少一解可取"][label]
                .as_object()
                .context("药列缺失")?;
            ensure!(source.keys().eq(supplied.keys()), "药位次序不合，{label}");
        }
    }
    if request.get("base").is_none() && request.get("check") != Some(&Value::Bool(true)) {
        checks::replay(request, result)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn checked(req: Value) -> Result<Value> {
        let result = query(&req)?;
        verify(&req, &result)?;
        Ok(result)
    }

    #[test]
    fn original_scope_and_times() -> Result<()> {
        let mut req = json!({"yes":["中风","往来寒热","胸胁苦满","默默不欲饮食","有柴胡证","胸中烦","不呕","渴"],"no":["咳","腹痛","胁下痞硬","心下悸"]});
        let stack = checked(req.clone())?;
        ensure!(stack["服前"][0]["未通过"] == json!([["AB", "人参"]]));
        req["mode"] = json!("split");
        let split = checked(req.clone())?;
        ensure!(split["各解共有"] == json!(["A", "B"]));
        ensure!(split["至少一解可取"]["A"].get("人参").is_none());
        ensure!(split["至少一解可取"]["B"]["人参"] == "四两半");
        req["yes"]
            .as_array_mut()
            .unwrap()
            .extend([json!("服柴胡汤已"), json!("服后渴")]);
        let mut post = checked(req.clone())?;
        ensure!(post["服前"] == split["服前"] && post["后诊明给触发"][0] == true);
        post["至少一解可取"]["B"]["人参"] = json!("七两半");
        ensure!(verify(&req, &post).is_err());
        let mut changed = query(&req)?;
        let slots = changed["至少一解可取"]["A"].as_object_mut().unwrap();
        let first = slots.shift_remove("柴胡").unwrap();
        slots.insert("柴胡".into(), first);
        ensure!(verify(&req, &changed).is_err());
        req["scope"] = json!("exclusive");
        ensure!(checked(req)?["至少一解可取"] == json!({}));
        ensure!(query(&json!({"yes":["不渴","渴"]})).is_err());
        ensure!(
            checked(json!({"yes":["身微热"],"no":["外微热"],"same_fever":true}))?
                .get("无解")
                .is_some()
        );
        Ok(())
    }

    #[test]
    fn complete_range() -> Result<()> {
        let check = query(&json!({"check":true}))?;
        ensure!(
            check["方后条件组"] == 96
                && check["全次序"] == 3588
                && check["终值相容"] == 72
                && check["去药须在位"] == 27
        );
        let mut result = checked(json!({}))?;
        ensure!(result["至少一解可取"].as_object().unwrap().len() == 72);
        result["服前"].as_array_mut().unwrap().remove(0);
        ensure!(checks::replay(&json!({}), &result).is_err());
        Ok(())
    }

    #[test]
    fn ordered_edits_and_missing_conditions() -> Result<()> {
        let mut req = json!({"base":[{"key":"甲","unit":"格","amount":3,"prep":"洗"},{"key":"乙","unit":"枚","amount":2}],
            "branches":[{"name":"加量","when":{"渴":true},"edits":[{"op":"add","key":"甲","unit":"格","amount":2}]},
                        {"name":"去乙","when":{"咳":true},"edits":[{"op":"remove","key":"乙"},{"op":"set","key":"丙","amount":1,"unit":"枚"}]}]});
        ensure!(checked(req.clone())?["补全"].as_array().unwrap().len() == 4);
        req["yes"] = json!(["渴", "咳"]);
        let out = checked(req.clone())?;
        let before = &out["补全"][0]["分支"][0];
        ensure!(
            before["共同终方"]
                == json!([{"key":"甲","unit":"格","amount":5,"prep":"洗"},{"key":"丙","unit":"枚","amount":1}])
        );
        req["branches"][1]["edits"][1]["key"] = json!("甲");
        ensure!(checked(req.clone())?["补全"][0]["分支"][0]["共同终方"].is_null());
        req["mode"] = json!("split");
        ensure!(
            checked(req.clone())?["补全"][0]["分支"]
                .as_array()
                .unwrap()
                .len()
                == 2
        );
        req["branches"][0]["edits"][0]["unit"] = json!("枚");
        ensure!(
            !checked(req.clone())?["补全"][0]["分支"][0]["冲突"]
                .as_array()
                .unwrap()
                .is_empty()
        );
        req["branches"][0]["edits"][0]["amount"] = json!(0);
        ensure!(query(&req).is_err());
        Ok(())
    }
}
