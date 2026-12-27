//! 按证书次序重放推导，复查结果闭合、阻断和模型。不使用求解时的待推队列。
use super::*;

#[derive(Deserialize)]
struct Check {
    input: Ids,
    omit: Ids,
    trace: Vec<usize>,
    fired: Rules,
    available: Map<usize, Vec<i64>>,
    status: String,
    model: Option<Vec<i64>>,
    chosen: Option<Map<usize, i64>>,
}

impl Library {
    pub fn verify_row(&self, facts: &Ids, row: &Value) -> Result<()> {
        let check = Check::deserialize(row)?;
        ensure!(
            check.input == *facts && check.omit.is_empty(),
            "试验输入不合"
        );
        self.verify_scope(row, None)
    }

    fn verify_scope(&self, row: &Value, scope: Option<&Rules>) -> Result<()> {
        let x = Check::deserialize(row)?;
        let enabled = |j: &usize| self.active.contains(j) && scope.is_none_or(|s| s.contains(j));
        ensure!(
            row["input"] == json!(x.input)
                && row["omit"] == json!(x.omit)
                && row["fired"] == json!(x.fired),
            "重复或乱序编号"
        );
        for &i in x.input.iter().chain(&x.omit) {
            self.atom(i)?;
        }
        let mut known = &self.background | &x.input;
        for j in x.trace {
            ensure!(enabled(&j), "未启用的推导 {j}");
            let Law(xs, head, _, _) = &self.laws[j];
            ensure!(
                *head != 0 && xs.iter().all(|a| known.contains(a)) && known.insert(*head),
                "推导前件未齐或后件重复 {j}"
            );
        }
        let fired = known
            .iter()
            .flat_map(|a| self.fan.get(a).into_iter().flatten().copied())
            .filter(|j| enabled(j) && self.laws[*j].0.iter().all(|a| known.contains(a)))
            .collect::<Rules>();
        ensure!(x.fired == fired, "触发分支不全");
        let mut reasons = vec![];
        for &j in &fired {
            let head = self.laws[j].1;
            if head == 0 {
                reasons.push(json!({"kind":"denial","law":j}));
            } else {
                ensure!(known.contains(&head), "缺强制后件 {j}");
            }
        }
        for &a in known.range(1..) {
            if known.contains(&-a) {
                reasons.push(json!({"kind":"opposite","atom":a}));
            }
        }
        for &a in x.omit.intersection(&known) {
            reasons.push(json!({"kind":"absent","literal":a}));
        }
        for &a in &known {
            if self.shared.contains(&a.abs()) && !self.fixed.contains(&a) {
                reasons.push(json!({"kind":"fixed","literal":a}));
            }
        }
        if reasons.is_empty() && !self.legal(&known) {
            reasons.push(json!({"kind":"binding"}));
        }
        let mut choices = Map::new();
        for (&i, o) in &self.options {
            if !enabled(&o.denial) || !known.contains(&o.trigger) {
                continue;
            }
            let mut allowed = vec![];
            for &(a, block) in &o.members {
                if known.contains(&block) || known.contains(&-a) || x.omit.contains(&a) {
                    continue;
                }
                allowed.push(a);
            }
            if allowed.is_empty() {
                reasons.push(json!({"kind":"no_member","option":i}));
            }
            choices.insert(i, allowed);
        }
        ensure!(choices == x.available, "可取分支不合");
        if reasons.is_empty() {
            ensure!(
                x.status == "model" && row.get("reasons").is_none(),
                "相容状态不合"
            );
            let chosen = x.chosen.context("缺析取选择")?;
            ensure!(chosen.len() == choices.len(), "析取选择数");
            let mut model = known;
            for (&i, xs) in &choices {
                let a = chosen.get(&i).context("未作选择")?;
                ensure!(xs.contains(a), "选择了受阻成员");
                model.insert(*a);
            }
            ensure!(
                x.model.context("缺模型")?.iter().eq(model.iter())
                    && self.legal(&model)
                    && model.is_disjoint(&x.omit),
                "见证回代失败"
            );
            for &a in &model {
                for &j in self.fan.get(&a).into_iter().flatten() {
                    let Law(xs, head, _, _) = &self.laws[j];
                    ensure!(
                        !enabled(&j)
                            || model.contains(head)
                            || xs.iter().any(|z| !model.contains(z)),
                        "见证违反律 {j}"
                    );
                }
            }
            for o in self.options.values() {
                ensure!(
                    !enabled(&o.denial)
                        || !model.contains(&o.trigger)
                        || o.members
                            .iter()
                            .any(|(a, b)| model.contains(a) && !model.contains(b)),
                    "见证未满足析取"
                );
            }
        } else {
            ensure!(
                x.status == "incompatible"
                    && x.model.is_none()
                    && x.chosen.is_none()
                    && row["reasons"] == Value::Array(reasons),
                "反证未成立"
            );
        }
        Ok(())
    }

    fn verify_trial(&self, row: &Value) -> Result<()> {
        self.verify_scope(row, None)?;
        let Some(core) = row.get("core") else {
            return Ok(());
        };
        let full = &core["full"];
        let grouped = &core["grouped"];
        self.verify_scope(&full["proof"], None)?;
        for drop in full["drop_input"].as_object().context("缺逐撤")?.values() {
            self.verify_scope(drop, None)?;
        }
        let members = Map::<usize, Rules>::deserialize(&grouped["groups"])?;
        let ids = members.values().flatten().copied().collect();
        self.verify_scope(&grouped["proof"], Some(&ids))?;
        for drop in grouped["drop_input"]
            .as_object()
            .context("缺组内逐撤")?
            .values()
        {
            self.verify_scope(drop, Some(&ids))?;
        }
        for (key, drop) in grouped["drop_group"].as_object().context("缺组撤项")? {
            let k = key.parse::<usize>()?;
            let retained = members
                .iter()
                .filter(|(j, _)| **j != k)
                .flat_map(|(_, xs)| xs.iter().copied())
                .collect();
            self.verify_scope(drop, Some(&retained))?;
        }
        Ok(())
    }

    pub fn verify(&self, case: &Value, formula: Option<&str>, answer: &Value) -> Result<()> {
        ensure!(
            self.query(case, formula)? == *answer,
            "原题重建的证据或答案不一致"
        );
        let r = &answer["result"];
        ensure!(r["status"] != "invalid_input", "输入不属于单诊域");
        self.verify_trial(&r["base"])?;
        for (book, (_, ids)) in &self.books {
            self.verify_scope(&r["books"][book]["own"], Some(ids))?;
        }
        for q in r["answers"].as_array().into_iter().flatten() {
            for t in q["tests"].as_object().context("缺肯否试验")?.values() {
                self.verify_trial(t)?;
            }
        }
        for t in r["together"].as_array().into_iter().flatten() {
            self.verify_trial(&t["result"])?;
        }
        for t in r["trials"].as_array().into_iter().flatten() {
            self.verify_trial(t)?;
        }
        Ok(())
    }
}
