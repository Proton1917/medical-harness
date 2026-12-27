//! 一格为一组状态后继的上下界。复察动作属于另一个值域。
use crate::{config, value::*};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::collections::BTreeMap;

fn complete(values: &Set) -> bool {
    !values.iter().any(|v| {
        v.is_empty()
            || atom(v).is_empty()
            || atom(v).starts_with('!')
            || values.contains(&opposite(v))
    })
}
fn collision(groups: &Value, x: &Set) -> Result<bool> {
    for group in array(groups)? {
        if strings(group)?.is_subset(x) {
            return Ok(true);
        }
    }
    Ok(false)
}

fn matches_rule(rule: &Value, facts: &Set, before: &Set) -> Result<bool> {
    Ok(strings(&rule["needs"])?.is_subset(facts) && optional(rule, "before")?.is_subset(before))
}

fn triggered(spec: &Value, facts: &Set, before: &Set) -> Result<Set> {
    let mut actions = Set::new();
    for r in array(&spec["rules"])? {
        if matches_rule(r, facts, before)? {
            actions.extend(strings(&r["gives"])?);
        }
    }
    Ok(actions)
}

fn valid_review(spec: &Value, facts: &Set) -> Result<bool> {
    Ok(complete(facts)
        && strings(&spec["doses"])?.intersection(facts).count() <= 1
        && !collision(&spec["exclusive"], facts)?)
}

fn review(spec: &Value, req: &Value) -> Result<Value> {
    let facts = strings(&req["facts"])?;
    let previous = optional(req, "previous")?;
    let ordered = flag(req, "ordered")?;
    let before = if ordered {
        previous.clone()
    } else {
        Set::new()
    };
    if !valid_review(spec, &facts)? || !valid_review(spec, &previous)? {
        return Ok(
            json!({"status":"相抵","supported":[],"possible":[],"robust":[],"witnesses":[]}),
        );
    }
    let open = strings(&spec["observations"])?;
    let mut rules = vec![];
    let mut missing = Set::new();
    for rule in array(&spec["rules"])? {
        let need = strings(&rule["needs"])?;
        let prior = optional(rule, "before")?;
        let gaps: Set = need
            .iter()
            .filter(|s| !facts.contains(*s) && !facts.contains(&opposite(s)))
            .cloned()
            .collect();
        let opposed: Set = need
            .iter()
            .filter(|s| facts.contains(&opposite(s)))
            .cloned()
            .collect();
        if prior.is_subset(&before)
            && opposed.is_empty()
            && gaps.iter().all(|s| open.contains(atom(s)))
        {
            missing.extend(gaps.iter().map(|s| atom(s).to_owned()));
        }
        rules.push(json!({"rule":rule,"missing":gaps,"opposed":opposed,
            "before_missing":prior.difference(&before).collect::<Vec<_>>(),
            "triggered":matches_rule(rule,&facts,&before)?}));
    }
    // 未录实服、服次或既往观察不由本次反应补出。仅补与本次有关的反应。
    ensure!(missing.len() < usize::BITS as usize, "本次复察补值数量超界");
    let mut possible = Set::new();
    let mut robust: Option<Set> = None;
    let mut witnesses = vec![];
    for mask in 0..(1usize << missing.len()) {
        let extra: Set = missing
            .iter()
            .enumerate()
            .map(|(i, s)| {
                if mask & (1 << i) == 0 {
                    opposite(s)
                } else {
                    s.clone()
                }
            })
            .collect();
        let full: Set = facts.union(&extra).cloned().collect();
        if !valid_review(spec, &full)? {
            continue;
        }
        let actions = triggered(spec, &full, &before)?;
        let conflict = collision(&spec["conflicts"], &full)?;
        let accepted = if conflict {
            Set::new()
        } else {
            actions.clone()
        };
        possible.extend(accepted.clone());
        robust = Some(match robust {
            Some(old) => old.intersection(&accepted).cloned().collect(),
            None => accepted.clone(),
        });
        witnesses
            .push(json!({"extra":extra,"actions":actions,"conflict":conflict,"accepted":accepted}));
    }
    let conflict = collision(&spec["conflicts"], &facts)?;
    let direct = triggered(spec, &facts, &Set::new())?;
    let supported = triggered(spec, &facts, &before)?;
    let added: Vec<_> = supported.difference(&direct).collect();
    Ok(
        json!({"status":if conflict {"复察相抵"} else {"已核"},"facts":facts,
        "previous":previous,"ordered":ordered,"supported":supported,"possible":possible,
        "robust":robust.context("无满足约束的补值")?,"without_order":direct,"order_dependent":added,
        "witnesses":witnesses,"rules":rules,"sources":spec["sources"],"note":spec["note"]}),
    )
}

fn protocol(spec: &Value) -> Result<Value> {
    let p = &spec["protocol"];
    let mut rows = json!({});
    let mut outcomes = Set::new();
    for rule in array(&spec["rules"])? {
        outcomes.extend(strings(&rule["gives"])?);
    }
    for (name, doses) in obj(&p["forms"])? {
        for (state, facts) in obj(&p["states"])? {
            let mut x = strings(facts)?;
            x.extend(strings(doses)?);
            ensure!(
                valid_review(spec, &x)? && !collision(&spec["conflicts"], &x)?,
                "复察表相抵"
            );
            let h = triggered(spec, &x, &Set::new())?;
            rows[name][state] = json!({"mandatory":h,"allowed":h});
        }
    }
    Ok(
        json!({"kind":p["kind"],"note":p["note"],"nonempty":false,"rows":rows,
        "states":obj(&p["states"])?.keys().collect::<Vec<_>>(),
        "forms":obj(&p["forms"])?.keys().collect::<Vec<_>>(),"outcomes":outcomes,
        "views":spec["views"],"protocol":p,"rules":spec["rules"],"sources":spec["sources"]}),
    )
}

#[derive(Clone)]
struct Cell {
    lower: Set,
    upper: Set,
    nonempty: bool,
}

impl Cell {
    fn from(model: &Value, form: &str, state: &str, outcomes: &Set) -> Result<Self> {
        let r = &model["rows"][form][state];
        let lower = optional(r, "mandatory")?;
        let upper = if let Some(v) = r.get("allowed") {
            strings(v)?
        } else {
            outcomes.clone()
        };
        let nonempty = if r.get("nonempty").is_some() {
            flag(r, "nonempty")?
        } else {
            flag(model, "nonempty")?
        };
        ensure!(
            lower.is_subset(&upper) && upper.is_subset(outcomes) && !(nonempty && upper.is_empty()),
            "后继上下界或非空要求不相容 {form}/{state}"
        );
        Ok(Self {
            lower,
            upper,
            nonempty,
        })
    }
    fn accepts(&self, r: &Set) -> bool {
        self.lower.is_subset(r) && r.is_subset(&self.upper) && (!self.nonempty || !r.is_empty())
    }
    fn summary(&self, view: &BTreeMap<String, String>) -> Value {
        let image = |s: &Set| s.iter().map(|x| view[x].clone()).collect::<Set>();
        let mut lower = image(&self.lower);
        let upper = image(&self.upper);
        let empty = lower.is_empty() && !self.nonempty;
        if !empty && upper.len() == 1 {
            lower = upper.clone();
        }
        json!({"mandatory":lower,"allowed":upper,"can_be_empty":empty})
    }
    // 满足目标给出构造，稳健失败给出同一格的反例。两者均在未投影的结果集上。
    fn target(&self, g: &Set, all: bool) -> Result<Value> {
        let l = &self.lower;
        let u = &self.upper;
        let desired = u.intersection(g).next();
        let hit = desired.is_some();
        let possible = hit && (!all || l.is_subset(g));
        let robust = if all {
            u.is_subset(g) && (self.nonempty || !l.is_empty())
        } else {
            !l.is_disjoint(g) || (self.nonempty && u.is_subset(g))
        };
        let mut yes = l.clone();
        if let Some(v) = desired {
            yes.insert(v.clone());
        }
        let mut no = l.clone();
        let bad = u.difference(g).next();
        if let Some(v) = bad {
            no.insert(v.clone());
        }
        let holds = |r: &Set| {
            if all {
                !r.is_empty() && r.is_subset(g)
            } else {
                !r.is_disjoint(g)
            }
        };
        ensure!(
            !possible || (self.accepts(&yes) && holds(&yes)),
            "目标构造不符"
        );
        ensure!(robust || (self.accepts(&no) && !holds(&no)), "反例不符");
        Ok(
            json!({"possible":possible,"robust":robust,"witness":possible.then_some(yes),
                  "counterexample":(!robust).then_some(no)}),
        )
    }
}

fn classes(forms: &Set, table: &Value, field: &str) -> Vec<Set> {
    let mut groups: Vec<Set> = vec![];
    for f in forms {
        if let Some(g) = groups
            .iter_mut()
            .find(|g| table[g.first().unwrap()][field] == table[f][field])
        {
            g.insert(f.clone());
        } else {
            groups.push(Set::from([f.clone()]));
        }
    }
    groups
}

fn solve(model: &Value, req: &Value) -> Result<Value> {
    let states = strings(&model["states"])?;
    let outcomes = strings(&model["outcomes"])?;
    let names = strings(&model["forms"])?;
    ensure!(!outcomes.is_empty(), "后继全集为空");
    let domain = req
        .get("domain")
        .map(strings)
        .transpose()?
        .unwrap_or_else(|| states.clone());
    let forms = req
        .get("forms")
        .map(strings)
        .transpose()?
        .unwrap_or_else(|| names.clone());
    ensure!(
        !domain.is_empty()
            && domain.is_subset(&states)
            && !forms.is_empty()
            && forms.is_subset(&names),
        "病机域或方集为空或超出表"
    );
    if let Some(rows) = model.get("rows") {
        for (f, by_state) in obj(rows)? {
            ensure!(names.contains(f), "方不在方集 {f}");
            for (x, cell) in obj(by_state)? {
                ensure!(states.contains(x), "状态不在表 {x}");
                ensure!(
                    obj(cell)?.keys().all(|k| matches!(
                        k.as_str(),
                        "mandatory" | "allowed" | "nonempty" | "sources" | "note"
                    )),
                    "后继格字段错误"
                );
                Cell::from(model, f, x, &outcomes)?;
            }
        }
    }
    let identity: BTreeMap<_, _> = outcomes.iter().map(|x| (x.clone(), x.clone())).collect();
    let view = if let Some(v) = req.get("precision") {
        let m = if v.is_string() {
            &model["views"][string(v)?]
        } else {
            v
        };
        let map: BTreeMap<String, String> =
            serde_json::from_value(m.clone()).context("观察映射须逐项给出")?;
        ensure!(
            map.keys().eq(outcomes.iter()) && map.values().all(|s| !s.is_empty()),
            "观察映射不完整"
        );
        map
    } else {
        identity.clone()
    };
    let visible: Set = view.values().cloned().collect();
    let mut target = BTreeMap::new();
    let mut goal = BTreeMap::new();
    if req["target"].is_object() {
        ensure!(
            obj(&req["target"])?.keys().cloned().collect::<Set>() == domain,
            "逐状态目标须与所问域一致"
        );
    }
    for x in &domain {
        let selected = match req.get("target") {
            None => visible.clone(),
            Some(t) if t.is_object() => strings(&t[x])?,
            Some(t) => strings(t)?,
        };
        ensure!(selected.is_subset(&visible), "目标不在所给精度的观察值域");
        goal.insert(
            x,
            outcomes
                .iter()
                .filter(|s| selected.contains(&view[*s]))
                .cloned()
                .collect::<Set>(),
        );
        target.insert(x, selected);
    }
    let mut table = json!({});
    let mut sets = json!({});
    for f in &forms {
        for x in &domain {
            let cell = Cell::from(model, f, x, &outcomes)?;
            table[f]["full"][x] = cell.summary(&identity);
            table[f]["observed"][x] = cell.summary(&view);
            table[f]["reach"][x] = cell.target(&goal[x], false)?;
            table[f]["ensure"][x] = cell.target(&goal[x], true)?;
        }
    }
    for mode in ["reach", "ensure"] {
        for test in ["possible", "robust"] {
            let candidates: Vec<_> = forms
                .iter()
                .filter(|f| domain.iter().all(|x| table[*f][mode][x][test] == true))
                .collect();
            sets[mode][test] = json!(candidates);
        }
    }
    Ok(
        json!({"model":model,"domain":domain,"forms":forms,"view":view,"target":target,"preimage":goal,
        "cells":table,"inverse":sets,"classes":{"full":classes(&forms,&table,"full"),
             "observed":classes(&forms,&table,"observed")}}),
    )
}

// 复合必须能把中间状态原样送到下一步。对未定的关系只比较同一份合法补值。
fn compose(model: &Value, solved: &Value, spec: &Value) -> Result<Value> {
    let forms = strings(&model["forms"])?;
    let states = strings(&model["states"])?;
    let outcomes = strings(&model["outcomes"])?;
    ensure!(states == outcomes, "复合要求同一状态空间");
    let first = string(&spec["first"])?;
    let next = string(&spec["next"])?;
    let direct = string(&spec["direct"])?;
    let used = Set::from([first.to_owned(), next.to_owned(), direct.to_owned()]);
    ensure!(used.is_subset(&forms), "复合中有未知方");
    if let Some(c) = spec.get("selection") {
        for (f, rows) in obj(c)? {
            ensure!(
                used.contains(f) && obj(rows)?.keys().all(|k| states.contains(k)),
                "指定补值不在复合表"
            );
        }
    }
    let mut exact = true;
    let mut selected = BTreeMap::new();
    for f in &used {
        let mut rows = BTreeMap::new();
        for x in &states {
            let c = Cell::from(model, f, x, &outcomes)?;
            let r = spec["selection"][f]
                .get(x)
                .map(strings)
                .transpose()?
                .unwrap_or_else(|| c.upper.clone());
            ensure!(c.accepts(&r), "指定补值不在允许范围 {f}/{x}");
            exact &= c.lower == c.upper || c.nonempty && c.upper.len() == 1;
            rows.insert(x.clone(), r);
        }
        selected.insert(f.clone(), rows);
    }
    let mut differences = vec![];
    let mut paths = json!({});
    let view = &solved["view"];
    for x in strings(&solved["domain"])? {
        let mut path = Set::new();
        let mut traces = json!({});
        for y in &selected[first][&x] {
            traces[y] = json!(selected[next][y]);
            path.extend(selected[next][y].clone());
        }
        let visible = |s: &Set| {
            s.iter()
                .map(|z| view[z].as_str().unwrap().to_owned())
                .collect::<Set>()
        };
        let a = visible(&path);
        let b = visible(&selected[direct][&x]);
        if a != b {
            differences.push(x.clone());
        }
        paths[&x] = json!({"through":traces,"sequential":a,"direct":b});
    }
    Ok(json!({"exact":exact,"selected":selected,"paths":paths,"differ":differences}))
}

pub fn query(req: &Value) -> Result<Value> {
    let cfg = config::json("transitions.json")?;
    let op = req.get("op").map(string).transpose()?.unwrap_or("operator");
    if op == "review" {
        ensure!(
            obj(req)?
                .keys()
                .all(|k| matches!(k.as_str(), "op" | "facts" | "ordered" | "previous")),
            "复察请求含未知字段"
        );
        return review(&cfg["review"], req);
    }
    ensure!(
        obj(req)?.keys().all(|k| matches!(
            k.as_str(),
            "op" | "domain" | "forms" | "target" | "precision" | "model" | "compose"
        )),
        "关系请求含未知字段"
    );
    let model = match op {
        "protocol" => {
            ensure!(req.get("model").is_none(), "复察判据由方后表提供");
            protocol(&cfg["review"])?
        }
        "operator" => {
            let value = req.get("model").unwrap_or(&cfg["default"]);
            if value.is_string() {
                cfg["models"]
                    .get(string(value)?)
                    .context("未知模型")?
                    .clone()
            } else {
                value.clone()
            }
        }
        _ => bail!("未知关系查询"),
    };
    let mut result = solve(&model, req)?;
    if let Some(spec) = req.get("compose") {
        result["composition"] = compose(&model, &result, spec)?;
    }
    Ok(result)
}

pub fn verify(req: &Value, answer: &Value) -> Result<()> {
    ensure!(query(req)? == *answer, "原题重建的候选、投影或证书不一致");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn all_bounds() {
        let names = ["甲", "乙", "丙"];
        let set = |n: usize| {
            names
                .iter()
                .enumerate()
                .filter(|(i, _)| n & (1 << i) != 0)
                .map(|(_, s)| s.to_string())
                .collect::<Set>()
        };
        for l in 0..8 {
            for u in 0..8 {
                for n in [true, false] {
                    if l & !u != 0 || n && u == 0 {
                        continue;
                    }
                    let row = Cell {
                        lower: set(l),
                        upper: set(u),
                        nonempty: n,
                    };
                    let values: Vec<_> = (0..8).map(set).filter(|v| row.accepts(v)).collect();
                    for mask in 0..8 {
                        let goal = set(mask);
                        for all in [false, true] {
                            let a = row.target(&goal, all).unwrap();
                            let good = values
                                .iter()
                                .filter(|v| {
                                    if all {
                                        !v.is_empty() && v.is_subset(&goal)
                                    } else {
                                        !v.is_disjoint(&goal)
                                    }
                                })
                                .count();
                            assert_eq!(a["robust"], good == values.len());
                            assert_eq!(a["possible"], good > 0);
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn observation_changes_partition() {
        let request = json!({"op":"protocol","domain":["未见效且未汗"],"precision":"处置方向","target":["续"]});
        let mut a = query(&request).unwrap();
        verify(&request, &a).unwrap();
        assert_eq!(a["classes"]["full"].as_array().unwrap().len(), 2);
        assert_eq!(a["classes"]["observed"].as_array().unwrap().len(), 1);
        a["inverse"]["ensure"]["robust"] = json!([]);
        assert!(verify(&request, &a).is_err());
        assert_eq!(
            query(&json!({"op":"protocol","precision":"处置方向"})).unwrap()["classes"]["observed"]
                .as_array()
                .unwrap()
                .len(),
            2
        );
    }

    #[test]
    fn dose_history() {
        let mut r = json!({"op":"review","facts":["已服仲景桂枝汤","再服","!服后汗出"],
            "previous":["已服仲景桂枝汤","初服","!服后汗出"]});
        assert_eq!(query(&r).unwrap()["supported"], json!([]));
        r["ordered"] = json!(true);
        assert_eq!(
            query(&r).unwrap()["order_dependent"]
                .as_array()
                .unwrap()
                .len(),
            2
        );
        let w = query(&json!({"op":"review","facts":["已服吴氏白虎汤","病退","不知"]})).unwrap();
        assert_eq!(w["possible"], json!([]));
        assert_eq!(w["supported"].as_array().unwrap().len(), 2);
    }

    #[test]
    fn same_model_for_composition() {
        let mut r = json!({"domain":["甲"],"model":{"states":["甲","乙"],"outcomes":["甲","乙"],
            "forms":["F","G","J"],"nonempty":true},
            "compose":{"first":"F","next":"G","direct":"J","selection":{"F":{"甲":["乙"]},"G":{"乙":["甲"]},"J":{"甲":["乙"]}}}});
        let ans = query(&r).unwrap();
        assert_eq!(ans["composition"]["differ"], json!(["甲"]));
        r["compose"]["selection"]["F"]["甲"] = json!([]);
        assert!(query(&r).is_err());
    }
}
