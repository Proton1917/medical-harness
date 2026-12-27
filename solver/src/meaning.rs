//! 同一状态上的整组作用与后继读数必须出自同一实现。
//! 逐个检验能否以一份实现同时承接原作用和原后续，再按双向可替代性分组。
use crate::{diagram::cover::Problem, value::*};
use anyhow::{Result, ensure};
use serde::Deserialize;
use serde_json::{Value, json};
use std::collections::BTreeMap;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Implementation {
    items: Set,
    states: Option<Set>,
    #[serde(default)]
    post: BTreeMap<String, Set>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Task {
    problem: Problem,
    forms: BTreeMap<String, Vec<Implementation>>,
    #[serde(default)]
    labels: BTreeMap<String, String>,
}

#[derive(serde::Serialize)]
struct Joint {
    index: usize,
    items: Set,
    goals: Set,
    post: Set,
}
type Panel = BTreeMap<String, Vec<Joint>>;

fn classify(task: &Task) -> Result<BTreeMap<String, Panel>> {
    let scope: Set = task.problem.worlds.iter().map(|w| w.id.clone()).collect();
    ensure!(
        !scope.is_empty() && scope.len() == task.problem.worlds.len(),
        "解释域为空或重名"
    );
    let mut table = BTreeMap::new();
    let mut reads: Option<bool> = None;
    for (name, variants) in &task.forms {
        ensure!(!variants.is_empty() && !name.is_empty(), "缺候选实现或名称");
        let mut states: Panel = scope.iter().map(|x| (x.clone(), vec![])).collect();
        for (index, a) in variants.iter().enumerate() {
            let active = a.states.as_ref().unwrap_or(&scope);
            ensure!(!active.is_empty() && active.is_subset(&scope), "条件范围外");
            ensure!(
                a.items
                    .iter()
                    .all(|k| !k.is_empty() && !k.starts_with(['!', '@'])),
                "药位名称错误"
            );
            let has = !a.post.is_empty();
            ensure!(
                reads.is_none_or(|h| h == has),
                "不能把后继未给和明确给空当成相等"
            );
            if has {
                ensure!(
                    &a.post.keys().cloned().collect::<Set>() == active,
                    "每个可用状态须给同一精度的后继读数"
                );
            }
            reads = Some(has);
            let effects = task.problem.explain(&a.items);
            for state in active {
                let row = &effects[state];
                if array(&row["blocked"])?.is_empty() {
                    let goals = obj(&row["uses"])?
                        .iter()
                        .filter(|(_, v)| v.as_array().is_some_and(|xs| !xs.is_empty()))
                        .map(|(k, _)| k.clone())
                        .collect();
                    states.get_mut(state).unwrap().push(Joint {
                        index,
                        items: a.items.clone(),
                        goals,
                        post: a.post.get(state).cloned().unwrap_or_default(),
                    });
                }
            }
        }
        table.insert(name.clone(), states);
    }
    Ok(table)
}

fn replaces(a: &Panel, b: &Panel) -> Value {
    let mut links = vec![];
    for (state, rows) in a {
        for u in rows {
            let Some(v) = b[state]
                .iter()
                .find(|v| u.post == v.post && u.goals.is_subset(&v.goals))
            else {
                let obstacles = b[state]
                    .iter()
                    .map(|v| {
                        json!({"implementation":v.index,
                      "missing":u.goals.difference(&v.goals).collect::<Vec<_>>(),
                      "post":v.post,"same_post":v.post==u.post})
                    })
                    .collect::<Vec<_>>();
                return json!({"preserved":false,"state":state,"source":u,"attempts":obstacles});
            };
            links.push(json!([state, u.index, v.index]));
        }
    }
    json!({"preserved":true,"witnesses":links})
}

pub fn query(req: &Value) -> Result<Value> {
    let t = Task::deserialize(req)?;
    ensure!(!t.forms.is_empty(), "须有候选");
    ensure!(
        t.labels.is_empty() || t.labels.keys().eq(t.forms.keys()),
        "读数须覆盖全部候选"
    );
    t.problem.validate()?;
    let rows = classify(&t)?;
    let mut comparisons = json!({});
    let mut violates = vec![];
    for (a, x) in &rows {
        for (b, y) in &rows {
            if a == b {
                continue;
            }
            let test = replaces(x, y);
            if test["preserved"] == false && !t.labels.is_empty() && t.labels[a] == t.labels[b] {
                violates.push(json!([a, b]));
            }
            comparisons[a][b] = test;
        }
    }
    let mut unassigned: Set = rows.keys().cloned().collect();
    let mut groups = vec![];
    while let Some(a) = unassigned.pop_first() {
        let mut group = vec![a.clone()];
        unassigned.retain(|b| {
            let equiv =
                comparisons[&a][b]["preserved"] == true && comparisons[b][&a]["preserved"] == true;
            if equiv {
                group.push(b.clone());
            }
            !equiv
        });
        groups.push(group);
    }
    let absent: Vec<_> = rows
        .iter()
        .filter(|(_, profile)| profile.values().all(Vec::is_empty))
        .map(|(k, _)| k)
        .collect();
    Ok(
        json!({"classes":groups,"unsupported":absent,"rows":rows,"replacement":comparisons,
        "post_observed":t.forms.values().next().is_some_and(|r|!r[0].post.is_empty()),
        "recoverable":(!t.labels.is_empty()).then_some(violates.is_empty()),"loss":violates}),
    )
}

pub fn verify(q: &Value, result: &Value) -> Result<()> {
    ensure!(query(q)? == *result, "作用组或替代见证有误");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn same_marginals_different_actions() -> Result<()> {
        let mut q = json!({"problem":{"worlds":[{"id":"s","needs":{"p":[["x"]],"q":[["y"]]}}]},
          "forms":{"one":[{"items":["x"],"post":{"s":["a"]}},{"items":["y"],"post":{"s":["b"]}}],
                   "two":[{"items":["x"],"post":{"s":["b"]}},{"items":["y"],"post":{"s":["a"]}}]},
          "labels":{"one":"same","two":"same"}});
        let answer = query(&q)?;
        assert_eq!(answer["recoverable"], false);
        assert_eq!(array(&answer["classes"])?.len(), 2);
        for rows in q["forms"].as_object_mut().unwrap().values_mut() {
            for r in rows.as_array_mut().unwrap() {
                r.as_object_mut().unwrap().shift_remove("post");
            }
        }
        assert_eq!(query(&q)?["recoverable"], true);
        Ok(())
    }
}
