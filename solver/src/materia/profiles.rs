//! 对应的原列先分别投到单个主体实有的属性组，再求交。属性来源保留到原药位。
use super::{Materia, synthesis};
use crate::{
    config,
    diagram::cover::{Problem, solve},
    distance, recover,
    value::*,
};
use anyhow::{Result, ensure};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

type Profile = BTreeMap<String, Set>;

/// 一味可能有多味或多个性。逐项取有明载依据的完整元组，不从另一种药借坐标。
fn points(
    m: &Materia,
    member: &str,
    attributes: &[&str],
    scope: &Set,
) -> Result<Vec<(Profile, Set)>> {
    let mut result = vec![];
    for e in m.same(member) {
        if !scope.contains(&e.key.1) {
            continue;
        }
        let mut tuples = vec![(Profile::new(), Set::new())];
        for &field in attributes {
            let mut next = vec![];
            for k in &e.refs {
                let r = &m.facts[k];
                if r["formal"]["predicate"] != field
                    || r["time"] != ""
                    || r["conditions"] != json!([])
                    || r["unless"] != json!([])
                {
                    continue;
                }
                let v = string(&r["object"])?;
                for (set, refs) in &tuples {
                    let mut s = set.clone();
                    s.insert(field.into(), Set::from([v.into()]));
                    let mut ids = refs.clone();
                    ids.insert(k.clone());
                    next.push((s, ids));
                }
            }
            tuples = next;
        }
        result.extend(tuples);
    }
    Ok(result)
}
pub fn project(m: &Materia, comparisons: &Value, req: &Value) -> Result<Value> {
    let cfg = config::json("profiles.json")?;
    let attrs = list(&cfg["columns"])?;
    ensure!(
        !attrs.is_empty() && strings(&cfg["columns"])?.len() == attrs.len(),
        "性味坐标为空或重复"
    );
    let scope = strings(&cfg["source_scope"])?;
    let mut rows = Object::new();
    let mut common: Option<BTreeSet<Profile>> = None;
    let mut union = BTreeSet::new();
    let mut simple = vec![None::<Set>; attrs.len()];
    let mut in_every: Option<Set> = None;
    let mut listed = Set::new();
    let mut original = vec![];
    for b in array(&comparisons["branches"])? {
        for row in array(&b["rows"])? {
            let id = number(&row["id"])?.to_string();
            let mut covered = BTreeSet::new();
            let mut report = json!({"matched":b["matched"],"bearers":{}});
            let mut unknown = vec![];
            let column = &row["answers"][string(&cfg["source_field"])?];
            let names = strings(column)?;
            original.push(json!({"id":row["id"],"members":column}));
            listed.extend(names.iter().cloned());
            match &mut in_every {
                None => in_every = Some(names),
                Some(a) => a.retain(|m| names.contains(m)),
            }
            for member in list(column)? {
                let tuples = points(m, member, &attrs, &scope)?;
                if tuples.is_empty() {
                    unknown.push(member);
                    continue;
                }
                covered.extend(tuples.iter().map(|(k, _)| k.clone()));
                report["bearers"][member] = json!(tuples);
            }
            report["unresolved"] = json!(unknown);
            for (j, key) in attrs.iter().enumerate() {
                let labels = covered
                    .iter()
                    .flat_map(|h| h[*key].iter().cloned())
                    .collect::<Set>();
                match &mut simple[j] {
                    None => simple[j] = Some(labels),
                    Some(s) => s.retain(|t| labels.contains(t)),
                }
            }
            ensure!(rows.insert(id, report).is_none(), "同一资料被多次取用");
            union.extend(covered.iter().cloned());
            match &mut common {
                None => common = Some(covered),
                Some(a) => a.retain(|x| covered.contains(x)),
            }
        }
    }
    let required = common.unwrap_or_default();
    let mut targets = Object::new();
    for tup in &required {
        let title = attrs
            .iter()
            .flat_map(|&f| tup[f].iter())
            .cloned()
            .collect::<Vec<_>>()
            .join("·");
        ensure!(targets.insert(title, json!(tup)).is_none(), "性味组重名");
    }
    let marginal: Object = attrs
        .iter()
        .zip(simple)
        .map(|(k, s)| (k.to_string(), json!(s.unwrap_or_default())))
        .collect();
    let mut answer = json!({"rows":rows,"assumption":cfg["transfer"],"pending":cfg["unknown"],"individual":marginal,"common":required,"possible":union});
    if !targets.is_empty() {
        let mut q = json!({"facts":[],"targets":targets,"loosen":false});
        for key in ["exclude", "blocks", "preparations"] {
            if let Some(input) = req.get(key) {
                q[key] = input.clone();
            }
        }
        let formulation = synthesis::query(m, &q)?;
        let full = &formulation["exact"];
        for (label, roster) in [
            ("shared", in_every.unwrap_or_default()),
            ("observed", listed),
        ] {
            let mut cut: Problem = serde_json::from_value(full["problem"].clone())?;
            let mut admitted = Set::new();
            for w in &mut cut.worlds {
                for choices in w.needs.values_mut() {
                    choices.retain(|b| b.iter().all(|k| roster.contains(k)));
                    admitted.extend(choices.iter().flatten().cloned());
                }
            }
            // 这里只承接由同列产生的正文字阻断组。
            ensure!(
                cut.blocks.iter().flatten().all(|t| !t.starts_with('!')),
                "限制到子菜单须另处理否定条件"
            );
            cut.blocks
                .retain(|b| b.iter().all(|k| admitted.contains(k)));
            let sub = solve(&cut, None)?;
            answer[label] = json!({"problem":cut,"answer":sub});
        }
        answer["edits"] = distance::from_examples(&full["answer"], &json!(original))?;
        answer["formulation"] = formulation;
        answer["query"] = q;
    }
    Ok(answer)
}
pub fn query(m: &Materia, req: &Value) -> Result<Value> {
    ensure!(
        obj(req)?.keys().all(|s| matches!(
            s.as_str(),
            "facts" | "omit" | "exclude" | "blocks" | "preparations"
        )),
        "性味反查字段超出范围"
    );
    let mut q = json!({"facts":req["facts"]});
    if let Some(omit) = req.get("omit") {
        q["omit"] = omit.clone();
    }
    let comparison = recover::query(&q)?;
    project(m, &comparison, req)
}
