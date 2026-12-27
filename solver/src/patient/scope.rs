//! 区分同一份历史的补证与未来复诊。前者只改变假设域，后者必须另有实际服药。
use crate::{
    Solver,
    diagram::cover::{self, Problem, World},
    materia::{self, synthesis},
    meaning, scheme, transition,
    value::*,
};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::collections::BTreeMap;

pub(super) fn review(full: &Value) -> Result<Value> {
    let mut facts = strings(
        full["record"]
            .get("current")
            .unwrap_or(&full["record"])
            .get("facts")
            .context("缺本次复察事实")?,
    )?;
    let cfg = scheme::data()?;
    let joint = string(&cfg["joint"])?;
    let mut linked = Object::new();
    if full["record"].get("prior").is_some() {
        for (past, key) in obj(&cfg["binding"][joint])? {
            let parent = string(key)?;
            if obj(&full["readings"])?
                .values()
                .all(|r| r["as_of_first"]["proof"].get(parent).is_some())
            {
                facts.insert(past.clone());
                linked.insert(past.clone(), key.clone());
            }
        }
    }
    let q = json!({"op":"review","facts":facts});
    Ok(json!({"query":q,"from_first":linked,"result":transition::query(&q)?}))
}

fn scenario(id: &str, s: &Value) -> Result<World> {
    let mut needs = BTreeMap::new();
    for (k, v) in obj(&s["admissible"])? {
        let choices = obj(v)?.keys().map(|x| vec![x.clone()]).collect();
        needs.insert(k.clone(), choices);
    }
    Ok(World {
        id: id.into(),
        needs,
        blocks: vec![],
    })
}

pub(super) fn compare(s: &Solver, drug: &Value, probes: &Value) -> Result<Value> {
    let primary = "本诊";
    let initial = &drug["solutions"];
    ensure!(initial["status"] != "相抵", "须先解决原读法相抵");
    let mut worlds = vec![scenario(primary, initial)?];
    let mut layers = json!({});
    let mut conflicts = json!({});
    let mut columns = Object::new();
    let mut q = drug["query"].clone();
    for field in ["nth", "inspect"] {
        q.as_object_mut().unwrap().shift_remove(field);
    }
    q["loosen"] = false.into();
    for (id, spec) in obj(probes)? {
        ensure!(!id.trim().is_empty() && id != primary, "分支名错误");
        let mut copy = q.clone();
        let mut evidence = strings(&q["facts"])?;
        if spec.is_array() {
            evidence.extend(strings(spec)?);
        } else {
            ensure!(
                obj(spec)?
                    .keys()
                    .all(|k| matches!(k.as_str(), "add" | "assumptions" | "trials")),
                "分支只能追加观察或切换对应"
            );
            evidence.extend(optional(spec, "add")?);
            for key in ["assumptions", "trials"] {
                if let Some(v) = spec.get(key) {
                    copy[key] = v.clone();
                }
            }
        }
        let opposition = super::duplicate(&evidence);
        if !opposition.is_empty() {
            conflicts[id] = json!(opposition);
            continue;
        }
        copy["facts"] = json!(evidence);
        let solved = synthesis::query(s.materia()?, &copy)?;
        if solved["status"] == "相抵" {
            conflicts[id] = solved["conflicts"].clone();
            continue;
        }
        worlds.push(scenario(id, &solved)?);
        layers[id] = json!({"query":copy,"answer":solved});
    }
    let all: Set = worlds
        .iter()
        .flat_map(|w| w.needs.values().flatten().flatten().cloned())
        .collect();
    // 每个解释只准使用在该解释上找到承担项的药位。另按组合审查全域内的排除项。
    for world in &mut worlds {
        let offered: Set = world.needs.values().flatten().flatten().cloned().collect();
        world
            .blocks
            .extend(all.difference(&offered).map(|k| vec![k.clone()]));
    }
    let mut blocks = vec![];
    let warnings = materia::screening(&all.iter().cloned().collect::<Vec<_>>())?;
    if crate::config::json("synthesis.json")?["hold_screened_pairs"] == true {
        for pair in array(&warnings)? {
            blocks.push(vec![
                string(&pair["left"])?.into(),
                string(&pair["right"])?.into(),
            ]);
        }
    }
    if let Some(group) = q.get("blocks") {
        for row in array(group)? {
            if strings(row)?.is_subset(&all) {
                blocks.push(serde_json::from_value(row.clone())?);
            }
        }
    }
    let limit = number(&super::reading()?["display"]["groups"])?;
    let problem = Problem {
        items: vec![],
        worlds,
        blocks,
        limit: Some(limit),
        nth: None,
    };
    let family = cover::solve(&problem, None)?;
    let mut signatures = json!(null);
    if let Some(initial_plans) = family["by_world"][primary]["minimal"].as_array() {
        for (j, plan) in initial_plans.iter().enumerate() {
            columns.insert((j + 1).to_string(), json!([{"items":plan}]));
        }
        if !columns.is_empty() {
            let labels: Object = columns
                .keys()
                .map(|k| (k.clone(), json!(primary)))
                .collect();
            let req = json!({"problem":problem,"forms":columns,"labels":labels});
            signatures = json!({"query":req,"answer":meaning::query(&req)?});
        }
    }
    Ok(
        json!({"problem":problem,"scope":layers,"conflicts":conflicts,"selection":family,"initial_classes":signatures,"screening":warnings}),
    )
}

pub(super) fn verify(s: &Solver, data: &Value) -> Result<()> {
    for item in obj(&data["scope"])?.values() {
        synthesis::verify(s.materia()?, &item["query"], &item["answer"])?;
    }
    cover::verify(&data["problem"], &data["selection"])?;
    if let Some(q) = data["initial_classes"].get("query") {
        meaning::verify(q, &data["initial_classes"]["answer"])?;
    }
    Ok(())
}
