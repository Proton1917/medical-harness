//! 先完成本诊推导，再把待审的终列单独代回。提交方名、药物或版本均不改变上游给证。
use super::{pick, reading};
use crate::{
    Solver, config, ids,
    materia::{self, synthesis},
    revision,
    value::*,
};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::collections::BTreeMap;

pub(super) fn check(
    s: &Solver,
    case: &Value,
    lab: &Value,
    plans: &Value,
    drug: &Value,
) -> Result<Value> {
    let q = &case["proposal"];
    let mut result = json!({});
    let members = if let Some(column) = q.get("members") {
        ensure!(obj(q)?.len() == 1, "只给药列时不得另给制本或分项");
        list(column)?
            .into_iter()
            .map(str::to_owned)
            .collect::<Vec<_>>()
    } else {
        ensure!(
            obj(q)?
                .keys()
                .all(|k| matches!(k.as_str(), "book" | "line" | "candidate")),
            "待审制本字段不合"
        );
        let book = string(&q["book"])?;
        let line = number(&q["line"])?;
        let v = s.versions()?.get(book, line)?;
        let candidate = q.get("candidate").unwrap_or(&v["candidate"]);
        let facts = ids(&lab["library"]["result"]["family"]["must"])?;
        let r = s.versions()?.review(book, line, candidate, &facts)?;
        let key = format!("{book}/{line}");
        let indication = &plans["versions"][&key];
        let mut checks = pick(
            indication,
            &["status", "sources", "blocks", "pending", "adjustment"],
        );
        if indication.is_null() {
            checks["status"] = "本诊未见直连制本依据".into();
        }
        result["version"] =
            json!({"id":v["id"],"key":key,"name":v["name"],"review":r,"indication":checks});
        let mut items = vec![];
        let policy = config::json("versions.rules.json")?;
        for slot in array(&candidate["slots"])? {
            if slot["role"] != policy["removed"] {
                items.push(string(&slot["material"])?.to_owned());
            }
        }
        items
    };
    let base = members.iter().cloned().collect::<Set>();
    ensure!(
        !base.is_empty()
            && base
                .iter()
                .all(|k| !k.starts_with(['!', '@']) && !k.trim().is_empty()),
        "待审药名错误"
    );
    let mut positions: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    for (j, name) in members.iter().enumerate() {
        positions.entry(name.clone()).or_default().push(j + 1);
    }
    positions.retain(|_, v| v.len() > 1);
    let cfg = config::json("synthesis.json")?;
    let data = &drug["solutions"];
    let mut all = base.clone();
    let mut requirements = Object::new();
    let mut covered = json!({});
    let mut gaps = vec![];
    for (g, basket) in obj(&data["admissible"])? {
        let mut groups = vec![];
        let mut held = Object::new();
        for (key, refs) in obj(basket)? {
            groups.push(json!([key]));
            all.insert(key.clone());
            if base.contains(key) {
                held.insert(key.clone(), refs.clone());
            }
        }
        if held.is_empty() {
            gaps.push(g);
        }
        covered[g] = Value::Object(held);
        requirements.insert(g.clone(), groups.into());
    }
    let cautions = synthesis::restrictions(s.materia()?, case, &base)?;
    let mut blocks: Vec<Set> = obj(&cautions["excluded"])?
        .keys()
        .map(|k| Set::from([k.clone()]))
        .collect();
    let names: Vec<_> = all.iter().cloned().collect();
    let warnings = materia::screening(&members)?;
    if cfg["hold_screened_pairs"] == true {
        for pair in array(&materia::screening(&names)?)? {
            blocks.push(Set::from([
                string(&pair["left"])?.to_owned(),
                string(&pair["right"])?.to_owned(),
            ]));
        }
    }
    if let Some(extra) = case.get("blocks") {
        for v in array(extra)? {
            let block = strings(v)?;
            ensure!(!block.is_empty(), "空的排除组");
            if block.is_subset(&all) {
                blocks.push(block);
            }
        }
    }
    let conflicts: Vec<_> = blocks.iter().filter(|s| s.is_subset(&base)).collect();
    result["members"] = json!(members);
    result["duplicates"] = json!(positions);
    result["covered"] = covered;
    result["unmet"] = json!(gaps);
    result["conflicts"] = json!(conflicts);
    result["pairs"] = warnings;
    result["subjects"] = cautions;
    result["pending"] = cfg["open"].clone();
    result["status"] = if !conflicts.is_empty() {
        "触及排除条件"
    } else if result["version"]["review"]["matches"] == false {
        "与所指制本不符"
    } else if !gaps.is_empty() {
        "所列要求未足"
    } else if requirements.is_empty() {
        "未得可核药位要求"
    } else {
        "所列药位要求已满足"
    }
    .into();
    if !requirements.is_empty() || !conflicts.is_empty() {
        if requirements.is_empty() {
            requirements.insert(
                string(&reading()?["anchor"])?.to_string(),
                json!(base.iter().map(|x| [x]).collect::<Vec<_>>()),
            );
        }
        let req = json!({"base":members,"problem":{"items":all,"worlds":[{"id":"本诊","needs":requirements}],
             "blocks":blocks,"limit":reading()?["display"]["groups"]}});
        let repair = revision::query(&req).context("从本诊要求反求修订")?;
        result["repair"] = json!({"query":req,"answer":repair});
    }
    Ok(result)
}
