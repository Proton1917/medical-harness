//! 合方时按目标选择组件，保持同一版本及全方量比。每个排除闭路都会删去包含它的解。
use crate::{
    blend, config,
    diagram::{
        self,
        cover::{self, Problem},
    },
    distance, materia,
    value::*,
    versions::Versions,
};
use anyhow::{Context, Result, ensure};
use serde::Deserialize;
use serde_json::{Value, json};
use std::collections::BTreeMap;

fn mixture_part(c: &Value, id: &str, v: &Value) -> Result<Value> {
    let mut slots = vec![];
    let roles = strings(&c["positions"])?;
    let terms = strings(&c["simple"])?;
    for row in array(&v["slots"])? {
        if !roles.contains(string(&row["role"])?) {
            continue;
        }
        let q = &row["quantity"];
        let mut slot = json!({"item":row["material"],"unit":null,"amount":null,"prep":null});
        if q["op"].as_str().is_some_and(|x| terms.contains(x))
            && q["terms"].as_array().is_some_and(|a| a.len() == 1)
        {
            let t = &q["terms"][0];
            if let (Some(n), Some(d)) = (t["numerator"].as_u64(), t["denominator"].as_u64())
                && n > 0
                && d > 0
            {
                slot["unit"] = t["unit"].clone();
                slot["amount"] = format!("{n}/{d}").into();
            }
        }
        if row["process"].as_array().is_some_and(|p| !p.is_empty()) {
            slot["prep"] = serde_json::to_string(&row["process"])?.into();
        } else if c["equal_unmarked"] == true {
            slot["prep"] = c["unmarked"].clone();
        }
        slots.push(slot);
    }
    ensure!(!slots.is_empty(), "制本没有可比较的主位 {id}");
    Ok(json!({"id":id,"slots":slots}))
}

/// 每份有约束的组件都必须从本次提供的制本目录取得。附入原制本的完整原量及方后次序。
fn versions(v: &Versions, input: &Value, c: &Value) -> Result<(Object, Object)> {
    let mut source = Object::new();
    let mut parts = Object::new();
    let mut seen = Set::new();
    for (id, key) in obj(input)? {
        ensure!(
            obj(key)?
                .keys()
                .all(|k| matches!(k.as_str(), "book" | "line")),
            "制本索引字段错误"
        );
        let row = v.get(string(&key["book"])?, number(&key["line"])?)?;
        ensure!(
            seen.insert(row["id"].to_string()),
            "同一制本不能登记为不同组件"
        );
        parts.insert(id.clone(), mixture_part(c, id, &row)?);
        let post: Vec<_> = array(&row["post"])?
            .iter()
            .map(|p| json!({"id":p["id"],"quote":p["quote"]}))
            .collect();
        source.insert(id.clone(),json!({"book":row["book"],"line":row["line"],"id":row["id"],"name":row["name"],"slots":row["slots"],"post":post}));
    }
    Ok((source, parts))
}

fn evaluate(versions_table: &Versions, q: &Value, old: Option<&Value>) -> Result<Value> {
    ensure!(
        obj(q)?
            .keys()
            .all(|s| matches!(s.as_str(), "versions" | "worlds" | "exclude" | "blocks")),
        "合方题字段越界"
    );
    let cfg = config::json("assembly.json")?;
    let (source, parts) = versions(versions_table, &q["versions"], cfg)?;
    let mut p = Problem::deserialize(
        &json!({"worlds":q["worlds"],"blocks":q.get("blocks").cloned().unwrap_or(json!([])),
        "items":source.keys().collect::<Vec<_>>(),"limit":0}),
    )?;
    for w in &p.worlds {
        ensure!(
            w.needs
                .values()
                .flatten()
                .flatten()
                .all(|k| parts.contains_key(k)),
            "方义组件未指定制本"
        );
    }
    let mut excluded = vec![];
    let mut names: Vec<String> = vec![];
    let mut owners = vec![];
    let refuse = optional(q, "exclude")?;
    for (key, v) in &source {
        for name in distance::members(v)? {
            if refuse.contains(&name) {
                excluded.push(json!({"id":key,"name":name}));
                p.blocks.push(vec![key.clone()]);
            }
            names.push(name);
            owners.push(key.clone());
        }
    }
    let pairs = materia::screening(&names)?;
    let mut flagged = vec![];
    for warn in array(&pairs)? {
        let labels = Vec::<usize>::deserialize(&warn["positions"])?
            .into_iter()
            .map(|i| owners[i - 1].clone())
            .collect::<Set>();
        if cfg["hold_screened_pairs"] == true {
            p.blocks.push(labels.iter().cloned().collect());
        }
        flagged.push(json!({"components":labels,"evidence":warn}));
    }
    // 若全组倍率已相容，任意子组可沿用同一赋值。遇到矛盾闭路，
    // 每一可行子组至少少取闭路中的一方。分支由此覆盖全部选择，包含非极小者。
    let mut forbidden = vec![];
    let mut consistent = vec![];
    let mut pending = vec![source.keys().cloned().collect::<Set>()];
    let mut visited = std::collections::BTreeSet::new();
    let ratio = |keys: &Set| -> Result<Value> {
        let req = json!({"parts":keys.iter().map(|id|&parts[id]).collect::<Vec<_>>()});
        let a = blend::query(&req)?;
        blend::verify(&req, &a)?;
        Ok(json!({"selected":keys,"request":req,"blend":a}))
    };
    while let Some(keys) = pending.pop() {
        if keys.is_empty() || !visited.insert(keys.clone()) {
            continue;
        }
        let judgment = ratio(&keys)?;
        if judgment["blend"]["status"] != "conflict" {
            consistent.push(judgment);
            continue;
        }
        let mut cycle = Set::new();
        for edge in array(&judgment["blend"]["cycle"])? {
            cycle.insert(string(&edge["from"])?.into());
            cycle.insert(string(&edge["to"])?.into());
        }
        ensure!(!cycle.is_empty() && cycle.is_subset(&keys), "闭路缺原方");
        let block: Vec<_> = cycle.iter().cloned().collect();
        if !p.blocks.contains(&block) {
            p.blocks.push(block.clone());
        }
        forbidden.push(json!({"block":block,"witness":judgment}));
        for id in cycle {
            let mut sub = keys.clone();
            sub.remove(&id);
            pending.push(sub);
        }
    }
    let result = cover::solve(&p, old.map(|d| &d["selection"]))?;
    let mut retained = vec![];
    let mut seen = std::collections::BTreeSet::new();
    for family in obj(&result["by_world"])?
        .values()
        .chain([&result["common"]])
    {
        let count = number(&family["count"]).context("组合数超出可逐张核量的范围")?;
        for i in 0..count {
            let keys = strings(&diagram::nth(&result["certificate"], family, i)?)?;
            if !seen.insert(keys.clone()) {
                continue;
            }
            let mut decision = ratio(&keys)?;
            ensure!(decision["blend"]["status"] != "conflict", "闭路排除不足");
            let mut order = BTreeMap::<String, Vec<Value>>::new();
            for id in &keys {
                for slot in array(&parts[id]["slots"])? {
                    let item = string(&slot["item"])?;
                    order
                        .entry(item.into())
                        .or_default()
                        .push(json!({"version":id,"slot":slot}));
                }
            }
            decision["roles"] = p.explain(&keys);
            decision["members"] = json!(order);
            retained.push(decision);
        }
    }
    if let Some(proof) = old {
        for row in array(&proof["choices"])?
            .iter()
            .chain(array(&proof["consistent"])?)
        {
            blend::verify(&row["request"], &row["blend"])?;
        }
        for row in array(&proof["cycles"])? {
            let v = &row["witness"];
            blend::verify(&v["request"], &v["blend"])?;
        }
    }
    let mut out = json!({"scope":cfg["scope"],"gaps":cfg["gaps"],"sources":source,"problem":p,
        "blocked":excluded,"screening":flagged,"cycles":forbidden,"consistent":consistent,"choices":retained});
    out["selection"] = result;
    Ok(out)
}
pub fn query(v: &Versions, q: &Value) -> Result<Value> {
    evaluate(v, q, None)
}
pub fn verify(v: &Versions, q: &Value, out: &Value) -> Result<()> {
    ensure!(evaluate(v, q, Some(out))? == *out, "合方选择或剂量依据不符");
    Ok(())
}
