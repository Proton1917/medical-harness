//! 保留同一近案完整的参考列。只对新增且有依据的要求、病历排除和配伍限制求改动。
use super::{pick, reading};
use crate::{
    Solver, config,
    materia::{self, synthesis},
    revision,
    value::*,
};
use anyhow::{Result, ensure};
use serde_json::{Value, json};

fn relevant(row: &Value, drug: &Value) -> Result<Set> {
    let extra = strings(&row["extra"])?;
    let trial = &drug["solutions"];
    let mut goals = Set::new();
    let mut causes = extra;
    for r in array(&trial["evidence"]["rules"])? {
        if !strings(&r["needs"])?.is_disjoint(&causes) {
            goals.insert(string(&r["goal"])?.into());
        }
    }
    let claims = array(&trial["evidence"]["derivations"])?;
    loop {
        let old = causes.len();
        for r in claims {
            if !strings(&r["needs"])?.is_disjoint(&causes) {
                let id = string(&r["id"])?;
                causes.insert(format!("@{id}"));
                if r.get("target").is_some() {
                    goals.insert(id.into());
                }
            }
        }
        if causes.len() == old {
            break;
        }
    }
    if let Some(requested) = drug["query"]["targets"].as_object() {
        goals.extend(requested.keys().cloned());
    }
    Ok(goals)
}

fn one(
    s: &Solver,
    referral: &Value,
    plans: &Value,
    drug: &Value,
    patient: &Value,
) -> Result<Value> {
    let cfg = reading()?;
    let mut view = pick(
        referral,
        &[
            "id",
            "formula",
            "treatment",
            "kind",
            "parts",
            "matched",
            "missing",
            "extra",
            "members",
            "empty_positions",
            "score",
        ],
    );
    let [p, r] = <[u64; 2] as serde::Deserialize>::deserialize(&cfg["match"]["ratio"])?;
    ensure!(r != 0 && p <= r, "近案比例错误");
    let [same, all] = <[u64; 2] as serde::Deserialize>::deserialize(&referral["score"])?;
    let unresolved: Set = strings(&cfg["match"]["context"])?
        .intersection(&strings(&view["missing"])?)
        .cloned()
        .collect();
    view["unconfirmed_context"] = json!(unresolved);
    view["near"] = json!(
        unresolved.is_empty()
            && u128::from(r) * u128::from(same) >= u128::from(p) * u128::from(all)
    );
    ensure!(
        array(&referral["opposed"])?.is_empty(),
        "不能转用有明反的近案"
    );
    if referral["kind"] == "alternative" || !array(&referral["empty_positions"])?.is_empty() {
        view["status"] = "备选方药列未分或原列有空位".into();
        return Ok(view);
    }
    if obj(&plans["versions"])?
        .values()
        .any(|r| r["name"] == referral["formula"] && r["status"] == "受阻")
        || array(&plans["negative"])?
            .iter()
            .any(|r| r["name"] == referral["formula"])
    {
        view["status"] = "同名用方尚有相反依据".into();
        return Ok(view);
    }
    let baseline: Set = list(&referral["members"])?
        .into_iter()
        .map(str::to_owned)
        .collect();
    let trial = &drug["solutions"];
    let requested = relevant(referral, drug)?;
    let mut needs = json!({});
    let mut items = baseline.clone();
    needs[string(&cfg["anchor"])?] = json!(baseline.iter().map(|x| [x]).collect::<Vec<_>>());
    let mut coverage = Object::new();
    for g in &requested {
        let role = &trial["admissible"][g];
        let names: Vec<_> = obj(role)?.keys().collect();
        ensure!(needs.get(g).is_none(), "原方保留要求与新目标重名");
        needs[g] = json!(names.iter().map(|x| [x]).collect::<Vec<_>>());
        coverage.insert(g.clone(), role.clone());
        items.extend(names.into_iter().cloned());
    }
    let risks = synthesis::restrictions(s.materia()?, patient, &baseline)?;
    let list = items.iter().cloned().collect::<Vec<_>>();
    let alerts = materia::screening(&list)?;
    let mut blocks = Vec::<Set>::new();
    for name in obj(&risks["excluded"])?.keys() {
        blocks.push(Set::from([name.clone()]));
    }
    if config::json("synthesis.json")?["hold_screened_pairs"] == true {
        for x in array(&alerts)? {
            blocks.push(Set::from([
                string(&x["left"])?.into(),
                string(&x["right"])?.into(),
            ]));
        }
    }
    if let Some(reject) = patient.get("blocks") {
        for xs in array(reject)? {
            let block = strings(xs)?;
            ensure!(!block.is_empty(), "排除组为空");
            if block.is_subset(&items) {
                blocks.push(block);
            }
        }
    }
    let q = json!({"base":referral["members"],"problem":{"items":items,"worlds":[{"id":"本诊","needs":needs}],
        "blocks":blocks,"limit":cfg["display"]["groups"]}});
    let result = revision::query(&q)?;
    let status = if result["count"] == 0 {
        "新增要求与原列不能兼顾"
    } else if result["minimum"] == 0 {
        "所列条件不要求改动"
    } else {
        "有条件改列"
    };
    view["status"] = status.into();
    view["query"] = q;
    view["basis"] = coverage.into();
    view["review"] = risks;
    view["screening"] = alerts;
    view["revision"] = result;
    Ok(view)
}

pub(super) fn adapt(
    s: &Solver,
    archive: &Value,
    plans: &Value,
    drug: &Value,
    patient: &Value,
) -> Result<Value> {
    let cfg = reading()?;
    let mut out = json!({"condition":cfg["carry"],"items":[]});
    if !patient
        .get("adapt")
        .unwrap_or(&cfg["adapt"])
        .as_bool()
        .ok_or_else(|| anyhow::anyhow!("adapt 必须为布尔值"))?
        || drug["solutions"]["status"] == "相抵"
    {
        return Ok(out);
    }
    let same = array(&archive["full"])?;
    let sources = if same.is_empty() {
        array(&archive["near"])?
    } else {
        same
    };
    let mut items = vec![];
    for row in sources {
        items.push(one(s, row, plans, drug, patient)?);
    }
    out["items"] = items.into();
    Ok(out)
}
