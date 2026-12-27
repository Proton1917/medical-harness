//! 复原录入者明标的有号病历。逐项校验来源与方向后交由全书库查询。
use crate::{chart::Table, config, library::Library, records};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::collections::{BTreeMap, HashMap};

fn prepare(lib: &Library, case: &Value) -> Result<(Value, Value)> {
    ensure!(
        case.as_object().is_some_and(|o| o.contains_key("decision")
            && o.contains_key("records")
            && o.keys()
                .all(|k| matches!(k.as_str(), "records" | "decision" | "ask" | "together"))),
        "带号记录不能另混入未定位的观察或假设"
    );
    let row = records::collect(case)?;
    let cfg = config::json("chart.json")?;
    let table = Table::build(lib, cfg)?;
    let pulse = &cfg["pulse"];
    let rec = config::json("records.json")?;
    let protocol = &rec["protocol"];
    let inputs = config::json("inputs.json")?;
    let first = &inputs[protocol["first"].as_str().context("缺首诊时相")?];
    let mut codes = BTreeMap::<i64, Vec<&str>>::new();
    let mut labels = HashMap::new();
    let mut sources = json!({});
    for r in row["records"].as_array().unwrap() {
        let id = r["id"].as_str().unwrap();
        if row["by_record"][id][0].is_null() {
            continue;
        }
        let n = r["atom"].as_i64().context("需明标有号项")?;
        let e = table
            .entries
            .get(&n)
            .with_context(|| format!("{id} 缺少已判读的有号项"))?;
        let kinds = cfg["levels"]
            .get(e.level)
            .or_else(|| cfg["numbered"]["additional"].get(e.level));
        ensure!(
            kinds
                .and_then(Value::as_array)
                .is_some_and(|k| k.contains(&r["kind"])),
            "{id} 待考或记录来源不合 {}",
            e.level
        );
        let f = r["fact"].as_str().unwrap();
        let term = f.strip_prefix('!').unwrap_or(f);
        ensure!(
            (n < 0) == f.starts_with('!')
                && *labels.entry(n.unsigned_abs()).or_insert(term) == term,
            "{id} 同号方向或标签不合"
        );
        let tail = e.signature.as_array().and_then(|s| s.get(1..));
        let pulse_term = first[term] == protocol["pulse"]
            && !rec["except"]
                .as_array()
                .context("缺免取脉项")?
                .iter()
                .any(|k| k == term);
        if e.level == pulse["level"]
            && (e.signature[0] == pulse["featureOperator"]
                || tail == cfg["numbered"]["pulseTail"].as_array().map(Vec::as_slice)
                || pulse_term)
        {
            ensure!(
                r["kind"] == protocol["pulse"] && r["pulse"].is_object(),
                "{id} 须明给脉诊来源"
            );
        }
        codes.entry(n).or_default().push(id);
        sources[n.to_string()] = json!({"分层":e.level,"原分项":e.reference,"依据与限制":e.basis,"原文":lib.item(e.reference)?});
    }
    let mut query = json!({"observations":codes.keys().collect::<Vec<_>>()});
    for k in ["ask", "together"] {
        if let Some(v) = case.get(k) {
            query[k] = v.clone();
        }
    }
    Ok((
        query,
        json!({"codes":codes,"sources":sources,"excluded":row["excluded"],"disputes":row["disputes"]}),
    ))
}

pub fn query(lib: &Library, case: &Value, formula: Option<&str>) -> Result<Value> {
    let (input, evidence) = prepare(lib, case)?;
    let mut out = lib.query(&input, formula)?;
    out["normalized"] = out["case"].take();
    out["case"] = case.clone();
    out["evidence"] = evidence;
    Ok(out)
}

pub fn verify(lib: &Library, case: &Value, formula: Option<&str>, out: &Value) -> Result<()> {
    let (input, evidence) = prepare(lib, case)?;
    ensure!(
        &out["case"] == case && out["evidence"] == evidence,
        "原记录或取证依据有异"
    );
    let mut core = out.clone();
    let obj = core.as_object_mut().context("查询结果须为对象")?;
    obj.shift_remove("evidence");
    let normalized = obj.shift_remove("normalized").context("未给规范化查询")?;
    obj.insert("case".into(), normalized);
    lib.verify(&input, formula, &core)
}
