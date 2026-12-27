//! 在完整结果上选取读数。摘要与反查不替代原证书。
use crate::{config, diagram, scheme, value::*};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};

pub fn menu() -> Result<Value> {
    let d = scheme::data()?;
    let mut out = json!({"设例":obj(config::json("examples.json")?)?.keys().collect::<Vec<_>>(),"读法":d["options"]});
    for p in obj(&d["stages"])?.keys() {
        let spec = scheme::build(p, &Set::new(), string(&d["joint"])?)?;
        let names: Object = obj(&spec["rules"])?
            .iter()
            .map(|(k, r)| (k.clone(), r["title"].clone()))
            .collect();
        out[p] = json!({"输入":config::json("inputs.json")?[p],"问题":names});
    }
    Ok(out)
}
fn short(v: &Value, spec: &Value) -> Result<Value> {
    if v["status"] == "相抵" {
        return Ok(
            json!({"状态":v["status"],"原因":v["conflict"]["kind"],"极小组":v["conflict"]["core"]}),
        );
    }
    let mut direct = json!({});
    for (k, r) in obj(&spec["rules"])? {
        let kind = string(&r["kind"])?;
        if v["proof"].get(k).is_some() && !matches!(kind, "约束" | "决定" | "决定投影" | "缺口")
        {
            direct[kind][k] = r["title"].clone();
        }
    }
    let mut view = json!({"状态":v["status"],"有据":direct,"指征":v["positive"],"受阻":v["blocked"],
        "共同决定":v["common"],"共同投影":v["names"],"至少一份可行":v["possible"],"无方案解释":v["answers"]["noAction"]["status"]});
    if let Some(s) = v["supplements"].as_object() {
        for (k, u) in s {
            view["补足前件"][k] = json!({"极小组":u["count"],"最少项":u["size"],"最少组数":u["shortest_count"],"一例":u["one"]});
        }
    }
    Ok(view)
}

pub fn brief(out: &Value) -> Result<Value> {
    let mut result = json!({"本次给证":out["record"]["facts"],"相抵读法":out["inconsistent"]});
    for (n, f) in obj(&out["readings"])? {
        let mut views = json!({});
        for (school, v) in obj(&f["views"])? {
            views[school] = short(v, &f["scheme"])?;
        }
        if let Some(first) = f.get("as_of_first") {
            views["初诊时的共同决定"] = first.get("common").unwrap_or(&first["status"]).clone();
        }
        if let Some(a) = f.get("across_sources") {
            views["两家独立结果取交"] =
                json!({"共同投影":a["names"],"同一制本或决定号":a["common"]});
        }
        result["读法"][n] = views;
    }
    if !array(&out["feasible"])?.is_empty() {
        result["所有有解读法均可取"] = out["common"].clone();
        result["所有有解读法的共同投影"] = out["shared_names"].clone();
    }
    if let Some(review) = out.get("review") {
        result["制本"] = json!({});
        for (k, v) in obj(&review["versions"])? {
            let slots = array(&v["slots"])?
                .iter()
                .map(|x| &x["raw"])
                .collect::<Vec<_>>();
            let gates: Object = obj(&v["gates"])?
                .iter()
                .map(|(n, g)| (n.clone(), g["status"].clone()))
                .collect();
            result["制本"][k] = json!({"原列":slots,"原量比":v["ratios"]["original"],"合乎指定方文":v["matches"],"审查":gates,"缺项":v["gaps"]});
        }
        result["审查范围"] = review["limits"].clone();
    }
    if let Some(exposure) = out.get("exposure") {
        let mut data = obj(exposure)?.clone();
        data.shift_remove("sources");
        result["实服核查"] = data.into();
    }
    Ok(result)
}

pub fn trace(out: &Value, target: &str, nth: Option<usize>) -> Result<Value> {
    let group = string(&scheme::data()?["joint"])?;
    let mut result = json!({});
    let mut found = false;
    for (name, f) in obj(&out["readings"])? {
        let (spec, r) = (&f["scheme"], &f["views"][group]);
        if let Some(i) = nth {
            if let Some(s) = r["supplements"].get(target)
                && s["count"].as_u64().is_none_or(|n| n > i as u64)
            {
                result[name] = json!({"总组数":s["count"],"序号":i,"补证":diagram::nth(&r["certificate"],s,i)?});
                found = true;
            }
            continue;
        }
        if r["status"] == "相抵" {
            let mut conflict = obj(&r["conflict"])?.clone();
            conflict.shift_remove("base");
            result[name] = conflict.into();
            found = true;
            continue;
        }
        if spec["rules"].get(target).is_none() {
            let uses = spec["uses"].get(target).cloned().unwrap_or(json!([]));
            found |= !array(&uses)?.is_empty();
            result[name] = json!({"本项可供检索的下一步":uses});
            continue;
        }
        found = true;
        let (mut seen, mut sources, mut evidence) = (json!({}), json!({}), json!({}));
        let mut todo = vec![target];
        let mut visited = Set::new();
        while let Some(t) = todo.pop() {
            if !visited.insert(t.into()) {
                continue;
            }
            let k = atom(t);
            if seen.get(k).is_some() {
                continue;
            }
            let basis = &r["proof"][t];
            if let Some(rule) = spec["rules"].get(k) {
                let mut row = rule.clone();
                row["实际依据"] = basis.clone();
                row["判定"] = r["answers"][k]["status"].clone();
                seen[k] = row;
                for s in list(&rule["sources"])? {
                    sources[s] = spec["sources"][s].clone();
                }
                if !basis.is_null() {
                    todo.extend(list(basis)?.into_iter().rev());
                } else {
                    for body in array(&rule["any"])?.iter().rev() {
                        todo.extend(list(body)?.into_iter().rev());
                    }
                }
            } else if let Some(ids) = out["record"]["by_fact"].get(t) {
                evidence[t] = ids.clone();
            } else if !basis.is_null() {
                for cause in list(basis)? {
                    if cause == t {
                        continue;
                    }
                    let i = array(&spec["links"])?
                        .iter()
                        .position(|p| *p == json!([cause, t]))
                        .context("传递来源缺失")?;
                    for s in list(&spec["rules"][format!("link{}", i + 1)]["sources"])? {
                        sources[s] = spec["sources"][s].clone();
                    }
                    todo.push(cause);
                }
            } else {
                evidence[t] = if r["proof"].get(opposite(t)).is_some() {
                    "查到反面"
                } else {
                    "未给"
                }
                .into();
            }
        }
        result[name] = json!({"判定":r["answers"][target],"自由项":r["certificate"]["order"],"路径":seen,
        "记录号":evidence,"来源":sources,"补证":r["supplements"][target]});
    }
    ensure!(found, "没有对应的判断或补证序号");
    Ok(result)
}
