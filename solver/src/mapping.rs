//! 从整批上下界反求一份共享的方义关系。参见 Application.Mapping.interval。
use crate::{config, value::*};
use anyhow::{Context, Result, ensure};
use serde::Deserialize;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Row {
    id: usize,
    uses: Set,
    lower: Set,
    #[serde(default)]
    upper: Option<Set>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    #[serde(default)]
    table: Option<Vec<Row>>,
    #[serde(default)]
    by: Option<String>,
    query: Set,
    #[serde(default)]
    omit: BTreeSet<usize>,
    #[serde(default)]
    open: bool,
}

fn components(raw: &Value, setting: &Value) -> Result<Set> {
    if raw.is_array() {
        return Ok(Set::deserialize(raw)?);
    }
    let label = string(raw)?;
    if optional(setting, "skip")?.iter().any(|s| label.contains(s)) {
        return Ok(Set::new());
    }
    if let Some(split) = setting.get("split")
        && !optional(setting, "keep")?.contains(label)
    {
        let separators = string(split)?;
        return Ok(label
            .split(|c: char| separators.contains(c))
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(str::to_owned)
            .collect());
    }
    Ok(Set::from([label.to_string()]))
}

fn textbook(by: &str, open: bool) -> Result<Vec<Row>> {
    let cfg = config::json("mapping.json")?;
    let field = cfg["fields"].get(by).context("映射的前件列不存在")?;
    let data: Value = serde_json::from_str(config::text(string(&cfg["path"])?)?)?;
    let mut rows = vec![];
    for row in array(&data["rows"])? {
        let mut lower = Set::deserialize(&row[string(&cfg["outcome"])?])?;
        let partial = lower.remove("");
        if partial && cfg["drop_partial"] == true {
            continue;
        }
        let uses = components(&row[string(&field["name"])?], field)?;
        if !uses.is_empty() {
            rows.push(Row {
                id: number(&row["id"])?,
                uses,
                upper: (!open && !partial).then(|| lower.clone()),
                lower,
            });
        }
    }
    Ok(rows)
}

/// 每一项的可用来路是使它不突破任何已知上界的全部因子。
/// 必有而无来路的项由每一行另担，不能悄悄放宽别行的上界。
pub fn query(input: &Value) -> Result<Value> {
    let req = Request::deserialize(input)?;
    let mut rows = if let Some(rows) = req.table {
        ensure!(
            req.by.is_none() && !req.open,
            "自带上下界不能另指定列或开放方式"
        );
        rows
    } else {
        textbook(req.by.as_deref().context("请给出要反推的列")?, req.open)?
    };
    let mut ids = BTreeSet::new();
    for r in &rows {
        ensure!(
            ids.insert(r.id) && r.upper.as_ref().is_none_or(|u| r.lower.is_subset(u)),
            "行号重复或下界超出上界"
        );
    }
    rows.retain(|r| !req.omit.contains(&r.id));
    ensure!(!rows.is_empty(), "关系没有可用的记录");
    let mut upper: BTreeMap<&String, Set> = BTreeMap::new();
    let mut domain = Set::new();
    for r in &rows {
        domain.extend(r.lower.iter().cloned());
        if let Some(u) = &r.upper {
            domain.extend(u.iter().cloned());
        }
    }
    let mut refs: BTreeMap<&String, Vec<usize>> = BTreeMap::new();
    for r in &rows {
        for f in &r.uses {
            refs.entry(f).or_default().push(r.id);
            let all = upper.entry(f).or_insert_with(|| domain.clone());
            if let Some(u) = &r.upper {
                all.retain(|d| u.contains(d));
            }
        }
    }
    let mut retained = 0;
    let mut exceptions = Object::new();
    let mut must = BTreeMap::<&String, Vec<usize>>::new();
    for r in &rows {
        let mut residual = Object::new();
        for d in &r.lower {
            let sources: Vec<_> = r.uses.iter().filter(|f| upper[f].contains(d)).collect();
            if sources.is_empty() {
                let mut excluded = Object::new();
                for f in &r.uses {
                    let witness = rows
                        .iter()
                        .find(|s| {
                            s.uses.contains(f) && s.upper.as_ref().is_some_and(|u| !u.contains(d))
                        })
                        .context("缺反例行")?;
                    excluded.insert(f.clone(), witness.id.into());
                }
                residual.insert(d.clone(), Value::Object(excluded));
            } else {
                retained += 1;
                if sources.iter().all(|f| req.query.contains(*f)) {
                    must.entry(d).or_default().push(r.id);
                }
            }
        }
        if !residual.is_empty() {
            exceptions.insert(r.id.to_string(), residual.into());
        }
    }
    let mut permitted: BTreeMap<&String, Vec<&String>> = BTreeMap::new();
    let mut witnesses = Object::new();
    let mut unsupported = vec![];
    for f in &req.query {
        if let Some(values) = upper.get(f) {
            witnesses.insert(f.clone(), json!({"rows":refs[f],"upper":values}));
            for d in values {
                permitted.entry(d).or_default().push(f);
            }
        } else {
            unsupported.push(f);
        }
    }
    let input_count: usize = rows.iter().map(|r| r.lower.len()).sum();
    let forced: Set = must.keys().map(|k| (*k).clone()).collect();
    let may: Set = permitted.keys().map(|k| (*k).clone()).collect();
    ensure!(forced.is_subset(&may), "上下界相抵");
    let law = json!({"from":witnesses,"forced":forced,"possible":may,"mandatory_rows":must,"allowed_by":permitted});
    Ok(
        json!({"rows":rows.len(),"factors":upper.len(),"domain":domain.len(),
        "given":input_count,"retained":retained,"outside":input_count-retained,
        "fits":exceptions.is_empty(),"extra":exceptions,"unsupported":unsupported,
        "exact":if input_count==retained && unsupported.is_empty(){&law}else{&Value::Null},
        "after_separation":if unsupported.is_empty(){&law}else{&Value::Null}}),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn responsibility_moves_but_union_is_forced() -> Result<()> {
        let mut q = json!({"table":[{"id":0,"uses":["a","b"],"lower":["h"],"upper":["h","k"]}],
            "query":["a","b"]});
        let r = query(&q)?;
        assert_eq!(r["exact"]["forced"], json!(["h"]));
        assert_eq!(r["exact"]["possible"], json!(["h", "k"]));
        q["query"] = json!(["a"]);
        assert_eq!(query(&q)?["exact"]["forced"], json!([]));
        Ok(())
    }
    #[test]
    fn shared_bound_and_missing() -> Result<()> {
        let mut q = json!({"table":[{"id":0,"uses":["a"],"lower":["h"]},
            {"id":1,"uses":["a"],"lower":[],"upper":[]}],"query":["a"]});
        let r = query(&q)?;
        assert_eq!(r["extra"]["0"]["h"]["a"], 1);
        assert_eq!(r["exact"], Value::Null);
        q["table"][1]["upper"] = Value::Null;
        assert_eq!(query(&q)?["exact"]["forced"], json!(["h"]));
        Ok(())
    }
}
