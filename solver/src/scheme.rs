//! 由可替换的分家条件表生成一次决定的约束。以同一个读法参数贯穿初诊、实服及复察。
use crate::{config, value::*};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};

pub fn data() -> Result<&'static Value> {
    config::json("conditions.json")
}
fn clauses(any: &Value, available: &Set) -> Result<()> {
    for body in array(any)? {
        let parts = strings(body)?;
        for t in parts {
            ensure!(available.contains(atom(&t)), "前件尚未声明 {t}");
        }
    }
    Ok(())
}

pub fn build(phase: &str, options: &Set, school: &str) -> Result<Value> {
    let bundle = data()?;
    let stage = &bundle["stages"][phase];
    let inputs = obj(&config::json("inputs.json")?[phase])?
        .keys()
        .cloned()
        .collect::<Vec<_>>();
    ensure!(list(&bundle["schools"])?.contains(&school), "学派未登记");
    ensure!(
        options.iter().all(|t| bundle["options"].get(t).is_some()),
        "读法未登记"
    );
    for group in array(&bundle["exclusive"])? {
        ensure!(
            strings(group)?.intersection(options).count() <= 1,
            "读法有相抵项"
        );
    }
    let mut declared: Set = inputs.iter().cloned().collect();
    let (mut links, mut rules, mut plans, mut sources) =
        (vec![], Object::new(), Object::new(), Object::new());
    let mut names = Object::new();
    for row in array(&stage["rules"])? {
        if !list(&row["schools"])?.contains(&school)
            || row
                .get("if")
                .is_some_and(|s| !s.as_str().is_some_and(|t| options.contains(t)))
            || !optional(row, "unless")?.is_disjoint(options)
        {
            continue;
        }
        let key = if let Some(link) = row.get("link") {
            ensure!(list(link)?.len() == 2, "上位联系必须有两端");
            links.push(link.clone());
            format!("link{}", links.len())
        } else {
            string(&row["id"])?.to_owned()
        };
        let mut rule = row["rule"].clone();
        if let Some(read) = row.get("read") {
            let mut alternatives = obj(read)?.iter().filter(|(t, _)| options.contains(*t));
            if let Some((_, clauses)) = alternatives.next() {
                rule["any"] = clauses.clone();
            }
            ensure!(alternatives.next().is_none(), "同条选用相异读法 {key}");
        }
        clauses(&rule["any"], &declared)?;
        ensure!(
            !key.starts_with('!') && declared.insert(key.clone()),
            "条件号冲突 {key}"
        );
        for r in list(&rule["sources"])? {
            let src = bundle["sources"]
                .get(r)
                .with_context(|| format!("缺分项 {r}"))?;
            sources.insert(r.to_owned(), src.clone());
        }
        if let Some(plan) = row.get("plan") {
            let name = string(&row["name"])?;
            names
                .entry(name)
                .or_insert(json!([]))
                .as_array_mut()
                .unwrap()
                .push(json!([key]));
            let mut guard = vec![string(&plan["positive"])?.to_owned()];
            guard.extend(list(&plan["blocks"])?.iter().map(|k| opposite(k)));
            ensure!(
                rule["any"] == json!([guard]),
                "行动与列明审查条件不符 {key}"
            );
            plans.insert(key.clone(), plan.clone());
        }
        rules.insert(key, rule);
    }
    for (name, any) in names {
        let key = format!("name_{name}");
        ensure!(declared.insert(key.clone()), "投影号冲突");
        rules.insert(
            key,
            json!({"kind":"决定投影","title":name,"sources":[],"any":any,"note":""}),
        );
    }
    let mut empty = stage["empty"].clone();
    ensure!(
        empty.is_object() && !declared.contains("noAction"),
        "无方案条件冲突"
    );
    empty["any"] = json!([plans.keys().map(|k| opposite(k)).collect::<Vec<_>>()]);
    rules.insert("noAction".into(), empty);
    Ok(json!({"inputs":inputs,"rules":rules,"plans":plans,"links":links,"sources":sources}))
}

fn join(before: &Value, after: Value, school: &str) -> Result<Value> {
    let cfg = data()?;
    let links = &cfg["binding"][school];
    let mut rules = Object::new();
    for (k, r) in obj(&before["rules"])? {
        if r["kind"] != "决定投影" && k != "noAction" {
            rules.insert(k.clone(), r.clone());
        }
    }
    for (k, r) in obj(&after["rules"])? {
        let mut updated = r.clone();
        let mut any: Vec<Vec<String>> = serde_json::from_value(r["any"].clone())?;
        for t in any.iter_mut().flatten() {
            if let Some(other) = links.get(t.as_str()) {
                *t = string(other)?.to_string();
            }
        }
        updated["any"] = json!(any);
        ensure!(
            rules.insert(k.clone(), updated).is_none(),
            "两次判断同号 {k}"
        );
    }
    for (k, step) in obj(&after["plans"])? {
        let prev = string(&cfg["previous"][k])?;
        let title = format!(
            "{}至{}",
            string(&before["plans"][prev]["title"])?,
            string(&step["title"])?
        );
        rules.insert(
            format!("through_{k}"),
            json!({"kind":"完整路径","title":title,
            "any":[[prev,k]],"sources":[],"note":"前诊通过所列审查，本方案有实服记录，复察有据"}),
        );
    }
    let mut inputs = list(&before["inputs"])?;
    inputs.extend(
        list(&after["inputs"])?
            .into_iter()
            .filter(|k| links.get(*k).is_none()),
    );
    let mut sources = obj(&before["sources"])?.clone();
    sources.extend(obj(&after["sources"])?.clone());
    Ok(
        json!({"inputs":inputs,"rules":rules,"plans":after["plans"],"links":before["links"],"sources":sources}),
    )
}

pub fn specification(case: &Value, phase: &str, opts: &Set, school: &str) -> Result<Value> {
    let cfg = data()?;
    let mut spec = build(phase, opts, school)?;
    if case.get("prior").is_some() {
        spec = join(&build(string(&cfg["first"])?, opts, school)?, spec, school)?;
    }
    if cfg["joint"] == school
        && let Some(groups) = case.get("together")
    {
        let inputs = strings(&spec["inputs"])?;
        let available = inputs
            .into_iter()
            .chain(obj(&spec["rules"])?.keys().cloned())
            .collect();
        for (i, terms) in array(groups)?.iter().enumerate() {
            ensure!(!strings(terms)?.is_empty(), "合问须给非空条件");
            clauses(&json!([terms]), &available)?;
            spec["rules"][format!("together{i}")] = json!({"kind":"合问","title":list(terms)?.join("、"),
                "any":[terms],"sources":[],"note":"必须有同一份解释，同时满足所列条件"});
        }
    }
    Ok(spec)
}

pub fn stamp(spec: &Value, opts: &Set) -> Result<Value> {
    let mut wrapped = spec.clone();
    let (cfg, domains) = (data()?, config::json("inputs.json")?);
    let mut inputs = Object::new();
    for fact in list(&spec["inputs"])? {
        let value = obj(&cfg["stages"])?
            .keys()
            .find_map(|phase| domains[phase].get(fact))
            .context("给证无来源类别")?;
        inputs.insert(fact.to_string(), value.clone());
    }
    wrapped["inputs"] = inputs.into();
    wrapped["options"] = Value::Object(
        opts.iter()
            .map(|k| (k.clone(), cfg["options"][k].clone()))
            .collect(),
    );
    let mut uses = Object::new();
    for (k, r) in obj(&spec["rules"])? {
        let mut refs = list(&r["sources"])?;
        for clause in array(&r["any"])? {
            refs.extend(list(clause)?.into_iter().map(atom));
        }
        for f in refs {
            let values = uses.entry(f).or_insert(json!([])).as_array_mut().unwrap();
            if values.last() != Some(&json!(k)) {
                values.push(json!(k));
            }
        }
    }
    wrapped["uses"] = uses.into();
    Ok(wrapped)
}

pub fn readings(case: &Value) -> Result<Vec<(String, Set)>> {
    let mut out = vec![("主读".into(), optional(case, "options")?)];
    if let Some(map) = case.get("compare") {
        for (k, options) in obj(map)? {
            ensure!(k != "主读" && !k.trim().is_empty(), "读法名称不合");
            let set = strings(options)?;
            ensure!(out.iter().all(|(_, s)| s != &set), "读法重复");
            out.push((k.clone(), set));
        }
    }
    Ok(out)
}
