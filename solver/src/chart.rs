//! 在原表有号域中查本次明给的整词。按原项保留限定，不做子串分解。
use crate::{config, library::Library, records};
use anyhow::{Context, Result, ensure};
use serde_json::{Map, Value, json};
use std::collections::{BTreeMap, BTreeSet, HashMap};

pub(crate) struct Entry<'a> {
    pub(crate) level: &'a str,
    pub(crate) reference: &'a str,
    pub(crate) basis: &'a str,
    pub(crate) signature: &'a Value,
}

pub(crate) struct Table<'a> {
    pub(crate) entries: BTreeMap<i64, Entry<'a>>,
    names: HashMap<String, Vec<i64>>,
    menu: BTreeSet<i64>,
}

fn member(items: &Value, key: &Value) -> bool {
    items.as_array().is_some_and(|xs| xs.contains(key))
}

impl<'a> Table<'a> {
    pub(crate) fn build(lib: &'a Library, cfg: &'static Value) -> Result<Self> {
        let text = config::text(cfg["table"].as_str().context("未指定判读表")?)?;
        let mut lines = text.lines();
        let header = lines.next().context("判读表为空")?;
        ensure!(
            json!(header.split('\t').collect::<Vec<_>>()) == cfg["columns"],
            "判读表列不合"
        );
        let mut table = Table {
            entries: BTreeMap::new(),
            names: HashMap::new(),
            menu: BTreeSet::new(),
        };
        for line in lines {
            let cells: Vec<_> = line.split('\t').collect();
            let [tag, level, reference, basis] = cells[..] else {
                anyhow::bail!("判读表格式不合");
            };
            let n: i64 = tag.parse()?;
            let signature = lib.atom(n)?;
            ensure!(
                lib.is_external(n)
                    && member(&cfg["operators"], &signature[0])
                    && !basis.trim().is_empty(),
                "{tag} 不属原表观察列或缺判读"
            );
            ensure!(
                table
                    .entries
                    .insert(
                        n,
                        Entry {
                            level,
                            reference,
                            basis,
                            signature
                        }
                    )
                    .is_none(),
                "重复判读 {tag}"
            );
            if cfg["levels"].get(level).is_some() {
                table.menu.insert(n);
            }
            if let Some(names) = cfg["labels"].get(tag) {
                for name in names.as_array().context("号词应为列表")? {
                    table
                        .names
                        .entry(name.as_str().context("词项应为字符串")?.to_owned())
                        .or_default()
                        .push(n);
                }
            } else {
                let term = signature[1].as_str().context("须明列带限定的名称")?;
                ensure!(
                    signature[0] == cfg["plain"]
                        && !term.is_ascii()
                        && signature.as_array().is_some_and(|s| s.len() == 2),
                    "{tag} 缺少完整词项"
                );
                let word = if n < 0 {
                    format!("!{term}")
                } else {
                    term.to_owned()
                };
                table.names.entry(word).or_default().push(n);
            }
        }
        for k in cfg["labels"].as_object().context("名称表缺失")?.keys() {
            ensure!(
                table.entries.contains_key(&k.parse()?),
                "名称表有未判读编号 {k}"
            );
        }
        for ns in table.names.values_mut() {
            ns.sort_unstable();
        }
        Ok(table)
    }

    fn choices(&self, f: &str) -> Vec<i64> {
        if let Some(t) = f.strip_prefix('#') {
            return t
                .parse::<i64>()
                .ok()
                .filter(|n| n.to_string() == t && self.entries.contains_key(n))
                .into_iter()
                .collect();
        }
        if let Some(t) = f.strip_prefix("!#") {
            return t
                .parse::<i64>()
                .ok()
                .filter(|n| *n > 0 && n.to_string() == t && self.entries.contains_key(&-*n))
                .map(|n| -n)
                .into_iter()
                .collect();
        }
        self.names.get(f).cloned().unwrap_or_default()
    }
}

fn origin(cfg: &Value, n: i64, e: &Entry, r: &Value) -> Option<&'static str> {
    let tag = n.to_string();
    if !member(&cfg["levels"][e.level], &r["kind"]) {
        return Some("当诊与病史来源不合");
    }
    if cfg["kinds"]
        .get(&tag)
        .is_some_and(|k| !member(k, &r["kind"]))
    {
        return Some("诊法不合");
    }
    if !r["site"].is_null()
        && cfg["sites"]
            .get(&tag)
            .is_some_and(|k| !member(k, &r["site"]))
    {
        return Some("部位不合");
    }
    let p = &cfg["pulse"];
    let feature = e.signature[0] == p["featureOperator"];
    let named = e.signature[1]
        .as_str()
        .zip(p["marker"].as_str())
        .is_some_and(|(s, k)| s.contains(k));
    if e.level == p["level"] && (feature || named || member(&p["others"], &json!(n))) {
        let report = &r["pulse"];
        if !report.is_object() || !member(&p["kinds"], &r["kind"]) {
            return Some("缺切脉报告");
        }
        let needs = &p["constraints"][&tag];
        let mode = if feature { &p["feature"] } else { &p["name"] };
        if (needs.get("mode").is_none() && &report["mode"] != mode)
            || needs
                .as_object()
                .is_some_and(|obj| obj.iter().any(|(k, v)| !member(v, &report[k])))
        {
            return Some("脉位、手法或读法不合");
        }
    }
    None
}

fn visible(case: &Value) -> Result<(Vec<Value>, Value, Value, bool)> {
    let keys = case
        .as_object()
        .context("须给规范词列表或本次决定与原记录")?;
    if keys.len() == 1 && keys.contains_key("facts") {
        let mut rows = Vec::new();
        for (j, fact) in case["facts"]
            .as_array()
            .context("须给规范词列表")?
            .iter()
            .enumerate()
        {
            let word = fact.as_str().context("每项须为一个非空规范词或有号项")?;
            let term = word.strip_prefix('!').unwrap_or(word);
            ensure!(
                word == word.trim() && !term.trim().is_empty() && !term.contains('!'),
                "每项须为一个非空规范词或有号项"
            );
            rows.push(json!({"id":format!("e{}",j+1),"fact":fact}));
        }
        return Ok((rows, json!([]), json!([]), false));
    }
    ensure!(
        keys.len() == 2 && keys.contains_key("decision") && keys.contains_key("records"),
        "须给规范词列表或本次决定与原记录"
    );
    let row = records::collect(case)?;
    let rows = row["records"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|r| !row["by_record"][r["id"].as_str().unwrap()][0].is_null())
        .cloned()
        .collect();
    Ok((rows, row["excluded"].clone(), row["disputes"].clone(), true))
}

/// 仅把查到唯一原义且来源一致的记录交给原表。其他可见词仍可按各题的读法复查。
pub fn read(lib: &Library, case: &Value) -> Result<Value> {
    let cfg = config::json("chart.json")?;
    let table = Table::build(lib, cfg)?;
    let (rows, mut excluded, disputes, full) = visible(case)?;
    let levels = cfg["levels"].as_object().context("缺分层")?;
    let mut usable = BTreeSet::new();
    let mut external = Vec::new();
    let external_fields = &config::json("records.json")?["external"];
    let mut unresolved = Vec::new();
    let mut proposed = Vec::new();
    for r in &rows {
        let id = &r["id"];
        let f = r["fact"].as_str().unwrap();
        let tag = f.strip_prefix('!').unwrap_or(f).starts_with('#');
        if !full {
            usable.insert(id.as_str().unwrap());
        } else if external_fields.get(r["kind"].as_str().unwrap()).is_some()
            && !tag
            && r.get("atom").is_none()
        {
            external.push(json!({"id":id,"kind":r["kind"],"fact":f}));
            usable.insert(id.as_str().unwrap());
            continue;
        } else if !levels.values().any(|v| member(v, &r["kind"])) {
            excluded
                .as_array_mut()
                .unwrap()
                .push(json!({"id":id,"reason":"不属可采当诊或病史"}));
            continue;
        }
        let hits = table.choices(f);
        let specified = r.get("atom");
        let reason = if hits.is_empty() {
            if specified.is_none() && !tag {
                usable.insert(id.as_str().unwrap());
            }
            Some("未接到判读表")
        } else if specified.is_some_and(|s| s.as_i64().is_none_or(|n| !hits.contains(&n))) {
            Some("原词与所标有号项不合")
        } else if hits.len() > 1 && specified.is_none() {
            Some("同词多号，须指明原义")
        } else {
            let n = specified.and_then(Value::as_i64).unwrap_or(hits[0]);
            let issue = if !table.menu.contains(&n) {
                Some("不属可采当诊或病史")
            } else if full {
                origin(cfg, n, &table.entries[&n], r)
            } else {
                None
            };
            if issue.is_none() {
                proposed.push((n, r));
            }
            issue
        };
        if let Some(reason) = reason {
            unresolved.push(json!({"id":id,"fact":f,"candidates":hits,"reason":reason}));
        }
    }
    let mut matches = Vec::new();
    let mut ids = BTreeSet::new();
    for &(n, r) in &proposed {
        if full
            && proposed
                .iter()
                .any(|(m, s)| *m == -n && !records::same_position(r, s))
        {
            unresolved.push(
                json!({"id":r["id"],"fact":r["fact"],"candidates":[n],"reason":"同号异议未对齐"}),
            );
            continue;
        }
        let e = &table.entries[&n];
        usable.insert(r["id"].as_str().unwrap());
        ids.insert(n);
        matches.push(json!({"id":r["id"],"fact":r["fact"],"atom":n,"signature":e.signature,
                           "level":e.level,"ref":e.reference,"basis":e.basis,"source":lib.item(e.reference)?}));
    }
    let mut by_fact = Map::new();
    for r in rows
        .iter()
        .filter(|r| usable.contains(r["id"].as_str().unwrap()))
    {
        by_fact
            .entry(r["fact"].as_str().unwrap())
            .or_insert_with(|| json!([]))
            .as_array_mut()
            .unwrap()
            .push(r["id"].clone());
    }
    Ok(
        json!({"external":external, "facts":by_fact.keys().collect::<Vec<_>>(),"observations":ids,"menu":table.menu,
        "by_fact":by_fact,"matches":matches,"unresolved":unresolved,"excluded":excluded,"disputes":disputes}),
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn word_and_number() -> Result<()> {
        let lib = Library::load(config::root())?;
        let case = json!({"facts":["自利","不渴","脉浮","恶风","湿蕴","呕吐","太阳病"]});
        let chart = read(&lib, &case)?;
        assert_eq!(chart["facts"], case["facts"]);
        assert_eq!(chart["observations"], json!([-6434, 3289, 38743]));
        assert_eq!(chart["menu"].as_array().unwrap().len(), 404);
        assert_eq!(
            read(&lib, &json!({"facts":["#57338","!#721","发热"]}))?["observations"],
            json!([-721, 34120, 57338])
        );
        let c = json!({"decision":{"patient":"P","course":"C","episode":"A","visit":"V",
            "phase":"初诊","at":1,"reveal":["病类"]},"records":[
            {"patient":"P","course":"C","episode":"A","visit":"V","phase":"初诊","occurred":1,"known":1,
             "event":"x","id":"x","source":"医者","kind":"病类","raw":"太阳病","fact":"太阳病"},
            {"patient":"P","course":"C","episode":"A","visit":"V","phase":"初诊","occurred":1,"known":1,
             "event":"y","id":"y","source":"医者","kind":"切","raw":"寸脉浮","fact":"寸脉浮",
             "pulse":{"report":"a","mode":"分项","side":"左","pressure":"举","site":"关"}}
        ]});
        let row = read(&lib, &c)?;
        assert_eq!(row["external"][0]["fact"], "太阳病");
        assert_eq!(row["facts"], json!(["太阳病"]));
        assert_eq!(row["observations"], json!([]));
        Ok(())
    }
}
