//! 文献分项在这里按制本、药位与同条语境组装。保留每一个来源的律号和原句区间。
use super::{fields, list, review, text};
use anyhow::{Context, Result, ensure};
use flate2::read::GzDecoder;
use serde_json::{Value, json};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::fs::{self, File};
use std::io::Read;
use std::path::Path;

fn evidence<'a>(v: &Value, rules: &'a Value) -> &'a str {
    if positive(list(&v["conditions"]), rules) {
        return text(&rules["labels"]["local_positive"]);
    }
    if list(&v["conditions"]).iter().any(|a| {
        a["local"] == true
            && a["layer"] == rules["main_layer"]
            && a["strength"] == rules["statement"]
    }) {
        return text(&rules["labels"]["local_statement"]);
    }
    if list(&v["heading"])
        .iter()
        .chain(list(&v["post"]))
        .any(|a| a["predicate"] == rules["predicates"]["indication"])
    {
        return text(&rules["labels"]["indicated"]);
    }
    if !list(&v["conditions"]).is_empty() {
        return text(&rules["labels"]["name_only"]);
    }
    if !list(&v["nearby"]).is_empty()
        || list(&v["adjacent"])
            .iter()
            .any(|a| a["relation"] == rules["indication"])
    {
        return text(&rules["labels"]["related"]);
    }
    text(&rules["labels"]["unresolved"])
}

fn positive(a: &[Value], rules: &Value) -> bool {
    a.iter().any(|x| {
        x["local"] == true
            && x["layer"] == rules["main_layer"]
            && list(&rules["positive"]).contains(&x["strength"])
            && !list(&x["laws"]).is_empty()
    })
}

fn gaps(v: &Value, rules: &Value) -> Vec<String> {
    let mut out = Vec::new();
    if !positive(list(&v["conditions"]), rules) {
        out.push(text(&rules["labels"]["gap_direct"]).into());
    }
    if !list(&v["same_name"]).is_empty() {
        out.push(text(&rules["labels"]["gap_names"]).into());
    }
    let missing: Vec<_> = list(&v["slots"])
        .iter()
        .filter(|s| s["quantity"].is_null())
        .map(|s| s["position"].to_string())
        .collect();
    if !missing.is_empty() {
        out.push(format!(
            "{}{}",
            text(&rules["labels"]["gap_amount"]),
            missing.join("、")
        ));
    }
    if list(&v["post"]).is_empty() {
        out.push(text(&rules["labels"]["gap_post"]).into());
    }
    if list(&v["post"]).iter().any(|a| list(&a["laws"]).is_empty()) {
        out.push(text(&rules["labels"]["gap_rules"]).into());
    }
    if !list(&v["adjacent"]).is_empty() {
        out.push(text(&rules["labels"]["gap_adjacent"]).into());
    }
    let address = format!("{}/{}", text(&v["book"]), v["line"]);
    if let Some(note) = rules["notes"][address].as_str() {
        out.push(note.to_owned());
    }
    out
}

fn loc(k: &str) -> &str {
    k.split('@').next().unwrap_or_default()
}

struct Source {
    data: Value,
    active: HashSet<u64>,
    mask: u64,
    branch: String,
    rules: &'static Value,
}
impl Source {
    fn formula(&self, k: &str) -> &Value {
        let d = &self.data;
        d["parameters"][k]
            .get(&self.branch)
            .unwrap_or_else(|| &d["formulae"][d["citations"][k]["formula"].to_string()])
    }
    fn active_source(&self, k: &str, j: &Value) -> bool {
        j.as_u64().is_some_and(|id| self.active.contains(&id))
            && self.data["laws"][j.to_string()][3][k]
                .as_u64()
                .unwrap_or_default()
                & self.mask
                != 0
    }

    fn part(&self, k: &str) -> Result<Value> {
        let d = &self.data;
        let mut a = d["items"][k].clone();
        ensure!(a["id"] == k, "缺分项 {k}");
        let cite = &d["citations"][k];
        let f = self.formula(k);
        let mut laws = Vec::new();
        for j in list(&cite["laws"]) {
            if self.active_source(k, j) {
                let row = &d["laws"][j.to_string()];
                laws.push(json!({"id":j,"body":row[0],"head":row[1],"kind":row[2]}));
            }
        }
        for field in ["strength", "predicate", "frame", "when", "unless", "args"] {
            a[field] = f[field].clone();
        }
        for field in ["formula", "use", "limit"] {
            if let Some(x) = cite.get(field) {
                a[field] = x.clone();
            }
        }
        a["source"] = json!(loc(k));
        a["timing"] = f["time"].clone();
        a["laws"] = Value::Array(laws);
        if let Some(r) = d["parameters"].get(k) {
            a["reading"] = r.clone();
        }
        let raw = text(&d["locations"][loc(k)]["text"]);
        let start = a["start"].as_u64().context("引文起点")? as usize;
        let end = a["end"].as_u64().context("引文终点")? as usize;
        ensure!(
            start <= end
                && raw
                    .chars()
                    .skip(start)
                    .take(end - start)
                    .eq(text(&a["quote"]).chars()),
            "引文不符 {k}"
        );
        Ok(a)
    }

    fn slots(&self, i: usize, rec: &Value) -> Result<Vec<Value>> {
        let d = &self.data;
        let rules = self.rules;
        let ids: Vec<&str> = list(&rec["clauses"]).iter().map(text).collect();
        let index = list(&d["slots"][i]);
        let owned: HashSet<&str> = index.iter().flat_map(list).map(text).collect();
        let mut slots = Vec::new();
        ensure!(index.len() == list(&rec["members"]).len(), "药位长度 {i}");
        for (j, group) in index.iter().enumerate() {
            let pos = j + 1;
            let roots: Vec<_> = list(group)
                .iter()
                .map(text)
                .filter(|k| list(&rules["roots"]).contains(&d["citations"][k]["role"]))
                .collect();
            ensure!(roots.len() == 1, "药位主体 {i}/{pos}");
            let root = roots[0];
            let arg = &self.formula(root)["args"];
            let material = text(&arg["material"]);
            let role = arg
                .get("role")
                .and_then(Value::as_str)
                .unwrap_or(text(&rules["member"]));
            let subject = format!(
                "{}{}{}",
                text(&rec["name"]),
                text(&rules["process_join"]),
                material
            );
            let mut refs = Vec::new();
            let mut process_refs = Vec::new();
            let mut process = Vec::new();
            let mut quantity = Value::Null;
            let mut proportions = Vec::new();
            let mut subsidiary = Vec::new();
            for &k in &ids {
                if owned.contains(k) && !list(group).iter().any(|v| v == k) {
                    continue;
                }
                let f = self.formula(k);
                let a = &f["args"];
                let item = &d["items"][k];
                if !owned.contains(k) {
                    if f["relation"] != rules["process"]
                        || f["subject"][1] != subject
                        || item["subject"] != subject
                    {
                        continue;
                    }
                    let source = &d["items"][root];
                    ensure!(
                        f["recipe"] == i
                            && loc(k) == loc(root)
                            && source["start"].as_u64() <= item["start"].as_u64()
                            && item["end"].as_u64() <= source["end"].as_u64()
                            && f["time"].is_null()
                            && rules["process_modes"].get(text(&f["mode"])).is_some(),
                        "处理归位 {k}"
                    );
                    process_refs.push(k);
                    let kind = &rules["process_modes"][text(&f["mode"])];
                    process.push(json!([kind, item["object"]]));
                } else {
                    ensure!(f["recipe"] == i && a["position"] == pos, "药位错接 {k}");
                    if a["material"] != material {
                        subsidiary
                            .push(json!({"ref":k,"args":a,"when":f["when"],"unless":f["unless"]}));
                    } else if list(&rules["amounts"]).contains(&f["relation"])
                        && list(&d["citations"][k]["laws"])
                            .iter()
                            .any(|j| self.active_source(k, j))
                    {
                        let q = &a["quantity"];
                        if q["op"] == "equal_parts" {
                            proportions.push("equal_parts");
                        } else {
                            ensure!(quantity.is_null(), "药位出现多组绝对量 {k}");
                            quantity = if matches!(text(&q["op"]), "unspecified" | "unbounded") {
                                json!({"unquantified":q["expression"]})
                            } else {
                                q.clone()
                            };
                        }
                    }
                    if let Some(src) = d["process"].get(k) {
                        ensure!(item["object"] == src["value"], "药位限定 {k}");
                        process_refs.push(k);
                        process.push(json!([src["kind"], item["object"]]));
                    }
                }
                refs.push(k);
            }
            if quantity.is_null() && !proportions.is_empty() {
                quantity = json!({"proportion":"equal_parts"});
            }
            slots.push(json!({"position":pos,"material":material,"role":role,"raw":rec["members"][j],
                "quantity":quantity,"process":process,"proportions":proportions,"subsidiary":subsidiary,
                "root":root,"refs":refs,"process_refs":process_refs}));
        }
        Ok(slots)
    }
}

fn clause(e: &Value) -> (u64, &str) {
    (
        e["chapter_line"].as_u64().unwrap_or_default(),
        text(&e["clause"]),
    )
}

pub(super) fn build(root: &Path, rules: &'static Value) -> Result<Vec<Value>> {
    let mut bytes = Vec::new();
    GzDecoder::new(File::open(crate::config::file("versions.json.gz"))?).read_to_end(&mut bytes)?;
    let data: Value = serde_json::from_slice(&bytes)?;
    drop(bytes);
    let profile = &data["profiles"][text(&rules["profile"])];
    let active = list(&profile["active"])
        .iter()
        .filter_map(Value::as_u64)
        .collect();
    let mask = profile["mask"].as_u64().context("读法编号")?;
    let branch = profile["branch"].as_str().context("读法分支")?.to_owned();
    let src = Source {
        data,
        active,
        mask,
        branch,
        rules,
    };
    let d = &src.data;
    let locations = &d["locations"];
    let mut books = HashMap::new();
    for (book, relative) in rules["books"].as_object().context("缺底本表")? {
        let path = relative.as_str().context("底本路径")?;
        ensure!(
            Path::new(path)
                .components()
                .all(|c| matches!(c, std::path::Component::Normal(_))),
            "底本须用仓库相对路径"
        );
        books.insert(book.as_str(), fs::read_to_string(root.join(path))?);
    }
    let lines: HashMap<_, Vec<_>> = books
        .iter()
        .map(|(&b, s)| (b, s.lines().collect()))
        .collect();
    let mut selectors = HashMap::new();
    for (id, atom) in d["atoms"].as_object().context("原子目录")? {
        if atom[0] == "formulation" {
            selectors.insert(
                atom[1].as_u64().context("制本号")? as usize,
                id.parse::<u64>()?,
            );
        }
    }
    let mut named: HashMap<(&str, &str), Vec<&str>> = HashMap::new();
    let mut by_clause: HashMap<_, Vec<&Value>> = HashMap::new();
    for (l, e) in locations.as_object().context("分项位置")? {
        let book = l.get(..2).context("分书")?;
        let corpus = lines.get(book).context("未指定分书底本")?;
        let line = e["line"].as_u64().context("底本行")? as usize;
        ensure!(
            line > 0 && corpus.get(line - 1) == Some(&text(&e["text"])),
            "底本行不符 {l}"
        );
        if !text(&e["clause"]).is_empty() {
            by_clause.entry((book, clause(e))).or_default().push(e);
        }
        for k in list(&e["items"]).iter().map(text) {
            let f = src.formula(k);
            if f["predicate"] == rules["predicates"]["conditions"] {
                named
                    .entry((book, text(&f["object"][1])))
                    .or_default()
                    .push(k);
            }
        }
    }
    let mut rows = Vec::new();
    let mut groups: HashMap<&str, Vec<Value>> = HashMap::new();
    let mut used = HashSet::new();
    for (i, rec) in list(&d["recipes"]).iter().enumerate() {
        let lines = &rec["occurrences"][0]["locations"];
        let title_key = text(&lines[0]);
        let title = &locations[title_key];
        let book = title_key.get(..2).context("方文分书")?;
        let line = locations[text(&lines[1])]["line"]
            .as_u64()
            .context("药列行")? as usize;
        let key = (book, line);
        let address = format!("{book}/{line}");
        ensure!(used.insert(key), "重复药列 {book}{line}");
        let slots = src.slots(i, rec)?;
        let mut names = slots
            .iter()
            .map(|s| text(&src.formula(text(&s["root"]))["args"]["prescription"]));
        let name = names.next().context("缺方名")?;
        ensure!(names.all(|x| x == name), "药位异名 {i}");
        groups
            .entry(name)
            .or_default()
            .push(json!({"book":book,"line":line,"id":i,"title":rec["name"]}));
        let owned: HashSet<_> = slots
            .iter()
            .flat_map(|s| list(&s["refs"]))
            .map(text)
            .collect();
        let mut heading = Vec::new();
        let mut post = Vec::new();
        let mut ingredients = Vec::new();
        for k in list(&rec["clauses"]).iter().map(text) {
            let part = src.part(k)?;
            if owned.contains(k) {
                ingredients.push(part);
            } else if loc(k) == title_key {
                heading.push(part);
            } else {
                post.push(part);
            }
        }
        ensure!(owned.len() == ingredients.len(), "药位分项覆盖 {i}");
        let mut adjacent = Vec::new();
        for l in list(lines).iter().map(text) {
            for k in list(&locations[l]["items"]) {
                if !list(&rec["clauses"]).contains(k) {
                    adjacent.push(src.part(text(k))?);
                }
            }
        }
        let mut conditions = Vec::new();
        for &k in named.get(&(book, name)).into_iter().flatten() {
            let mut a = src.part(k)?;
            let local =
                !text(&title["clause"]).is_empty() && clause(title) == clause(&locations[loc(k)]);
            a["local"] = json!(local);
            a["link"] = rules["links"][&address].get(k).cloned().unwrap_or_else(|| {
                json!(if local {
                    text(&rules["labels"]["same_clause"])
                } else {
                    text(&rules["labels"]["same_book"])
                })
            });
            conditions.push(a);
        }
        let context = list(&rules["contexts"][&address])
            .iter()
            .map(|k| src.part(text(k)))
            .collect::<Result<Vec<_>>>()?;
        let mut nearby = Vec::new();
        if !positive(&conditions, rules) {
            for e in by_clause.get(&(book, clause(title))).into_iter().flatten() {
                if e["line"].as_u64() >= title["line"].as_u64() {
                    continue;
                }
                for k in list(&e["items"]).iter().map(text) {
                    if context.iter().chain(&conditions).any(|a| a["id"] == k) {
                        continue;
                    }
                    let a = &d["items"][k];
                    if a["layer"] == rules["main_layer"]
                        && (list(&rules["predicates"]["near"])
                            .contains(&src.formula(k)["predicate"])
                            || a["object"] == name
                            || list(&rules["near_relations"]).contains(&a["relation"]))
                    {
                        nearby.push(src.part(k)?);
                    }
                }
            }
        }
        let selector = *selectors.get(&i).context("缺少制本选择原子")?;
        let mut atom_ids = BTreeSet::from([selector]);
        let mut sources = json!({});
        let mut add_source = |l: &str| -> Result<()> {
            ensure!(
                l.starts_with(book) && locations.get(l).is_some(),
                "来源分书不合 {l}"
            );
            if sources.get(l).is_none() {
                sources[l] = fields(
                    &locations[l],
                    &[
                        "key", "book", "chapter", "clause", "line", "text", "readings",
                    ],
                );
            }
            Ok(())
        };
        for l in list(lines) {
            add_source(text(l))?;
        }
        for a in [
            &heading,
            &post,
            &ingredients,
            &adjacent,
            &conditions,
            &context,
            &nearby,
        ]
        .into_iter()
        .flatten()
        {
            add_source(text(&a["source"]))?;
            for law in list(&a["laws"]) {
                for t in list(&law["body"]).iter().chain([&law["head"]]) {
                    let id = t.as_i64().context("有号原子")?.unsigned_abs();
                    if id != 0 {
                        atom_ids.insert(id);
                    }
                }
            }
        }
        let mut atoms = json!({});
        for j in atom_ids {
            let k = j.to_string();
            atoms[&k] = d["atoms"].get(&k).context("缺少原子")?.clone();
        }
        let ratios = review::ratios(&slots, rules)?;
        let mut v = json!({"id":i,"book":book,"line":line,"name":name,"title":rec["name"],"locations":lines,"selector":selector});
        for (k, a) in [
            ("slots", slots),
            ("heading", heading),
            ("post", post),
            ("ingredients", ingredients),
            ("adjacent", adjacent),
            ("nearby", nearby),
            ("conditions", conditions),
            ("context", context),
        ] {
            v[k] = Value::Array(a);
        }
        v["sources"] = sources;
        v["atoms"] = atoms;
        v["ratios"] = ratios;
        rows.push(v);
    }
    ensure!(
        !rows.is_empty() && rows.len() == selectors.len() && rows.len() == list(&d["slots"]).len(),
        "制本或药位范围不全"
    );
    for v in &mut rows {
        v["same_name"] = Value::Array(
            groups[text(&v["name"])]
                .iter()
                .filter(|a| a["id"] != v["id"])
                .cloned()
                .collect(),
        );
        v["evidence"] = json!(evidence(v, rules));
        v["gaps"] = json!(gaps(v, rules));
    }
    Ok(rows)
}
