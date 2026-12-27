use super::{pick, reading};
use crate::{display, scheme, value::*};
use anyhow::Result;
use serde_json::{Value, json};

fn forms(out: &Value) -> Result<Value> {
    let mut versions = json!({});
    for (key, r) in obj(&out["plans"]["versions"])? {
        let mut a = json!({"方":r["name"],"判定":r["status"],"原列":array(&r["reference"]["slots"])?.iter()
            .map(|s|&s["raw"]).collect::<Vec<_>>(),"依据":r["sources"]});
        for (field, title) in [("pending", "须核"), ("blocks", "受阻")] {
            if !array(&r[field])?.is_empty() {
                a[title] = r[field].clone();
            }
        }
        if obj(&r["review"])?
            .values()
            .any(|s| s.as_array().is_some_and(|u| !u.is_empty()))
        {
            a["审查"] = r["review"].clone();
        }
        let x = &r["adjustment"];
        if x["supported"] == true {
            a["方后"] = json!({"已触发":x["matched"],"尚待判定":x["pending"],"按已给条件的药位":r["ingredients"],
                "未定":x["unresolved"],"全列已定":x["complete"]});
        }
        versions[key] = a;
    }
    Ok(versions)
}

fn mixture(s: &Value, limit: usize) -> Result<Value> {
    let f = &s["answer"]["common"];
    let mut v = json!({"全部可行数":f["all_count"],"极小组数":f["count"],"最少药位":f["size"],"最短组数":f["shortest_count"]});
    if let Some(a) = f["minimal"].as_array().filter(|list| list.len() <= limit) {
        v["极小组"] = json!(a);
    }
    if !f["one"].is_null() {
        v["一组"] = f.get("at").unwrap_or(&f["one"]).clone();
        v["分工"] = s["support"].clone();
        for term in list(&v["一组"])?
            .into_iter()
            .map(str::to_owned)
            .collect::<Vec<_>>()
        {
            v["药性"][&term] = pick(
                &s["members"][&term],
                &[
                    "key",
                    "line",
                    "flavour",
                    "nature",
                    "toxicity",
                    "amount",
                    "preparation",
                ],
            );
            if let Some(alts) = s.get("assumed") {
                for (goal, rows) in obj(alts)? {
                    if let Some(basis) = rows.get(&term) {
                        v["比附依据"][goal][&term] = basis.clone();
                    }
                }
            }
        }
    }
    Ok(v)
}

pub fn brief(out: &Value) -> Result<Value> {
    let cfg = reading()?;
    let mut result = json!({"本次给证":out["record"]["facts"],"判定":out["status"]});
    if let Some(x) = out.get("conflicts") {
        result["肯否相抵"] = x.clone();
    }
    if let Some(x) = out.get("application") {
        result["逐诊"] = display::brief(x)?;
    }
    if let Some(x) = out.get("library") {
        result["有号相抵"] = x["result"]["base"]["reasons"].clone();
    }
    if let Some(post) = out.get("transition") {
        result["复察"] = pick(
            &post["result"],
            &["supported", "robust", "possible", "status"],
        );
        result["从前诊取得"] = post["from_first"].clone();
    }
    let Some(lab) = out.get("reasoning") else {
        return Ok(result);
    };
    let g = &lab["library"]["result"];
    let mut derived = Object::new();
    for (kind, items) in obj(&g["derived"])? {
        let mut rows = vec![];
        for id in array(items)? {
            if let Some(n) = id.as_i64() {
                rows.push(json!([n, g["atoms"][n.abs().to_string()]]));
            }
        }
        derived.insert(kind.clone(), json!(rows));
    }
    if !derived.is_empty() {
        result["原律推得"] = derived.into();
    }
    let add = &lab["transfer"]["added"];
    if !array(add)?.is_empty() {
        result["同条转用"] = add.clone();
    }
    if let Some(x) = lab.get("application") {
        let group = string(&scheme::data()?["joint"])?;
        for (id, r) in obj(&x["readings"])? {
            let v = &r["views"][group];
            if v["status"] == "相抵" {
                result["分读"][id] = pick(&v["conflict"], &["kind", "core"]);
                continue;
            }
            let mut actual = vec![];
            for (k, rule) in obj(&r["scheme"]["rules"])? {
                if v["proof"].get(k).is_some()
                    && list(&cfg["kinds"])?.contains(&string(&rule["kind"])?)
                {
                    actual.push(json!([k, rule["kind"], rule["title"]]));
                }
            }
            if !actual.is_empty() {
                result["分读"][id] = json!(actual);
            }
        }
    }
    for (topic, panels) in obj(&lab["schools"])? {
        if let Some(p) = array(panels)?.first()
            && p["answer"]["joint"]["derived"]["fired"]
                .as_object()
                .is_some_and(|o| !o.is_empty())
        {
            result["分家推导"][topic] = p["answer"]["joint"]["derived"].clone();
        }
    }
    let herbs = &out["ingredients"]["solutions"];
    if let Some(r) = herbs.get("inspection") {
        result["指定药组"] = r.clone();
    }
    if let Some(p) = out.get("proposal") {
        result["审方"] = pick(
            p,
            &[
                "status",
                "members",
                "unmet",
                "conflicts",
                "duplicates",
                "subjects",
                "pairs",
            ],
        );
        result["审方"]["改列"] = pick(&p["repair"]["answer"], &["count", "minimum", "one"]);
    }
    let mut used = Set::new();
    let mut chain = vec![];
    for r in array(&herbs["evidence"]["derivations"])? {
        used.extend(strings(&r["assumptions"])?);
        chain.push(json!([r["kind"], r["title"], r["sources"]]));
    }
    if !chain.is_empty() {
        result["治则推导"] = json!(chain);
    }
    if !used.is_empty() {
        result["转用条件"] = json!(used);
    }
    result["制本"] = forms(out)?;
    if let Some(x) = out.get("scope") {
        let mut scopes = json!({});
        for (key, row) in obj(&x["selection"]["by_world"])? {
            scopes[key] = pick(row, &["all_count", "count", "size", "one"]);
        }
        result["补证比较"] = json!({"各支":scopes,"相抵":x["conflicts"],
            "共用":pick(&x["selection"]["common"],&["all_count","count","size","one"]),
            "旧组分类":x["initial_classes"]["answer"]["classes"],
            "原组":x["initial_classes"]["query"]["forms"]});
    }
    if let Some(ex) = out.get("extrapolation") {
        result["方向对照"] = json!({"假设":ex["direction"]["assumption"],"判定":ex["status"],
             "来源数":array(&ex["direction"]["terms"])?.len(),"候选域":ex["legal"]["common"]["all_count"],
             "最接近所估方向":ex["optimum"]["best"]});
    }
    if !array(&out["plans"]["unlocated"])?.is_empty() {
        result["未定制本"] = out["plans"]["unlocated"].clone();
    }
    let mix = &out["plans"]["combination"];
    if !mix.is_null() {
        let answer = &mix["answer"];
        result["同诊合方试算"] = json!({"前提":mix["assumption"],"判定":answer["selection"]["status"],"闭路":answer["cycles"],
            "候选":array(&answer["choices"])?.iter().map(|r|json!({"制本":r["selected"],"保比":r["blend"]["status"],
            "共用量":r["blend"]["components"],"缺项":r["blend"]["gaps"]})).collect::<Vec<_>>()});
    }
    if let Some(branch) = out["branches"].get("modification") {
        result["条件加减"] = pick(
            &branch["answer"],
            &["明给触发", "补全均触发", "各解共有", "后诊明给触发"],
        );
    }
    if let Some(v) = out["branches"].get("combination") {
        result["按治法加组"] = json!({"单支":v["one"]["共同方案号"],"合取":v["together"]["共同方案号"],"方案":v["together"]["方案"]});
    }
    let limit = number(&cfg["display"]["groups"])?;
    result["组药"] = json!({"判定":herbs["status"],"要求":obj(&herbs["admissible"])?.keys().collect::<Vec<_>>()});
    for (section, key) in [("exact", "按原据"), ("relaxed", "近性试组")] {
        if let Some(x) = herbs.get(section) {
            result["组药"][key] = mixture(x, limit)?;
            let near = &out["ingredients"]["changes"][section]["versions"];
            if near.is_object() {
                result["组药"][key]["原列最少增删"] = json!({"数":near["minimum"],"制本数":array(&near["versions"])?.len(),"一例":near["versions"][0]});
            }
        }
    }
    let evidence = &herbs["evidence"];
    if !obj(&evidence["conditions_pending"])?.is_empty() {
        result["组药"]["所需制法"] = evidence["conditions_pending"].clone();
    }
    if !array(&evidence["notes"])?.is_empty() {
        result["组药"]["原词限制"] = evidence["notes"].clone();
    }
    if !array(&evidence["unlinked"])?.is_empty() {
        result["组药"]["未作药位要求"] = evidence["unlinked"].clone();
    }
    if !obj(&herbs["excluded"])?.is_empty() {
        result["组药"]["排除项数"] = obj(&herbs["excluded"])?
            .values()
            .map(|v| v.as_object().map_or(0, |x| x.len()))
            .sum::<usize>()
            .into();
    }
    let compare = &out["comparisons"];
    let answers = &compare["recover"]["answers"];
    for (key, label) in [
        ("method", "共同治法词"),
        ("formula", "共同方名"),
        ("members", "共同药名"),
    ] {
        if answers[key]["common"]
            .as_array()
            .is_some_and(|s| !s.is_empty())
        {
            result["整案对读"][label] = answers[key]["common"].clone();
        }
    }
    let profile = &out["profiles"];
    if !profile["formulation"].is_null() {
        let extract = |r: &Value| pick(&r["answer"]["common"], &["count", "size", "one"]);
        result["近案保性味"] = json!({"前提":profile["assumption"],"要求":profile["common"],
            "各案已用":extract(&profile["shared"]),"任一案已用":extract(&profile["observed"]),
            "按本草选":extract(&profile["formulation"]["exact"])});
    }
    let mut used = vec![];
    for row in array(&out["adaptation"]["items"])? {
        if row["near"] != true {
            continue;
        }
        let mut r = pick(
            row,
            &[
                "id",
                "formula",
                "treatment",
                "matched",
                "missing",
                "extra",
                "status",
                "score",
                "review",
                "basis",
            ],
        );
        if let Some(x) = row.get("revision") {
            r["改列"] = pick(x, &["minimum", "count", "one"]);
        }
        used.push(r);
    }
    if !used.is_empty() {
        result["近案加减"] = json!({"前提":out["adaptation"]["condition"],"候选":used});
    }
    let mut supplements = vec![];
    for (topic, group) in obj(&lab["conditions"])? {
        for r in array(&group["routes"])? {
            let n = array(&r["missing"])?.len();
            let m = array(&r["needs"])?.len();
            if n != 0
                && m > n
                && array(&r["opposed"])?.is_empty()
                && array(&r["blocked"])?.is_empty()
            {
                supplements.push((
                    n,
                    m - n,
                    json!({"来源":topic,"分项":r["id"],"方":r["name"],"未给":r["missing"]}),
                ));
            }
        }
    }
    supplements.sort_by_key(|(lack, have, _)| (*lack, std::cmp::Reverse(*have)));
    if !supplements.is_empty() {
        result["补核原方证"] = json!(
            supplements
                .into_iter()
                .take(number(&cfg["display"]["near"])?)
                .map(|(_, _, r)| r)
                .collect::<Vec<_>>()
        );
    }
    let textbook = &compare["textbook"];
    for (field, k) in [("full", "教材同列"), ("near", "教材近案")] {
        if !array(&textbook[field])?.is_empty() {
            let list = array(&textbook[field])?
                .iter()
                .take(number(&cfg["display"]["examples"])?)
                .map(|r| {
                    pick(
                        r,
                        &[
                            "id",
                            "matched",
                            "missing",
                            "extra",
                            "formula",
                            "treatment",
                            "members",
                            "kind",
                        ],
                    )
                })
                .collect::<Vec<_>>();
            result[k] = json!({"总数":array(&textbook[field])?.len(),"列示":list});
        }
    }
    for k in ["近案", "另收审方案"] {
        let old = &out["comparisons"]["analogy"][k];
        if let Some(history) = old.as_array().filter(|v| !v.is_empty()) {
            result[k] = json!(
                history
                    .iter()
                    .map(|r| pick(r, &["案号", "同证", "原选", "本诊未给"]))
                    .take(number(&cfg["display"]["examples"])?)
                    .collect::<Vec<_>>()
            );
        }
    }
    Ok(result)
}
