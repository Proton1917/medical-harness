//! 同一次决定共用一份可见病历。病机、治法、方义、药组与原方各自保留推导入口。
use crate::assembly;
use crate::{
    Solver, analogy, chart, config, distance, engine, ids, mapping, materia::synthesis,
    modification, recover, routes, scheme, schools, textbook, value::*,
};
use anyhow::{Result, ensure};
use serde::Deserialize;
use serde_json::{Value, json};
mod adaptation;
mod proposal;
mod report;
mod scope;
mod selection;
mod summary;
pub use report::text;
pub use summary::brief;

fn pick(data: &Value, fields: &[&str]) -> Value {
    Value::Object(
        fields
            .iter()
            .filter_map(|&k| data.get(k).map(|v| (k.into(), v.clone())))
            .collect(),
    )
}
fn reading() -> Result<&'static Value> {
    config::json("patient.json")
}

fn local_input(case: &Value, visible: &Set, first: &str) -> Result<Value> {
    let scope = &config::json("inputs.json")?[first];
    let mut q = pick(
        case,
        &[
            "options",
            "compare",
            "trace",
            "supplement",
            "menu",
            "together",
            "review",
        ],
    );
    q["facts"] = json!(
        visible
            .iter()
            .filter(|s| scope.get(atom(s)).is_some())
            .collect::<Vec<_>>()
    );
    Ok(q)
}

/// 各分家的有号词只在本人本诊求闭包。给证中未识别的词不能自动成为某家的诊断。
fn perspectives(visible: &Set) -> Result<Value> {
    let table = config::json("schools.json")?;
    let mut out = json!({});
    for (name, rules) in obj(&table["topics"])? {
        let mut terms = Set::new();
        let mut conclusions = Set::new();
        for r in array(rules)? {
            for s in list(&r["needs"])? {
                terms.insert(s.trim_start_matches('-').into());
            }
            for s in list(&r["gives"])? {
                conclusions.insert(s.trim_start_matches('-').to_string());
            }
        }
        let given = visible
            .iter()
            .filter(|s| terms.contains(atom(s)))
            .map(|x| {
                if x.starts_with('!') {
                    format!("-{}", atom(x))
                } else {
                    x.clone()
                }
            })
            .collect::<Set>();
        if given.is_empty() {
            continue;
        }
        let mut active = given.clone();
        loop {
            let before = active.len();
            for r in array(rules)? {
                if r["bridge"] == "" && strings(&r["needs"])?.is_subset(&active) {
                    active.extend(strings(&r["gives"])?);
                }
            }
            if before == active.len() {
                break;
            }
        }
        let questions: Vec<_> = conclusions
            .into_iter()
            .filter(|s| active.contains(s) || active.contains(&format!("-{s}")))
            .collect();
        if questions.is_empty() {
            continue;
        }
        let mut panels = vec![];
        let limit = number(&table["max_ask"])?;
        ensure!(limit > 0, "问项上限为零");
        for chunk in questions.chunks(limit) {
            let request = json!({"topic":name,"given":given,"ask":chunk});
            panels.push(json!({"query":request,"answer":schools::query(&request)?}));
        }
        out[name] = panels.into();
    }
    Ok(out)
}

fn variants(s: &Solver, facts: &Set, cfg: &Value) -> Result<Value> {
    let mut out = json!({});
    let aux = &cfg["conditions"];
    if !strings(&aux["trigger"])?.is_disjoint(facts) {
        let keys = config::json("modification.json")?;
        let mut allowed = strings(&keys["fields"])?;
        allowed.extend(strings(&keys["late"])?);
        allowed.extend(obj(&keys["aliases"])?.keys().cloned());
        let mut q = aux["options"].clone();
        let (mut yes, mut no) = (vec![], vec![]);
        for k in facts.iter().filter(|k| allowed.contains(atom(k))) {
            if k.starts_with('!') {
                no.push(atom(k));
            } else {
                yes.push(atom(k));
            }
        }
        q["yes"] = json!(yes);
        q["no"] = json!(no);
        out["modification"] = json!({"query":q,"answer":modification::query(&q)?});
    }
    let liquid = &cfg["liquid"];
    if !strings(&liquid["scope"])?.is_disjoint(facts) {
        let mut q = json!({});
        let heat = strings(&liquid["heat"])?;
        let seen: Vec<_> = heat.intersection(facts).collect();
        ensure!(seen.len() <= 1, "同一次诊察给出了互斥分支");
        if let Some(h) = seen.first() {
            q["heat"] = json!(h);
        }
        for (key, word) in obj(&liquid["observations"])? {
            let w = string(word)?;
            if facts.contains(w) {
                q[key] = liquid["affirm"].clone();
            } else if facts.contains(&opposite(w)) {
                q[key] = liquid["deny"].clone();
            }
        }
        let mut goals = Set::new();
        let prefix = string(&liquid["trigger"])?;
        for pair in array(&config::json("materia.composition.json")?["groups"])? {
            let g = string(&pair["goal"])?;
            if facts.contains(&format!("{prefix}{g}")) {
                goals.insert(g.into());
            }
        }
        q["goals"] = json!(goals);
        let one = s.composition()?.query(&q)?;
        q["cumulative"] = true.into();
        out["combination"] = json!({"one":one,"together":s.composition()?.query(&q)?});
    }
    Ok(out)
}

fn literature(facts: &Set, case: &Value) -> Result<Value> {
    let allowed = strings(&config::json("analogy.json")?["allowed"])?;
    let subset: Set = facts
        .iter()
        .filter(|s| allowed.contains(atom(s)))
        .cloned()
        .collect();
    let mut signs = json!({"facts":facts});
    let mut omit = case
        .get("omit")
        .map(Vec::<usize>::deserialize)
        .transpose()?
        .unwrap_or_default();
    if !omit.is_empty() {
        signs["omit"] = json!(omit);
    }
    let comparisons = analogy::query(&json!({"facts":subset}))?;
    let book = textbook::query(&signs)?;
    let reverse = recover::query(&signs)?;
    let mut intervals = json!({});
    if let Some(common) = reverse["answers"]["method"]["common"].as_array()
        && !common.is_empty()
    {
        let r = json!({"by":"method","query":common,"omit":omit});
        intervals["method"] = json!({"query":r,"answer":mapping::query(&r)?});
    }
    for item in array(&book["full"])? {
        if item["kind"] == "combined" {
            omit.push(number(&item["id"])?);
            let r = json!({"by":"formula","query":item["parts"],"omit":omit});
            omit.pop();
            intervals[item["id"].to_string()] = json!({"query":r,"answer":mapping::query(&r)?});
        }
    }
    Ok(json!({"analogy":comparisons,"textbook":book,"recover":reverse,"mapping":intervals}))
}

fn design(
    s: &Solver,
    request: &Value,
    facts: &Set,
    literature: &Value,
    cfg: &Value,
) -> Result<Value> {
    let mut query = pick(
        request,
        &[
            "assumptions",
            "exclude",
            "preparations",
            "blocks",
            "targets",
            "trials",
            "nth",
            "inspect",
            "loosen",
        ],
    );
    query["facts"] = json!(facts);
    let assumptions = &config::json("principles.json")?["default"];
    if query.get("assumptions").is_none() && cfg["inference"]["use_defaults"] == true {
        query["assumptions"] = assumptions.clone();
    }
    let direct = pick(&query, &["facts"]);
    let m = s.materia()?;
    let strict = synthesis::principles(m, &direct)?;
    let principles = synthesis::principles(m, &pick(&query, &["facts", "assumptions"]))?;
    let mut plan = synthesis::query(m, &query)?;
    let mut changes = json!({});
    for section in ["exact", "relaxed"] {
        if let Some(offer) = plan.get_mut(section) {
            let covered = &offer["answer"];
            changes[section] = json!({"versions":distance::nearest(s.versions()?,covered)?,
                "textbook":distance::from_examples(covered,&literature["textbook"]["near"])?});
        }
    }
    Ok(
        json!({"query":query,"direct":strict,"principles":principles,"solutions":plan,"changes":changes}),
    )
}

fn duplicate(facts: &Set) -> Vec<String> {
    facts
        .iter()
        .filter(|s| !s.starts_with('!') && facts.contains(&opposite(s)))
        .cloned()
        .collect()
}

pub fn query(s: &Solver, case: &Value) -> Result<Value> {
    let cfg = reading()?;
    let header = scheme::data()?;
    let first = string(&header["first"])?;
    let phase = case
        .get("phase")
        .or_else(|| case["decision"].get("phase"))
        .map(string)
        .transpose()?
        .unwrap_or(first);
    ensure!(
        obj(case)?.keys().all(|k| matches!(
            k.as_str(),
            "facts"
                | "decision"
                | "records"
                | "prior"
                | "phase"
                | "options"
                | "compare"
                | "supplement"
                | "menu"
                | "trace"
                | "together"
                | "review"
                | "transfer"
                | "assumptions"
                | "exclude"
                | "preparations"
                | "blocks"
                | "targets"
                | "trials"
                | "nth"
                | "inspect"
                | "loosen"
                | "omit"
                | "adapt"
                | "proposal"
                | "direction"
                | "probe"
        )),
        "病历含未识别字段"
    );
    let mut output = json!({"format":"medical-harness.patient/1","case":case,"phase":phase});
    if phase != first || case.get("prior").is_some() {
        let full = engine::solve(case)?;
        output["status"] = if array(&full["feasible"])?.is_empty() {
            "相抵"
        } else {
            "复察"
        }
        .into();
        output["record"] = full["record"].clone();
        if output["status"] != "相抵" {
            output["transition"] = scope::review(&full)?;
        }
        output["application"] = full;
        return Ok(output);
    }
    ensure!(
        case.get("phase").is_none() || case.get("decision").is_none(),
        "不能另给记录时相"
    );
    let input = chart::read(s.library()?, &pick(case, &["decision", "records", "facts"]))?;
    let mut facts = strings(&input["facts"])?;
    let mut projected = json!({});
    // 仅列出的同次词可以转入其他已登记的判断。不给未问项加否号。
    for item in array(&cfg["project"])? {
        let [a, b] = <[&str; 2]>::deserialize(item)?;
        if facts.contains(a) && facts.insert(b.into()) {
            projected[b] = a.into();
        }
    }
    let conflicts = duplicate(&facts);
    ensure!(
        facts.iter().all(|f| !f.trim().is_empty()
            && !atom(f).starts_with(['!', '@'])
            && !atom(f).is_empty()),
        "给证文字不合法"
    );
    let external = ids(&input["observations"])?;
    let menu = ids(&input["menu"])?;
    output["record"] = input;
    output["projection"] = projected;
    if !conflicts.is_empty() {
        output["status"] = "相抵".into();
        output["conflicts"] = json!(conflicts);
        return Ok(output);
    }
    let mut lab = json!({"conditions":{}});
    let lib = s.library()?;
    let numbered = json!({"observations":external});
    let given = lib.query(&numbered, None)?;
    if given["result"]["status"] != "model" {
        output["status"] = "相抵".into();
        output["library"] = given;
        return Ok(output);
    }
    lab["library"] = given;
    let q = local_input(case, &facts, first)?;
    if !array(&q["facts"])?.is_empty() || obj(&q)?.len() > 1 {
        let study = engine::solve(&q)?;
        if array(&study["feasible"])?.is_empty() {
            output["status"] = "相抵".into();
            output["application"] = study;
            output["library"] = lab["library"].take();
            return Ok(output);
        }
        lab["application"] = study;
    }
    let transfer =
        json!({"facts":external,"choices":case.get("transfer").unwrap_or(&cfg["transfer"])});
    lab["transfer"] = lib.transfer(&transfer)?;
    lab["transfer_input"] = transfer;
    lab["schools"] = perspectives(&facts)?;
    for topic in list(&cfg["topics"])? {
        let table = routes::query(s.versions()?, topic, &json!({"facts":facts}))?;
        lab["conditions"][topic] = table;
    }
    let selection = selection::select(s, &lab, &facts, case)?;
    let reading = literature(&facts, case)?;
    let drug = design(s, case, &facts, &reading, cfg)?;
    if let Some(config) = case.get("direction") {
        let mut question = drug["query"].clone();
        let mut options = config.clone();
        ensure!(options.is_object(), "方向选项须为对象");
        if let Some(omit) = case.get("omit") {
            ensure!(options.get("omit").is_none(), "请只给一组遮蔽题号");
            options["omit"] = omit.clone();
        }
        question["options"] = options;
        output["extrapolation"] = crate::extrapolate::patient(s, &question, &drug["solutions"])?;
        output["direction_input"] = question;
    }
    if let Some(probe) = case.get("probe") {
        output["scope"] = scope::compare(s, &drug, probe)?;
    }
    let more = variants(s, &facts, cfg)?;
    let revised = adaptation::adapt(s, &reading["textbook"], &selection, &drug, case)?;
    let inferred = crate::materia::profiles::project(s.materia()?, &reading["recover"], case)?;
    output["status"] = if drug["solutions"]["status"] == "相抵" {
        "读法相抵"
    } else if obj(&selection["versions"])?
        .values()
        .any(|v| v["status"] == "有据")
    {
        "有定位制本的用方依据"
    } else if !obj(&selection["versions"])?.is_empty() {
        "已有方证，须核例外及审查"
    } else if !array(&reading["textbook"]["full"])?.is_empty() {
        "教材整案相合"
    } else if more["modification"]["answer"]["明给触发"][0] == true {
        "主方条件成立，分支加减另核"
    } else if drug["solutions"]["exact"]["answer"]["common"]["root"]
        .as_u64()
        .is_some_and(|x| x != 0)
    {
        "有满足要求的药组"
    } else if drug["solutions"]["relaxed"]["answer"]["common"]["root"]
        .as_u64()
        .is_some_and(|x| x != 0)
    {
        "只有近性试组"
    } else if !array(&lab["library"]["result"]["textual"]["possible"])?.is_empty() {
        "有方名依据，须核制本"
    } else if array(&revised["items"])?
        .iter()
        .any(|r| r["near"] == true && r["revision"]["one"].is_object())
    {
        "有近案可作条件加减"
    } else if inferred["formulation"]["exact"]["answer"]["common"]["root"]
        .as_u64()
        .is_some_and(|x| x != 0)
    {
        "近案共同性味有试组"
    } else {
        "待补证"
    }
    .into();
    if case.get("proposal").is_some() {
        output["proposal"] = proposal::check(s, case, &lab, &selection, &drug)?;
    }
    output["reasoning"] = lab;
    output["plans"] = selection;
    output["ingredients"] = drug;
    output["profiles"] = inferred;
    output["adaptation"] = revised;
    output["comparisons"] = reading;
    output["branches"] = more;
    output["near"] = lib.near(&external, &menu, None)?;
    Ok(output)
}

pub fn verify(s: &Solver, q: &Value, proof: &Value) -> Result<()> {
    ensure!(proof.get("case") == Some(q), "输入病历变动");
    let fresh = query(s, q)?;
    ensure!(fresh == *proof, "诊次、来源或结果不一致");
    drop(fresh);
    if let Some(base) = proof.get("application") {
        engine::verify(&base["case"], base)?;
    }
    let Some(lab) = proof.get("reasoning") else {
        return Ok(());
    };
    let facts = ids(&proof["record"]["observations"])?;
    let library = s.library()?;
    library.verify(&json!({"observations":facts}), None, &lab["library"])?;
    library.verify_transfer(&lab["transfer_input"], &lab["transfer"])?;
    library.verify_near(
        &facts,
        &ids(&proof["record"]["menu"])?,
        None,
        &proof["near"],
    )?;
    if let Some(base) = lab.get("application") {
        engine::verify(&base["case"], base)?;
    }
    for panels in obj(&lab["schools"])?.values() {
        for p in array(panels)? {
            schools::verify(&p["query"], &p["answer"])?;
        }
    }
    let herb = &proof["ingredients"];
    if let Some(ex) = proof.get("extrapolation") {
        crate::extrapolate::verify(s, &proof["direction_input"], ex)?;
    }
    if let Some(scope) = proof.get("scope") {
        scope::verify(s, scope)?;
    }
    if let Some(repair) = proof["proposal"].get("repair") {
        crate::revision::verify(&repair["query"], &repair["answer"])?;
    }
    for row in array(&proof["adaptation"]["items"])? {
        if let Some(answer) = row.get("revision") {
            crate::revision::verify(&row["query"], answer)?;
        }
    }
    if let Some(y) = proof["profiles"].get("formulation") {
        synthesis::verify(s.materia()?, &proof["profiles"]["query"], y)?;
    }
    let mut signs = pick(q, &["omit"]);
    signs["facts"] = herb["query"]["facts"].clone();
    recover::verify(&signs, &proof["comparisons"]["recover"])?;
    synthesis::verify(s.materia()?, &herb["query"], &herb["solutions"])?;
    for (topic, r) in obj(&lab["conditions"])? {
        routes::verify(s.versions()?, topic, &pick(&herb["query"], &["facts"]), r)?;
    }
    let comp = &proof["plans"]["combination"];
    if comp.is_object() {
        assembly::verify(s.versions()?, &comp["request"], &comp["answer"])?;
    }
    for part in obj(&proof["plans"]["versions"])?.values() {
        let req = json!({"book":part["book"],"line":part["line"],"facts":herb["query"]["facts"]});
        crate::adjust::verify(s.versions()?, &req, &part["adjustment"])?;
    }
    Ok(())
}
