//! 同一外给记录先作七分书独立推导，再在固定公共量的联合表中按支查方。
use crate::versions::Versions;
use anyhow::{Context, Result, ensure};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::collections::{BTreeMap as Map, BTreeSet as Set, HashMap, VecDeque};
use std::path::Path;

mod solve;
mod source;
use solve::{Certificate, Family, Row};
use source::{Citation, Groups, Law, Location, OptionRule};

type Ids = Set<i64>;
type Rules = Set<usize>;
mod near;
mod transfer;

#[derive(Deserialize)]
struct Settings {
    profile: String,
    mask: u64,
    limit: String,
    near_limit: String,
    modes: Set<String>,
    history: Set<String>,
    observations: Set<String>,
    external_kinds: Set<String>,
    external_prefix: String,
    required_prefix: String,
    source_layer: String,
    positive: Set<String>,
    ban: String,
    reports: String,
    statements: Set<String>,
    terms: Map<String, String>,
    predicates: Map<String, Map<String, String>>,
    wrappers: Set<String>,
    name_by_kind: Map<String, usize>,
    name_by_relation: Map<String, usize>,
    source_predicate: String,
}

impl Settings {
    fn classify<'a>(&'a self, term: &'a Value) -> &'a str {
        let kind = term[0].as_str().unwrap_or_default();
        if self.modes.contains(kind) {
            return kind;
        }
        self.terms
            .get(kind)
            .or_else(|| self.predicates.get(kind)?.get(term[1].as_str()?))
            .map_or("other", String::as_str)
    }
    fn formula_key<'a>(&self, t: &'a Value) -> Option<&'a str> {
        let k = t[0].as_str()?;
        if self.wrappers.contains(k) && t[1].is_array() {
            return self.formula_key(&t[1]);
        }
        let i = self
            .name_by_kind
            .get(k)
            .or_else(|| self.name_by_relation.get(t[1].as_str()?))?;
        t[*i].as_str()
    }
}

pub struct Library {
    settings: Settings,
    supports: std::sync::OnceLock<near::Supports>,
    atoms: Vec<Value>,
    laws: Vec<Law>,
    active: Rules,
    options: Map<usize, OptionRule>,
    fan: HashMap<i64, Vec<usize>>,
    external: Ids,
    fixed: Ids,
    shared: Ids,
    patient: i64,
    background: Ids,
    books: Map<String, (Ids, Rules)>,
    info: Value,
    groups: Groups,
    locations: HashMap<String, Location>,
    readings: HashMap<String, Value>,
    citations: HashMap<String, Citation>,
    links: HashMap<String, Value>,
    shared_sources: Value,
    reading_map: Value,
    parameters: Value,
    formulae: HashMap<usize, Value>,
    concepts: HashMap<String, String>,
    root: std::path::PathBuf,
    recipes: Map<String, Vec<(String, usize)>>,
    selectors: Map<i64, String>,
    routes: Map<String, Vec<Route>>,
}

struct Route {
    law: usize,
    target: i64,
    option: Option<usize>,
}

fn project(v: &Value, keys: &[&str]) -> Value {
    keys.iter()
        .map(|&k| (k.to_owned(), v[k].clone()))
        .collect::<serde_json::Map<_, _>>()
        .into()
}

#[derive(Default, Deserialize, Serialize)]
#[serde(default, deny_unknown_fields)]
struct Case {
    observations: Vec<i64>,
    history: Vec<i64>,
    assumptions: Vec<i64>,
    ask: Vec<i64>,
    together: Vec<Vec<i64>>,
    readings: Vec<String>,
}
impl Library {
    fn supplement(&self, x: i64) -> bool {
        let k = self.atoms[x.unsigned_abs() as usize][0]
            .as_str()
            .unwrap_or_default();
        self.external.contains(&-x)
            && !self.external.contains(&x)
            && (self.settings.history.contains(k) || self.settings.observations.contains(k))
    }
    pub fn example(&self, j: usize) -> Result<Value> {
        ensure!(self.active.contains(&j), "该律不在生效表");
        let (obs, extra): (Vec<_>, Vec<_>) = self.laws[j]
            .0
            .iter()
            .copied()
            .partition(|x| self.external.contains(x));
        ensure!(
            extra.iter().all(|&x| self.supplement(x)),
            "该律有不能直接给入的内部前件"
        );
        Ok(json!({"observations":obs,"assumptions":extra}))
    }

    fn normalize(&self, v: &Value) -> Result<Case> {
        ensure!(v.is_object(), "单诊输入须为对象");
        let mut c: Case = serde_json::from_value(v.clone())?;
        if v.get("readings").is_none() {
            c.readings.push(self.settings.profile.clone());
        }
        ensure!(
            c.readings.len() == 1 && c.readings[0] == self.settings.profile,
            "读法与当前配置不符"
        );
        ensure!(
            c.together.iter().all(|xs| !xs.is_empty()),
            "联合试验不能有空组"
        );
        for xs in [
            &mut c.observations,
            &mut c.history,
            &mut c.assumptions,
            &mut c.ask,
        ]
        .into_iter()
        .chain(&mut c.together)
        {
            for &x in xs.iter() {
                self.atom(x)?;
            }
            let mut seen = Ids::new();
            xs.retain(|x| seen.insert(*x));
        }
        ensure!(
            c.history.iter().all(|x| self.settings.history.contains(
                self.atoms[x.unsigned_abs() as usize][0]
                    .as_str()
                    .unwrap_or_default()
            )),
            "病史字段不能改变原子时点"
        );
        Ok(c)
    }

    pub fn query(&self, case: &Value, formula: Option<&str>) -> Result<Value> {
        ensure!(formula.is_none_or(|s| !s.trim().is_empty()), "须给非空方名");
        let c = self.normalize(case)?;
        let result = self.answer(&c, formula)?;
        Ok(
            json!({"format":"application.library/1","case":c,"formula":formula,"limit":self.settings.limit,"result":result}),
        )
    }

    fn answer(&self, c: &Case, formula: Option<&str>) -> Result<Value> {
        let mut result = self.info.clone();
        let r = &mut result;
        let mut facts: Ids = c.observations.iter().chain(&c.history).copied().collect();
        let outside = &facts - &self.external;
        let invalid: Ids = c
            .assumptions
            .iter()
            .copied()
            .filter(|x| !self.supplement(*x))
            .collect();
        if !outside.is_empty() || !invalid.is_empty() {
            r["status"] = json!("invalid_input");
            r["outside_external"] = json!(outside);
            r["invalid_assumptions"] = json!(invalid);
            return Ok(result);
        }
        facts.extend(&c.assumptions);
        facts.remove(&self.patient);
        if !self.legal(&(&facts | &self.background)) {
            let bad = solve::shrink(&facts, |s| !self.legal(&(s | &self.background)));
            r["status"] = json!("invalid_input");
            r["binding_conflict"] = json!(bad);
            r["atoms"] = json!(
                bad.iter()
                    .map(|x| (x.abs(), &self.atoms[x.unsigned_abs() as usize]))
                    .collect::<Map<_, _>>()
            );
            return Ok(result);
        }
        let mut audit = Certificate {
            terms: self.background.clone(),
            ..Default::default()
        };
        let base = audit.trial(self, &facts, &Ids::new())?;
        r["status"] = base.data["status"].clone();
        let mut books = Map::new();
        for (book, (scope, rules)) in &self.books {
            let input = facts
                .iter()
                .copied()
                .filter(|x| scope.contains(&x.abs()))
                .collect();
            let local = audit.row(self, &input, &Ids::new(), Some(rules));
            let own = local.family(Some(scope));
            let joint = base.family(Some(scope));
            books.insert(book,json!({"own":local.data,"family":own,"projected":joint,
               "lost":Family::outside(own.as_ref(),joint.as_ref()),"added":Family::outside(joint.as_ref(),own.as_ref())}));
        }
        r["books"] = serde_json::to_value(books)?;
        let family = base.family(None);
        r["family"] = json!(family);
        if let Some(fam) = family {
            self.questions(c, &facts, &base, &fam, &mut audit, r)?;
            let mut derived = Map::<&str, Vec<i64>>::new();
            for &x in base.known.difference(&(&facts | &self.background)) {
                derived
                    .entry(self.settings.classify(self.atom(x)?))
                    .or_default()
                    .push(x);
            }
            r["derived"] = json!(derived);
            self.prescriptions(formula, &facts, &base, &fam, &mut audit, r)?;
        }
        r["base"] = base.data;
        audit.annotate(self, r)?;
        Ok(result)
    }

    fn questions(
        &self,
        c: &Case,
        facts: &Ids,
        base: &Row,
        fam: &Family,
        audit: &mut Certificate,
        r: &mut Value,
    ) -> Result<()> {
        let mut answers = vec![];
        for &q in &c.ask {
            let mut tests = json!({});
            let mut feasible = vec![];
            let mut excluded = vec![];
            for (key, extra, omit) in [
                ("positive", Set::from([q]), Ids::new()),
                ("negative", Set::from([-q]), Ids::new()),
                ("neither", Ids::new(), Set::from([q, -q])),
            ] {
                let trial = audit.trial(self, &(facts | &extra), &omit)?;
                if trial.ok() {
                    feasible.push(key);
                } else {
                    excluded.push(key);
                }
                tests[key] = trial.data;
            }
            ensure!(!feasible.is_empty(), "三种读数均失败");
            let status = match feasible.as_slice() {
                ["positive"] => "forced",
                ["negative"] => "forced_opposite",
                ["neither"] => "both_excluded",
                _ => "insufficient",
            };
            let supplied = [q, -q].into_iter().find(|x| facts.contains(x));
            answers.push(json!({"query":q,"feasible":feasible,"excluded":excluded,"supplied":supplied,"tests":tests,"status":status}));
        }
        let mut together = vec![];
        for xs in &c.together {
            let t = audit.trial(self, &(facts | &xs.iter().copied().collect()), &Ids::new())?;
            together.push(json!({"trial":xs,"result":t.data}));
        }
        let mut targets: Ids = c
            .ask
            .iter()
            .chain(c.together.iter().flatten())
            .map(|x| x.abs())
            .collect();
        for (&i, o) in &self.options {
            if o.members.iter().any(|p| targets.contains(&p.0)) {
                audit.options.insert(i);
                targets.insert(o.trigger.abs());
            }
        }
        let mut gaps = Map::new();
        if !targets.is_empty() {
            for &j in &self.active {
                let Law(need, head, _, _) = &self.laws[j];
                if targets.contains(&head.abs()) {
                    audit.used.insert(j);
                    gaps.insert(
                        j,
                        need.iter()
                            .copied()
                            .filter(|x| !base.known.contains(x))
                            .collect::<Ids>(),
                    );
                }
            }
        }
        let mut modes = json!({});
        for (key, xs) in [("forced", &fam.must), ("optional", &(&fam.may - &fam.must))] {
            modes[key] = json!({});
            for mode in &self.settings.modes {
                modes[key][mode] = json!(
                    xs.iter()
                        .filter(|x| self.atoms[x.unsigned_abs() as usize][0] == mode.as_str())
                        .collect::<Vec<_>>()
                );
            }
        }
        r["answers"] = Value::Array(answers);
        r["together"] = Value::Array(together);
        r["candidate_gaps"] = json!(gaps);
        r["modes"] = modes;
        Ok(())
    }

    fn basis(&self, route: &Route) -> Result<Value> {
        let Law(_, head, kind, _) = &self.laws[route.law];
        let mut basis = vec![];
        for k in self.laws[route.law].refs() {
            let Some(c) = self.citations.get(k) else {
                continue;
            };
            let f = self.parameters[k]
                .get("selected")
                .or_else(|| self.formulae.get(&c.formula))
                .context("缺方证分项公式")?;
            if f["predicate"] != self.settings.source_predicate {
                continue;
            }
            let word = f["object"][1].as_str().context("缺分项方名")?;
            ensure!(
                Some(self.norm(word)) == self.settings.formula_key(self.atom(*head)?),
                "用方律与分项名称不合 {k}"
            );
            let mut item = project(
                f,
                &[
                    "frame", "strength", "mode", "relation", "object", "when", "unless", "time",
                ],
            );
            item["id"] = json!(k);
            item["layer"] = self.item(k)?["layer"].clone();
            basis.push(item);
        }
        ensure!(!basis.is_empty(), "缺用方出处");
        let mode = self.atom(route.target)?[0].as_str().context("缺语气")?;
        let role = if route.target < 0 {
            "negative"
        } else if mode == self.settings.ban {
            "ban"
        } else if mode == self.settings.reports {
            "report"
        } else if kind != "direct" {
            "other"
        } else if self.settings.statements.contains(mode) {
            "statement"
        } else if !self.settings.positive.contains(mode) {
            "other"
        } else {
            if basis
                .iter()
                .any(|v| v["layer"] == self.settings.source_layer)
            {
                "text"
            } else {
                "commentary"
            }
        };
        Ok(
            json!({"law":route.law,"target":route.target,"option":route.option,"role":role,"basis":basis}),
        )
    }
    fn norm<'a>(&'a self, word: &'a str) -> &'a str {
        self.concepts.get(word).map_or(word, String::as_str)
    }

    fn prescriptions(
        &self,
        formula: Option<&str>,
        facts: &Ids,
        base: &Row,
        fam: &Family,
        audit: &mut Certificate,
        r: &mut Value,
    ) -> Result<()> {
        let mut names = Set::new();
        for (name, routes) in &self.routes {
            if formula == Some("*") || routes.iter().any(|route| base.fired.contains(&route.law)) {
                names.insert(name.as_str());
            }
        }
        if formula == Some("*") {
            names.extend(self.recipes.keys().map(String::as_str));
        } else {
            if let Some(name) = formula {
                names.insert(self.norm(name));
            }
            for &x in facts {
                if let Some(name) = self.selectors.get(&x) {
                    names.insert(name);
                }
                let term = self.atom(x)?;
                if x > 0 && term[0] == "selected_formula" {
                    names.insert(term[1].as_str().context("已选方名")?);
                }
            }
        }
        let mut tests = Trials::default();
        let mut forms = json!({});
        let mut positive = Map::<&str, Ids>::new();
        let catalog = names
            .iter()
            .any(|name| self.recipes.contains_key(*name))
            .then(|| Versions::load(&self.root))
            .transpose()?;
        for name in names {
            let mut paths = vec![];
            let mut versions = vec![];
            let pairs = self
                .recipes
                .get(name)
                .map(Vec::as_slice)
                .unwrap_or_default();
            let records = pairs
                .iter()
                .map(|(b, line)| {
                    let v = catalog.as_ref().context("缺制本库")?.get(b, *line)?;
                    let selector = v["selector"].as_i64().context("制本选择号")?;
                    ensure!(
                        self.selectors.get(&selector).map(String::as_str) == Some(name)
                            && self.atom(selector)?[1] == v["id"]
                            && self.norm(v["name"].as_str().context("方名")?) == name,
                        "方名或制本所指不同 {b} {line}"
                    );
                    Ok(v)
                })
                .collect::<Result<Vec<_>>>()?;
            for route in self.routes.get(name).into_iter().flatten() {
                let j = route.law;
                let x = route.target;
                audit.used.insert(j);
                audit.options.extend(route.option);
                let mut path = self.basis(route)?;
                let mut need: Ids = self.laws[j]
                    .0
                    .iter()
                    .copied()
                    .filter(|a| !base.known.contains(a))
                    .collect();
                let missing = !need.is_empty();
                path["missing"] = json!(need);
                path["opposed"] = json!(
                    need.iter()
                        .filter(|a| base.known.contains(&-**a))
                        .collect::<Vec<_>>()
                );
                if route.option.is_some() {
                    need.insert(x);
                }
                let t = tests.get(self, audit, facts, base, &need)?;
                let row = &tests.rows[t];
                let ok = row.ok();
                ensure!(
                    !ok || (row.fired.contains(&j) && row.family(None).unwrap().must.contains(&x)),
                    "试加未能触发原律"
                );
                ensure!(
                    missing != base.fired.contains(&j) && (missing || ok == fam.may.contains(&x)),
                    "方证投影不合"
                );
                path["trial"] = json!(t);
                path["status"] = json!(if !ok {
                    "blocked"
                } else if missing {
                    "missing"
                } else if fam.must.contains(&x) {
                    "forced"
                } else {
                    "optional"
                });
                if path["role"] == "text" && !missing && ok {
                    positive.entry(name).or_default().insert(x);
                }
                let mut matches = Map::new();
                for v in &records {
                    let selector = v["selector"].as_i64().context("缺制本选择号")?;
                    let together =
                        tests.get(self, audit, facts, base, &(&need | &Set::from([selector])))?;
                    matches.insert(v["id"].as_u64().context("缺制本号")?, together);
                }
                path["versions"] = json!(matches);
                paths.push(path);
            }
            for (v, (book, line)) in records.iter().zip(pairs) {
                let t = tests.get(
                    self,
                    audit,
                    facts,
                    base,
                    &Set::from([v["selector"].as_i64().context("选择号")?]),
                )?;
                let mut record = project(
                    v,
                    &["book", "line", "name", "title", "id", "selector", "gaps"],
                );
                record["trial"] = json!(t);
                record["links"] = json!({});
                for c in v["conditions"].as_array().context("制本缺条件")? {
                    record["links"][c["id"].as_str().context("分项编号")?] = c["link"].clone();
                }
                if let Some(selected) = tests.rows[t].family(None) {
                    let review = catalog.as_ref().context("缺制本库")?.review(
                        book,
                        *line,
                        &v["candidate"],
                        &selected.must,
                    )?;
                    ensure!(review["matches"] == true, "原制本复核不合");
                    for checks in review["reference_checks"]
                        .as_object()
                        .context("缺原制本核对")?
                        .values()
                    {
                        for part in checks.as_array().context("缺核对分项")? {
                            if let Some(j) = part["law"].as_u64() {
                                audit.used.insert(j as usize);
                            }
                        }
                    }
                    record["review"] = review;
                }
                versions.push(record);
            }
            forms[name] = json!({"indexed":!paths.is_empty()||!versions.is_empty(),"routes":paths,"versions":versions});
        }
        let available = positive.values().flatten().copied().collect();
        let common = positive
            .iter()
            .filter_map(|(k, xs)| fam.avoid(xs).is_none().then_some(*k))
            .collect::<Vec<_>>();
        r["textual"] = json!({"possible":positive.keys().collect::<Vec<_>>(),"common":common,"no_candidate":fam.avoid(&available)});
        r["forms"] = forms;
        r["trials"] = Value::Array(tests.rows.into_iter().map(|r| r.data).collect());
        Ok(())
    }
}

#[derive(Default)]
struct Trials {
    index: Map<Ids, usize>,
    rows: Vec<Row>,
}
impl Trials {
    fn get(
        &mut self,
        lib: &Library,
        audit: &mut Certificate,
        facts: &Ids,
        base: &Row,
        extra: &Ids,
    ) -> Result<usize> {
        let key = extra - &base.known;
        if let Some(i) = self.index.get(&key) {
            return Ok(*i);
        }
        let i = self.rows.len();
        self.rows
            .push(audit.trial(lib, &(facts | &key), &Ids::new())?);
        self.index.insert(key, i);
        Ok(i)
    }
}
mod verify;

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn single_visit_and_evidence() -> Result<()> {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .context("项目根目录")?;
        let db = Library::load(root)?;
        ensure!(
            db.books.len() == 7 && db.active.len() == 53382 && db.external.len() == 20456,
            "全书输入域"
        );
        let partial = json!({"observations":[721,7549,23872,34120],"ask":[35114]});
        let a = db.query(&partial, Some("桂枝汤"))?;
        db.verify(&partial, Some("桂枝汤"), &a)?;
        assert_eq!(a["result"]["textual"]["possible"], json!([]));
        assert_eq!(
            a["result"]["answers"][0]["feasible"],
            json!(["positive", "negative", "neither"])
        );
        for j in [
            844, 17183, 53314, 24521, 29185, 36887, 47587, 27001, 38735, 46450,
        ] {
            let c = db.example(j)?;
            let mut answer = db.query(&c, None)?;
            db.verify(&c, None, &answer)?;
            let r = &answer["result"];
            if matches!(j, 27001 | 38735 | 46450) {
                assert_eq!(r["status"], "incompatible");
            } else {
                assert!(r["base"]["fired"].as_array().unwrap().contains(&json!(j)));
            }
            if j == 36887 {
                assert_eq!(
                    r["textual"]["possible"],
                    json!(["安宫牛黄丸", "紫雪丹之属"])
                );
                assert_eq!(r["textual"]["common"], json!([]));
                assert_eq!(r["textual"]["no_candidate"], Value::Null);
                answer["result"]["textual"]["common"] = json!(["安宫牛黄丸"]);
                assert!(db.verify(&c, None, &answer).is_err());
            }
        }
        let menu = Set::from([34120, 7549]);
        let given = Set::from([34927, 23872, 3848, 721]);
        let mut near = db.near(&given, &menu, Some("桂枝汤"))?;
        db.verify_near(&given, &menu, Some("桂枝汤"), &near)?;
        assert_eq!(near["forms"][0]["minimum"], 2);
        assert_eq!(near["forms"][0]["sets"][0]["add"], json!([7549, 34120]));
        near["forms"][0]["minimum"] = json!(0);
        assert!(
            db.verify_near(&given, &menu, Some("桂枝汤"), &near)
                .is_err()
        );
        let blocked = db.near(&Ids::new(), &Ids::new(), Some("银翘汤"))?;
        assert_eq!(blocked["forms"][0]["status"], "blocked");
        let conflict = db.near(&Set::from([3289, 48727]), &menu, None)?;
        assert_eq!(conflict["status"], "incompatible");
        assert_eq!(conflict["forms"], json!([]));
        transfer::check_examples(&db)?;
        let input = Set::from([721, 7549, 23872, 34120, 34927]);
        let mut row = db.solve(&input)?;
        db.verify_row(&input, &row)?;
        row["trace"] = json!([]);
        assert!(db.verify_row(&input, &row).is_err());
        Ok(())
    }
}
