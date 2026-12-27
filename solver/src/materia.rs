//! 原条、附药、方内药位与同诊条件分开查询。同名只提供核查线索。
use crate::versions::Versions;
use anyhow::{Context, Result, ensure};
use flate2::read::GzDecoder;
use serde::Deserialize;
use serde_json::{Value, json, value::RawValue};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    io::Read,
    path::Path,
};

type Signs = BTreeSet<String>;
type Subject = (usize, String, String);
pub mod geometry;
pub mod profiles;
pub mod synthesis;

fn rules() -> Result<&'static Value> {
    crate::config::json("materia.rules.json")
}
fn roles() -> Result<Vec<Value>> {
    Ok(Vec::<Value>::deserialize(crate::config::json(
        "materia.roles.json",
    )?)?)
}
pub fn screening(names: &[String]) -> Result<Value> {
    let spec = &rules()?["screening"];
    let left = Signs::deserialize(&spec["left"])?;
    let right = Signs::deserialize(&spec["right"])?;
    let mut out = vec![];
    for (i, a) in names.iter().enumerate().filter(|(_, a)| left.contains(*a)) {
        for (j, b) in names.iter().enumerate().filter(|(_, b)| right.contains(*b)) {
            out.push(json!({"left":a,"right":b,"positions":[i+1,j+1],"relation":spec["relation"],
                "evidence":spec["evidence"],"quote":spec["quote"],"prohibition":spec["prohibition"],"status":spec["status"]}));
        }
    }
    Ok(Value::Array(out))
}

#[derive(Deserialize)]
struct Claim {
    members: Vec<String>,
    effect: Option<String>,
    extra: Vec<String>,
    refs: Vec<String>,
    scope: Value,
    blocks: Vec<(String, Vec<String>, String)>,
}
#[derive(Deserialize)]
struct Selection {
    required: Vec<String>,
    refs: Vec<String>,
    rows: Vec<Claim>,
    any_of: Vec<String>,
    exceptions: Vec<String>,
    role_blocks: BTreeMap<String, Vec<(String, Vec<String>, String)>>,
}
pub fn candidates(method: &str, yes: &Signs, no: &Signs) -> Result<Value> {
    ensure!(yes.is_disjoint(no), "同一输入正反相抵");
    let spec = Selection::deserialize(rules()?["methods"].get(method).context("方论未收此治法")?)?;
    let mut need = vec![];
    let mut oppose = vec![];
    if !spec.any_of.is_empty() && !spec.any_of.iter().any(|x| yes.contains(x)) {
        let v = if spec.any_of.iter().all(|x| no.contains(x)) {
            &mut oppose
        } else {
            &mut need
        };
        v.push(format!("{}至少一项", spec.any_of.join("、")));
    }
    for x in &spec.exceptions {
        if yes.contains(x) {
            oppose.push(format!("{x}不在此例"))
        } else if !no.contains(x) {
            need.push(format!("明确排除{x}"))
        }
    }
    let mut claims = vec![];
    for row in roles()?.into_iter().filter(|r| r["method"] == method) {
        let id = row["source"].as_str().context("方论来源")?;
        claims.push(Claim {
            members: Vec::deserialize(&row["members"])?,
            effect: Option::deserialize(&row["effect"])?,
            extra: vec![],
            refs: vec![id.to_owned()],
            blocks: spec.role_blocks.get(id).cloned().unwrap_or_default(),
            scope: row,
        });
    }
    let mut out = vec![];
    for c in claims.into_iter().chain(spec.rows) {
        let mut missing = need.clone();
        let mut contrary = oppose.clone();
        let required = [spec.required.clone(), c.extra].concat();
        let mut sources = [spec.refs.clone(), c.refs].concat();
        for x in &required {
            if no.contains(x) {
                contrary.push(format!("明否{x}"))
            } else if !yes.contains(x) {
                missing.push(x.clone())
            }
        }
        for (reason, trigger, source) in c.blocks {
            sources.push(source);
            if trigger.iter().all(|x| yes.contains(x)) {
                contrary.push(reason)
            } else if trigger != required && trigger.iter().all(|x| !no.contains(x)) {
                missing.push(format!("核实是否{}", trigger.join("且")));
            }
        }
        let status = if !contrary.is_empty() {
            "排除"
        } else if !missing.is_empty() {
            "条件未齐"
        } else if c.effect.is_none() {
            "作用资料不足"
        } else {
            "有据入选"
        };
        out.push(
            json!({"method":method,"members":c.members,"effect":c.effect,"status":status,
             "required":required,"missing":missing,"contrary":contrary,"sources":sources,
             "scope":c.scope,"modern_identity":null,"clinical_safety":null}),
        );
    }
    Ok(Value::Array(out))
}

#[derive(Deserialize)]
struct Entry {
    key: Subject,
    names: Signs,
    refs: Vec<String>,
    titles: Vec<String>,
}
#[derive(Deserialize)]
struct Text {
    entries: BTreeMap<usize, Value>,
    subjects: Vec<Entry>,
    items: BTreeMap<String, Box<RawValue>>,
    locations: BTreeMap<String, (String, Vec<String>)>,
    findings: Vec<String>,
    process_refs: Signs,
    external: BTreeMap<String, Vec<String>>,
}

pub struct Materia {
    schema: &'static Value,
    fields: BTreeMap<String, String>,
    data: Text,
    versions: Versions,
    facts: BTreeMap<String, Value>,
    by_name: BTreeMap<String, Vec<usize>>,
    index: BTreeMap<String, Vec<(usize, usize)>>,
}

impl Materia {
    pub fn load(root: &Path) -> Result<Self> {
        let mut bytes = vec![];
        GzDecoder::new(fs::File::open(crate::config::file("materia.json.gz"))?)
            .read_to_end(&mut bytes)?;
        let data: Text = serde_json::from_slice(&bytes)?;
        let schema = rules()?;
        let fields: BTreeMap<String, String> = BTreeMap::deserialize(&schema["fields"])?;
        ensure!(
            !data.subjects.is_empty() && !data.entries.is_empty(),
            "本草表为空"
        );
        let versions = Versions::load(root)?;
        let mut index = BTreeMap::<String, Vec<_>>::new();
        for (j, v) in versions.iter().enumerate() {
            for (k, x) in v["slots"]
                .as_array()
                .context("制本缺药位")?
                .iter()
                .enumerate()
            {
                index
                    .entry(x["material"].as_str().context("药位名")?.to_owned())
                    .or_default()
                    .push((j, k + 1));
            }
        }
        let mut facts = BTreeMap::new();
        let mut by_name = BTreeMap::<String, Vec<_>>::new();
        for (i, s) in data.subjects.iter().enumerate() {
            ensure!(data.entries.contains_key(&s.key.0), "药条归属");
            by_name.entry(s.key.2.clone()).or_default().push(i);
            for r in &s.refs {
                let mut fact: Value =
                    serde_json::from_str(data.items.get(r).context("本草分项")?.get())?;
                if fact["relation"] == fields["toxicity"] {
                    let positive = fact["formal"]["args"]["positive"]
                        .as_bool()
                        .context("毒性语气")?;
                    fact["object"] = if positive {
                        fact["formal"]["object"][1].clone()
                    } else {
                        schema["negative"].clone()
                    };
                }
                facts.insert(r.clone(), fact);
            }
        }
        for ids in by_name.values_mut() {
            ids.sort_by_key(|i| &data.subjects[*i].key);
        }
        Ok(Self {
            schema,
            fields,
            data,
            versions,
            facts,
            by_name,
            index,
        })
    }

    pub(crate) fn evidence(&self, id: &str) -> Result<Value> {
        if let Some(row) = self.facts.get(id) {
            return Ok(row.clone());
        }
        let raw = self
            .data
            .items
            .get(id)
            .with_context(|| format!("没有分项 {id}"))?;
        Ok(serde_json::from_str(raw.get())?)
    }

    fn links(&self, ids: &Value) -> Result<Vec<Value>> {
        ids.as_array()
            .context("分项列表")?
            .iter()
            .map(|id| self.evidence(id.as_str().context("分项标识")?))
            .collect()
    }
    fn values(&self, entry: &Entry, field: &str) -> Value {
        let v: Vec<Value> = entry
            .refs
            .iter()
            .map(|k| &self.facts[k])
            .filter(|f| f["formal"]["relation"] == field)
            .map(|f| {
                if field == self.fields["toxicity"] {
                    f["object"].clone()
                } else {
                    f["formal"]["object"][1].clone()
                }
            })
            .collect();
        if field == self.fields["toxicity"] && v.is_empty() {
            Value::Null
        } else {
            Value::Array(v)
        }
    }
    fn same(&self, name: &str) -> Vec<&Entry> {
        self.by_name
            .get(name)
            .into_iter()
            .flatten()
            .map(|i| &self.data.subjects[*i])
            .collect()
    }
    fn record(&self, s: &Entry, brief: bool) -> Result<Value> {
        let (n, scope, b) = &s.key;
        let e = &self.data.entries[n];
        let effects = self.values(s, &self.fields["effect"]);
        let indications = self.values(s, &self.fields["indication"]);
        let status = match (effects != json!([]), indications != json!([])) {
            (true, true) => "可用",
            (false, false) => "待考",
            _ => "部分可用",
        };
        let mut row = json!({"number":n,"scope":scope,"bearer":b,"line":e["line"],"chapter":e["chapter"],
            "aliases":self.values(s,&self.fields["aliases"]),"title":e["title"],"search_terms":s.names,
            "flavor":self.values(s,&self.fields["flavor"]),"nature":self.values(s,&self.fields["nature"]),"toxicity":self.values(s,&self.fields["toxicity"]),
            "habitat":self.values(s,&self.fields["habitat"]),"procedures":self.values(s,&self.fields["procedure"]),"pairings":self.values(s,&self.fields["pairing_text"]),
            "effects":effects,"indications":indications,"harvest":null,"modern_identity":null,"clinical_safety":null,
            "text_status":status,"scope_limit":"按本主体功效与主治两栏计，缺栏不推否定。"});
        if !brief {
            for k in ["text", "title_text", "readings"] {
                row[k] = e[k].clone();
            }
            row["directory"] = self.evidence(e["directory"].as_str().context("目录")?)?;
            row["sources"] = json!(self.links(&json!(s.refs))?);
            row["unattributed_to_subject"] = json!(self.links(&e["endnotes"])?);
            row["same_name_slots"] =
                json!(self.index.get(b).map(Vec::as_slice).unwrap_or_default());
            if self.schema["main"] != scope.as_str()
                && let Some(id) = s.titles.first()
            {
                row["declaration"] = self.evidence(id)?;
            }
        }
        Ok(row)
    }

    fn selection(&self, q: &Query, method: &str) -> Result<Value> {
        let mut rows = vec![];
        if let Some(rule) = self.schema["quality"].get(method) {
            let (condition, mut standard, broader, id): (String, Vec<String>, Vec<String>, String) =
                serde_json::from_value(rule.clone())?;
            if q.broad {
                standard.extend(broader);
            }
            for s in self.data.subjects.iter().filter(|s| q.named(s)) {
                let mut sources = vec![&id];
                for r in &s.refs {
                    let f = &self.facts[r]["formal"];
                    if f["relation"] == self.fields["nature"]
                        && standard.iter().any(|x| f["args"]["quality"] == *x)
                    {
                        sources.push(r);
                    }
                }
                if sources.len() == 1 && q.herb.is_none() {
                    continue;
                }
                let status = if q.no.contains(&condition) {
                    "排除该前件"
                } else if !q.yes.contains(&condition) {
                    "条件未齐"
                } else if sources.len() > 1 {
                    "药类假设入选"
                } else {
                    "缺少该归类依据"
                };
                rows.push(
                    json!({"subject":s.key,"sources":sources,"nature":self.values(s,&self.fields["nature"]),
                    "status":status,"toxicity":self.values(s,&self.fields["toxicity"]),"modern_identity":null}),
                );
            }
            return Ok(
                json!({"standard":standard,"rule":self.evidence(&id)?,"rows":rows,
                "limit":"仅试设药性与药类的对应。各随其宜的条件、制品与用药资格未定。"}),
            );
        }
        let Value::Array(choices) = candidates(method, &q.yes, &q.no)? else {
            unreachable!()
        };
        for mut row in choices {
            let members: Vec<String> = serde_json::from_value(row["members"].clone())?;
            if q.herb.as_ref().is_some_and(|h| !members.contains(h)) {
                continue;
            }
            row["citations"] = json!(self.links(&row["sources"])?);
            for name in members {
                let matched = self.same(&name);
                row["same_name"][&name] = json!(matched.iter().map(|s| &s.key).collect::<Vec<_>>());
                row["materia_status"][&name] = json!(if matched.is_empty() {
                    "本草同名资料不足"
                } else {
                    "仅同名待考"
                });
            }
            let mut remaining = vec!["同一制品与基原", "量比、制法和服法", "整方配伍及实际安全性"];
            if row["effect"].is_null() {
                remaining.push("此药位的单独作用");
            }
            row["remaining"] = json!(remaining);
            rows.push(row);
        }
        Ok(
            json!({"method":method,"rows":rows,"limit":"范围限所列方论。单个药位只承担本项，主列未说明的作用不作推断。"}),
        )
    }

    /// 直接逐项回读序录七情的明否、同需与例外。
    fn pairing(&self, q: &Query, kind: &str) -> Result<Value> {
        let rule = &self.schema["pairing"];
        let labels = Vec::<String>::deserialize(&rule["inputs"])?;
        ensure!(
            q.yes.iter().chain(&q.no).all(|x| labels.contains(x)),
            "未知配伍条件"
        );
        let sign = |s: &str| {
            if q.yes.contains(s) {
                Some(true)
            } else if q.no.contains(s) {
                Some(false)
            } else {
                None
            }
        };
        let mut refs = vec![];
        let mut answer = None;
        for id in Vec::<String>::deserialize(&rule["kinds"])? {
            if self.evidence(&id)?["object"] == kind {
                refs.push(id);
            }
        }
        ensure!(!refs.is_empty(), "未收此关系");
        for id in Vec::<String>::deserialize(&rule["rules"])? {
            let row = self.evidence(&id)?;
            if row["object"] != kind {
                continue;
            }
            if row["conditions"]
                .as_array()
                .context("序录条件")?
                .iter()
                .all(|x| x.as_str().and_then(sign) == Some(true))
                && row["unless"]
                    .as_array()
                    .context("序录例外")?
                    .iter()
                    .all(|x| x.as_str().and_then(sign) == Some(false))
            {
                ensure!(
                    answer.as_ref().is_none_or(|a| a == &row["mode"]),
                    "序录判断冲突"
                );
                answer = Some(row["mode"].clone());
                refs.push(id);
            }
        }
        ensure!(!refs.is_empty(), "未收配伍关系 {kind}");
        let status = answer.unwrap_or_else(|| {
            json!(if list(&rule["listed"]).iter().any(|v| v == kind) {
                "列有"
            } else {
                "条件未齐"
            })
        });
        Ok(json!({"relation":kind,"status":status,"sources":refs,
            "inputs":labels.iter().map(|x|(x,sign(x))).collect::<BTreeMap<_,_>>(),"specified_pair":null,
            "citations":self.links(&json!(refs))?}))
    }

    fn recipe(&self, j: usize) -> Result<Value> {
        let v = self.versions.iter().nth(j).context("制本序号越界")?;
        let mut slots = vec![];
        let mut names = vec![];
        for x in v["slots"].as_array().context("无药位")? {
            let name = x["material"].as_str().context("药位名称")?;
            names.push(if x["role"] == self.schema["member"] {
                name.to_owned()
            } else {
                String::new()
            });
            let same = self.same(name);
            let mut proc = vec![];
            for (id, step) in list(&x["process_refs"]).iter().zip(list(&x["process"])) {
                if self
                    .data
                    .process_refs
                    .contains(id.as_str().context("处理出处")?)
                {
                    proc.push((
                        step[0].as_str().context("处理种类")?,
                        step[1].as_str().context("处理")?,
                    ));
                }
            }
            proc.sort();
            let mut amounts = vec![];
            let q = &x["quantity"];
            if let Some(text) = q.get("unquantified") {
                amounts.push(json!(["unquantified", text]));
            } else if let Some(terms) = q.get("terms") {
                amounts.push(json!(["quantity", ["terms", freeze(terms)]]));
            } else if !q.is_null() && q.get("proportion").is_none() {
                amounts.push(json!(["quantity", freeze(q)]));
            }
            for p in list(&x["proportions"]) {
                amounts.push(json!(["proportion", p]));
            }
            slots.push(json!({"position":x["position"],"term":x["raw"],"name":name,"role":x["role"],
                "amounts":amounts,"processing":proc,"same_name":same.iter().map(|s|&s.key).collect::<Vec<_>>(),
                "textual_toxicity":same.iter().map(|s|self.values(s,&self.fields["toxicity"])).collect::<Vec<_>>(),
                "transfer":null,"modern_identity":null,"clinical_safety":null}));
        }
        let mut annotations = vec![];
        for part in ["heading", "ingredients", "post", "adjacent"] {
            for r in list(&v[part]) {
                if (part != "adjacent" || list(&self.schema["adjacent"]).contains(&r["id"]))
                    && list(&self.schema["annotations"]).contains(&r["relation"])
                {
                    annotations.push(self.evidence(r["id"].as_str().context("异读分项")?)?);
                }
            }
        }
        annotations.sort_by_key(|r| {
            (
                r["line"].as_u64(),
                r["id"]
                    .as_str()
                    .and_then(|s| s.split_once('@'))
                    .and_then(|(_, n)| n.parse::<usize>().ok()),
            )
        });
        Ok(
            json!({"recipe":j,"name":v["title"],"occurrences":[{"finding":self.data.findings[j],"locations":v["locations"]}],
            "slots":slots,"pairing_review":screening(&names)?,"annotations":annotations,
            "limit":"只按同名定位。不同部位、辅料、方后禁忌与去药不并入主列，制品毒性未作转用。"}),
        )
    }

    fn reverse(&self, id: &str) -> Result<Value> {
        let item = self.evidence(id)?;
        let (loc, _) = id.split_once('@').context("原分项标识")?;
        let (text, readings) = self.data.locations.get(loc).context("原文位置")?;
        let mut records: Vec<_> = self
            .data
            .subjects
            .iter()
            .filter(|s| s.refs.iter().chain(&s.titles).any(|k| k == id))
            .map(|s| &s.key)
            .collect();
        records.sort();
        let recipes: Vec<_> = self
            .versions
            .iter()
            .enumerate()
            .filter(|(_, v)| {
                list(&v["locations"]).iter().any(|x| x == loc)
                    || ["ingredients", "post", "heading"]
                        .iter()
                        .any(|k| list(&v[*k]).iter().any(|x| x["id"] == id))
            })
            .map(|(j, _)| j)
            .collect();
        let matched: Vec<_> = roles()?
            .into_iter()
            .filter(|r| {
                r["source"] == id
                    || r["recipe"]
                        .as_u64()
                        .is_some_and(|j| recipes.contains(&(j as usize)))
                        && list(&r["slots"]).contains(&item["quote"])
            })
            .collect();
        let mut decisions = vec![];
        for method in self.schema["methods"].as_object().context("治法")?.keys() {
            for r in list(&candidates(method, &Signs::new(), &Signs::new())?) {
                if list(&r["sources"]).iter().any(|s| s == id) {
                    decisions.push(json!([method, r["members"], r["effect"]]));
                }
            }
        }
        for (method, rule) in self.schema["quality"].as_object().context("药性归类")? {
            if rule[3] == id {
                decisions.push(json!([method, item["object"]]));
            }
        }
        let spec = &self.schema["screening"];
        if spec["prohibition"] == id {
            decisions.push(json!([spec["relation"], spec["note"]]));
        }
        Ok(
            json!({"evidence":item,"subjects":records,"recipes":recipes,"roles":matched,"related_decisions":decisions,
            "source_text":text,"readings":readings,"same_name_slots":records.iter().map(|k|(k,self.index.get(&k.2).map(Vec::as_slice).unwrap_or_default())).collect::<Vec<_>>(),
            "limit":"决策列指涉及的文献路径，未断这些条件在本诊已满足。"}),
        )
    }

    fn compare(&self, numbers: [usize; 2]) -> Result<Value> {
        let mut subjects = vec![];
        let mut profiles = vec![];
        let mut marks = vec![];
        for n in numbers {
            let s = self
                .data
                .subjects
                .iter()
                .find(|s| s.key.0 == n && self.schema["main"] == s.key.1)
                .context("主药条号越界")?;
            subjects.push(&s.key);
            let mut notes = BTreeMap::new();
            let (mut taste, mut nature, mut toxicity) = (vec![], vec![], vec![]);
            for id in &s.refs {
                let f = &self.facts[id]["formal"];
                match f["relation"].as_str() {
                    Some(x) if x == self.fields["flavor"] => {
                        taste.push(f["args"]["quality"].as_str().context("字段值")?)
                    }
                    Some(x) if x == self.fields["nature"] => {
                        nature.push(f["args"]["quality"].as_str().context("字段值")?)
                    }
                    Some(x) if x == self.fields["toxicity"] => {
                        toxicity.push(&f["args"]["positive"])
                    }
                    Some(x) if x == self.fields["effect"] || x == self.fields["indication"] => {
                        let mut args = f["args"].clone();
                        args.as_object_mut().context("功效实参")?.retain(|k, v| {
                            !v.is_null()
                                && !matches!(
                                    k.as_str(),
                                    "material"
                                        | "parent"
                                        | "dependent"
                                        | "part"
                                        | "scope"
                                        | "bearer"
                                        | "grade"
                                        | "observation_bearers"
                                        | "members"
                                        | "application"
                                        | "referent_candidate"
                                        | "guadi"
                                )
                        });
                        let note = freeze(&json!([
                            f["relation"],
                            f["when"],
                            f["unless"],
                            f["mode"],
                            f["time"],
                            f["quantifier"],
                            f["strength"],
                            args,
                            f["object"][1]
                        ]));
                        notes.insert(note.to_string(), id);
                    }
                    _ => (),
                }
            }
            taste.sort();
            nature.sort();
            profiles.push(json!([taste, nature, toxicity]));
            marks.push(notes);
        }
        let diff = |a: usize, b: usize| {
            let mut d: Vec<_> = marks[a]
                .iter()
                .filter_map(|(key, id)| (!marks[b].contains_key(key)).then_some(*id))
                .collect();
            d.sort();
            d
        };
        let (left, right) = (diff(0, 1), diff(1, 0));
        Ok(
            json!({"subjects":subjects,"traits":profiles,"left_only":left,"right_only":right,
            "extra_if_records_differ":(!left.is_empty()||!right.is_empty()).then_some(1),
            "two_sided_positive_minimum":(!left.is_empty()&&!right.is_empty()).then_some(2),
            "limit":"限定两主体，问主治或功效的完整分项是否有记载。未列不构成实际作用的反证。"}),
        )
    }

    fn pairs(&self) -> Result<Value> {
        let mut hits = vec![];
        for (j, v) in self.versions.iter().enumerate() {
            let names: Vec<_> = list(&v["slots"])
                .iter()
                .filter(|x| x["role"] == self.schema["member"])
                .filter_map(|x| x["material"].as_str().map(str::to_string))
                .collect();
            if !list(&screening(&names)?).is_empty() {
                hits.push(j);
            }
        }
        let trial = &self.schema["pairing_trial"];
        let screen = &self.schema["screening"];
        let primary = self.recipe(usize::deserialize(&trial["primary"])?)?;
        let without: Vec<_> = list(&primary["slots"])
            .iter()
            .filter(|s| s["name"] != trial["omit"])
            .filter_map(|x| x["name"].as_str().map(str::to_owned))
            .collect();
        let mut external = json!({});
        for (name, terms) in &self.data.external {
            let names: Vec<_> = terms
                .iter()
                .map(|m| {
                    trial["terms"]
                        .get(m)
                        .and_then(Value::as_str)
                        .unwrap_or(m)
                        .to_owned()
                })
                .collect();
            external[name] = json!({"terms":terms,"exact":list(&trial["require"]).iter().all(|x|terms.iter().any(|s|x==s)),"review":screening(&names)?});
        }
        let mut labels = Vec::<String>::deserialize(&trial["permit"])?;
        let p_end = labels.len();
        labels.extend(Vec::<String>::deserialize(&trial["prohibit"])?);
        let f_end = labels.len();
        labels.push(String::deserialize(&trial["conflict"])?);
        let mut witnesses = json!({});
        let count = 1usize
            .checked_shl(labels.len() as u32)
            .context("配伍开关超过机器字长")?;
        for mask in 0..count {
            let on = |i: usize| mask & (1usize << i) != 0;
            let result = [(false, false), (false, true), (true, false), (true, true)]
                .into_iter()
                .find(|&(p, f)| {
                    (p || !(0..p_end).all(on))
                        && (f || !(p_end..f_end).all(on))
                        && !(p && f && on(f_end))
                });
            ensure!(
                result.is_some() == (mask != count - 1),
                "配伍要求的相容范围变化"
            );
            if mask.count_ones() as usize == labels.len() - 1 {
                witnesses[&labels[(0..labels.len()).find(|i| !on(*i)).context("撤项")?]] =
                    json!(result);
            }
        }
        Ok(
            json!({"scope":trial["scope"],"cited_pairs":screen["right"],"hits":hits,
            "primary":primary,"omit_licorice":screening(&without)?,"reference":self.evidence(screen["prohibition"].as_str().context("原禁例")?)?,
            "external":external,"incompatible_assumptions":labels,"switch_count":count,
            "withdrawn_witnesses_permission_and_prohibition":witnesses,
            "limit":trial["limit"]}),
        )
    }

    pub fn query(&self, request: &Value) -> Result<Value> {
        let q: Query = serde_json::from_value(request.clone())?;
        ensure!(q.yes.is_disjoint(&q.no), "同一条件有相反输入");
        ensure!(
            q.yes.is_empty() && q.no.is_empty() || q.pairing.is_some() || q.method.is_some(),
            "请指定治法或配伍关系"
        );
        ensure!(
            !q.broad
                || q.method
                    .as_ref()
                    .is_some_and(|k| self.schema["quality"].get(k).is_some()),
            "该治法未配置扩充归类"
        );
        let criteria = [
            (&q.effect, &self.fields["effect"]),
            (&q.indication, &self.fields["indication"]),
            (&q.nature, &self.fields["nature"]),
            (&q.flavor, &self.fields["flavor"]),
            (&q.toxicity, &self.fields["toxicity"]),
            (&q.habitat, &self.fields["habitat"]),
            (&q.procedure, &self.fields["procedure"]),
            (&q.pairing_text, &self.fields["pairing_text"]),
        ];
        let filters: Vec<_> = criteria
            .iter()
            .filter_map(|(v, k)| v.as_ref().map(|w| (w, *k)))
            .collect();
        let selectors = [
            q.source.is_some(),
            q.recipe.is_some(),
            q.compare.is_some(),
            q.method.is_some(),
            q.pairs,
            q.pairing.is_some(),
            q.screening.is_some(),
        ];
        let selected = selectors.iter().filter(|x| **x).count();
        ensure!(
            selected <= 1
                && (selected == 0 || filters.is_empty())
                && (selected == 0 || q.herb.is_none() || q.method.is_some()),
            "请选择一种查询方式"
        );
        if let Some(ref id) = q.source {
            return self.reverse(id);
        }
        if let Some(j) = q.recipe {
            return self.recipe(j);
        }
        if let Some(ab) = q.compare {
            return self.compare(ab);
        }
        if q.pairs {
            return self.pairs();
        }
        if let Some(ref names) = q.screening {
            return screening(names);
        }
        if let Some(ref kind) = q.pairing {
            return self.pairing(&q, kind);
        }
        if let Some(ref method) = q.method {
            return self.selection(&q, method);
        }
        let mut rows = vec![];
        for s in self.data.subjects.iter().filter(|s| q.named(s)) {
            if filters
                .iter()
                .all(|(w, k)| list(&self.values(s, k.as_str())).iter().any(|x| x == *w))
            {
                rows.push(self.record(s, q.brief)?);
            }
        }
        Ok(Value::Array(rows))
    }
}

fn list(v: &Value) -> &[Value] {
    v.as_array().map(Vec::as_slice).unwrap_or_default()
}

fn freeze(v: &Value) -> Value {
    match v {
        Value::Array(xs) => Value::Array(xs.iter().map(freeze).collect()),
        Value::Object(xs) => {
            let mut keys: Vec<_> = xs.keys().collect();
            keys.sort();
            Value::Array(keys.iter().map(|k| json!([k, freeze(&xs[*k])])).collect())
        }
        _ => v.clone(),
    }
}

#[derive(Default, Deserialize)]
#[serde(default, deny_unknown_fields)]
struct Query {
    method: Option<String>,
    yes: Signs,
    no: Signs,
    source: Option<String>,
    recipe: Option<usize>,
    compare: Option<[usize; 2]>,
    pairing: Option<String>,
    pairs: bool,
    broad: bool,
    brief: bool,
    screening: Option<Vec<String>>,
    herb: Option<String>,
    effect: Option<String>,
    indication: Option<String>,
    nature: Option<String>,
    flavor: Option<String>,
    toxicity: Option<String>,
    habitat: Option<String>,
    procedure: Option<String>,
    pairing_text: Option<String>,
}
impl Query {
    fn named(&self, s: &Entry) -> bool {
        self.herb
            .as_ref()
            .is_none_or(|name| name == &s.key.0.to_string() || s.names.contains(name))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn materia_branches() -> Result<()> {
        let m = Materia::load(Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap())?;
        assert_eq!(list(&m.query(&json!({"brief":true}))?).len(), 446);
        assert_eq!(
            list(&m.query(&json!({"effect":"利小便","brief":true}))?).len(),
            14
        );
        assert_eq!(m.query(&json!({"herb":"小草"}))?[0]["bearer"], "远志的叶");
        assert_eq!(
            m.query(&json!({"pairing":"相畏","yes":["有毒"]}))?["status"],
            "条件未齐"
        );
        assert_eq!(m.query(&json!({"pairs":true}))?["hits"], json!([221]));
        assert!(
            m.query(&json!({"method":"收阴","yes":["虚热"],"no":["虚热"]}))
                .is_err()
        );
        Ok(())
    }
}
