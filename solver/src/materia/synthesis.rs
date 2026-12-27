//! 先求带来源的病机与治法，再对每个要求取药物性质的逆像。
//! 性味、功效、主治分别作投影；比附候选始终单列，不进入原有据关系。
use super::{Entry, Materia, Subject, screening};
use crate::{
    config,
    diagram::cover::{self, Problem, World},
    value::*,
};
use anyhow::{Context, Result, ensure};
use serde::Deserialize;
use serde_json::{Value, json};
use std::collections::{BTreeMap, HashMap};

type Baskets = BTreeMap<String, BTreeMap<String, Set>>;
type Fields = BTreeMap<String, Set>;

fn fits(f: &Value, field: &str, v: &str) -> bool {
    f["formal"]["predicate"] == field && f["object"] == v
}
fn target_refs(m: &Materia, e: &Entry, conditions: &Fields) -> Option<Set> {
    let mut refs = Set::new();
    for (field, terms) in conditions {
        for v in terms {
            let count = refs.len();
            refs.extend(
                e.refs
                    .iter()
                    .filter(|k| fits(&m.facts[*k], field, v))
                    .cloned(),
            );
            if refs.len() == count {
                return None;
            }
        }
    }
    (!refs.is_empty()).then_some(refs)
}

struct Application<'a> {
    facts: Set,
    assumptions: Set,
    active: Vec<&'a Value>,
    targets: BTreeMap<String, Fields>,
}
fn validated(v: &Value) -> Result<Fields> {
    let fields = Fields::deserialize(v)?;
    ensure!(
        !fields.is_empty()
            && fields.iter().all(|(k, a)| matches!(
                k.as_str(),
                "nature" | "flavour" | "effect" | "indication"
            ) && !a.is_empty()
                && a.iter().all(|x| !x.is_empty())),
        "性质条件为空或种类不符"
    );
    Ok(fields)
}
fn rules(facts: Set, assumptions: Set) -> Result<Application<'static>> {
    let base = config::json("principles.json")?;
    ensure!(
        assumptions
            .iter()
            .all(|k| base["assumptions"].get(k).is_some()),
        "未登记的对应"
    );
    ensure!(
        facts.iter().all(|x| !atom(x).is_empty()
            && !atom(x).starts_with(['!', '@'])
            && !facts.contains(&opposite(x))),
        "外给不能冒用已证编号或正反并给"
    );
    let rows = array(&base["rules"])?;
    let mut known = facts.clone();
    let mut ids = Set::new();
    for r in rows {
        ensure!(ids.insert(format!("@{}", string(&r["id"])?)), "规则号重复");
    }
    let mut remaining = vec![];
    for r in rows {
        let id = string(&r["id"])?;
        let need = strings(&r["needs"])?;
        ensure!(
            need.iter()
                .filter(|x| x.starts_with('@'))
                .all(|x| ids.contains(x)),
            "引用未声明的分支 {id}"
        );
        ensure!(
            list(&r["sources"])?
                .iter()
                .all(|k| base["sources"].get(*k).is_some()),
            "无出处 {id}"
        );
        if strings(&r["assumptions"])?.is_subset(&assumptions) {
            remaining.push((format!("@{id}"), need));
        }
    }
    loop {
        let n = remaining.len();
        remaining.retain(|(id, needs)| {
            if needs.is_subset(&known) {
                known.insert(id.clone());
                false
            } else {
                true
            }
        });
        if remaining.len() == n {
            break;
        }
    }
    let mut targets = BTreeMap::new();
    let mut active = vec![];
    for r in rows {
        let id = string(&r["id"])?;
        if !known.contains(&format!("@{id}")) {
            continue;
        }
        active.push(r);
        if let Some(shape) = r.get("target") {
            targets.insert(id.to_owned(), validated(shape)?);
        }
    }
    Ok(Application {
        facts,
        assumptions,
        active,
        targets,
    })
}

pub fn principles(m: &Materia, q: &Value) -> Result<Value> {
    ensure!(
        obj(q)?
            .keys()
            .all(|k| matches!(k.as_str(), "facts" | "assumptions")),
        "治则字段越界"
    );
    let a = rules(strings(&q["facts"])?, optional(q, "assumptions")?)?;
    let mut targets = json!({});
    let mut joint = None;
    for (id, t) in a.targets {
        let members = m
            .data
            .subjects
            .iter()
            .filter(|e| target_refs(m, e, &t).is_some())
            .map(|e| &e.key)
            .collect::<std::collections::BTreeSet<&Subject>>();
        targets[&id] = json!(members);
        match &mut joint {
            None => joint = Some(members),
            Some(j) => j.retain(|k| members.contains(k)),
        }
    }
    Ok(
        json!({"facts":a.facts,"assumptions":a.assumptions,"fired":a.active.iter().map(|r|&r["id"]).collect::<Vec<_>>(),"targets":targets,"joint":joint.unwrap_or_default()}),
    )
}

fn field_values(m: &Materia, e: &Entry, fields: &Set) -> Set {
    e.refs
        .iter()
        .filter_map(|k| {
            let r = &m.facts[k];
            let p = r["formal"]["predicate"].as_str()?;
            (fields.contains(p)
                && r["conditions"] == json!([])
                && r["unless"] == json!([])
                && r["time"] == "")
                .then(|| format!("{p}/{}", r["object"].as_str().unwrap_or_default()))
        })
        .collect()
}

struct Index<'a> {
    m: &'a Materia,
    cfg: &'a Value,
    by_ref: HashMap<&'a str, &'a Entry>,
    by_name: BTreeMap<&'a str, &'a Entry>,
    forbidden: BTreeMap<String, Vec<Value>>,
    preparations: BTreeMap<String, Set>,
}

impl<'a> Index<'a> {
    fn new(m: &'a Materia, cfg: &'a Value, q: &Value) -> Result<Self> {
        let mut blocked = BTreeMap::<_, Vec<Value>>::new();
        let mut by_ref = HashMap::new();
        let mut by_name = BTreeMap::new();
        let excludes = optional(q, "exclude")?;
        let avoid = cfg["avoid_positive_toxicity"]
            .as_bool()
            .context("须说明毒性限制")?;
        for e in &m.data.subjects {
            let name = &e.key.2;
            ensure!(
                by_name.insert(name.as_str(), e).is_none(),
                "不同受事需不同命名键 {name}"
            );
            if excludes.contains(name) {
                blocked
                    .entry(name.clone())
                    .or_default()
                    .push(json!({"reason":"原题排除"}));
            }
            for k in &e.refs {
                ensure!(by_ref.insert(k.as_str(), e).is_none(), "分项重属 {k}");
                let v = &m.facts[k];
                if avoid
                    && v["formal"]["predicate"] == "toxicity"
                    && v["formal"]["args"]["positive"] == true
                {
                    blocked
                        .entry(name.clone())
                        .or_default()
                        .push(json!({"reason":"原条明记有毒","ref":k,"quote":v["quote"]}));
                }
            }
        }
        let preparations = q
            .get("preparations")
            .map(BTreeMap::<String, Set>::deserialize)
            .transpose()?
            .unwrap_or_default();
        ensure!(
            preparations
                .keys()
                .all(|t| by_name.contains_key(t.as_str())),
            "处理条件所指不在本草受事表内"
        );
        Ok(Self {
            m,
            cfg,
            by_ref,
            by_name,
            forbidden: blocked,
            preparations,
        })
    }
    fn condition(&self, k: &str) -> Result<bool> {
        let row = &self.m.facts[k];
        let owner = &self.by_ref[k].key.2;
        let conditions = strings(&row["conditions"])?;
        Ok(row["unless"] == json!([])
            && row["time"] == ""
            && (conditions.is_empty()
                || self
                    .preparations
                    .get(owner)
                    .is_some_and(|p| conditions.is_subset(p))))
    }
    fn screen(&self, source: &Baskets) -> Result<(Baskets, Value)> {
        let mut out = Baskets::new();
        let mut excluded = json!({});
        for (goal, entries) in source {
            let basket = out.entry(goal.clone()).or_default();
            for (name, refs) in entries {
                if let Some(reasons) = self.forbidden.get(name) {
                    excluded[goal][name] = json!(reasons);
                    continue;
                }
                let mut missing = vec![];
                for k in refs {
                    if !self.condition(k)? {
                        let v = &self.m.facts[k];
                        missing.push(json!({"ref":k,"needs":v["conditions"],"unless":v["unless"],"time":v["time"]}));
                    }
                }
                if missing.is_empty() {
                    basket.insert(name.clone(), refs.clone());
                } else {
                    excluded[goal][name] = json!(missing);
                }
            }
        }
        Ok((out, excluded))
    }

    fn similarities(&self, anchor: &str) -> Result<BTreeMap<String, Value>> {
        let features = strings(&self.cfg["properties"])?;
        let compare = strings(&self.cfg["compare_fields"])?;
        let seed = self.by_name[anchor];
        let bits = field_values(self.m, seed, &features);
        if !features
            .iter()
            .all(|field| bits.iter().any(|t| t.starts_with(&format!("{field}/"))))
        {
            return Ok(BTreeMap::new());
        }
        let more = field_values(self.m, seed, &compare);
        let mut pool = vec![];
        for (&name, &e) in &self.by_name {
            if name == anchor
                || self.forbidden.contains_key(name)
                || field_values(self.m, e, &features) != bits
            {
                continue;
            }
            let overlap = field_values(self.m, e, &compare)
                .intersection(&more)
                .cloned()
                .collect::<Set>();
            pool.push((name, overlap));
        }
        let mut result = BTreeMap::new();
        for (name, same) in &pool {
            if pool
                .iter()
                .any(|(_, other)| same.len() < other.len() && same.is_subset(other))
            {
                continue;
            }
            result.insert(name.to_string(),json!({"reference":anchor,"properties":bits,"other_shared":same,"basis":self.cfg["analogy"]}));
        }
        Ok(result)
    }

    fn relax(&self, shape: &Fields) -> Result<BTreeMap<String, Value>> {
        let mut result = BTreeMap::new();
        for (p, terms) in shape {
            for v in terms {
                if let Some(neighbors) = self.cfg["similarity"][p].get(v) {
                    for alt in list(neighbors)? {
                        let mut s = shape.clone();
                        let slot = s.get_mut(p).unwrap();
                        slot.remove(v);
                        slot.insert(alt.into());
                        for entry in &self.m.data.subjects {
                            let name = &entry.key.2;
                            if self.forbidden.contains_key(name) {
                                continue;
                            }
                            if let Some(refs) = target_refs(self.m, entry, &s) {
                                let mut ok = true;
                                for k in &refs {
                                    ok &= self.condition(k)?;
                                }
                                if !ok {
                                    continue;
                                }
                                result.insert(name.clone(),json!({"field":p,"expected":v,"tested":alt,"refs":refs,"basis":self.cfg["weakening"]}));
                            }
                        }
                    }
                }
            }
        }
        Ok(result)
    }
    fn member(&self, name: &str) -> Result<Value> {
        let e = self.by_name.get(name).context("无此本草受事")?;
        let fields = strings(&self.cfg["properties"])?;
        let citations: Vec<_> = e
            .refs
            .iter()
            .filter(|k| {
                let predicate = &self.m.facts[*k]["formal"]["predicate"];
                predicate == "toxicity" || predicate.as_str().is_some_and(|p| fields.contains(p))
            })
            .map(|k| (&self.m.facts[k]["id"], &self.m.facts[k]["quote"]))
            .collect();
        Ok(
            json!({"key":e.key,"line":self.m.data.entries[&e.key.0]["line"],
            "flavour":self.m.values(e,&self.m.fields["flavor"]), "nature":self.m.values(e,&self.m.fields["nature"]),
            "toxicity":self.m.values(e,&self.m.fields["toxicity"]),"properties":citations,
            "preparation":self.preparations.get(name),"amount":null}),
        )
    }
}

fn groups(baskets: &Baskets) -> BTreeMap<String, Vec<Vec<String>>> {
    baskets
        .iter()
        .map(|(g, b)| (g.clone(), b.keys().map(|k| vec![k.clone()]).collect()))
        .collect()
}
fn closure(rows: &Baskets) -> Set {
    let mut iter = rows.values();
    let mut s: Set = iter
        .next()
        .map(|b| b.keys().cloned().collect())
        .unwrap_or_default();
    for b in iter {
        s.retain(|x| b.contains_key(x));
    }
    s
}

fn pursue(
    index: &Index<'_>,
    baskets: &Baskets,
    request: &Value,
    replay: Option<&Value>,
) -> Result<Value> {
    let all: Set = baskets.values().flat_map(|b| b.keys().cloned()).collect();
    let names: Vec<_> = all.iter().cloned().collect();
    let warnings = screening(&names)?;
    let mut blocks = vec![];
    if index.cfg["hold_screened_pairs"]
        .as_bool()
        .context("药对筛查方式")?
    {
        for pair in array(&warnings)? {
            blocks.push(vec![
                string(&pair["left"])?.to_owned(),
                string(&pair["right"])?.to_owned(),
            ]);
        }
    }
    if let Some(blocked) = request.get("blocks") {
        for b in array(blocked)? {
            let terms = strings(b)?;
            ensure!(
                !terms.is_empty() && terms.iter().all(|t| index.by_name.contains_key(t.as_str())),
                "整组排除项不在本草表"
            );
            if terms.is_subset(&all) {
                blocks.push(terms.into_iter().collect());
            }
        }
    }
    let p = Problem {
        worlds: vec![World {
            id: "本诊".into(),
            needs: groups(baskets),
            blocks: vec![],
        }],
        items: vec![],
        blocks,
        limit: Some(number(&index.cfg["display_limit"])?),
        nth: request.get("nth").map(number).transpose()?,
    };
    let result = cover::solve(&p, replay.map(|d| &d["answer"]))?;
    let mut joint = closure(baskets);
    joint.retain(|k| {
        !p.blocks
            .iter()
            .any(|b| b.len() == 1 && b.first() == Some(k))
    });
    let mut item_data = Object::new();
    for k in &all {
        item_data.insert(k.clone(), index.member(k)?);
    }
    let selected = if let Some(z) = result["common"].get("at") {
        z
    } else {
        &result["common"]["one"]
    };
    let mut support = Object::new();
    if !selected.is_null() {
        let selected = strings(selected)?;
        for name in &selected {
            let mut represented = Object::new();
            let mut private = vec![];
            for (g, b) in baskets {
                if let Some(refs) = b.get(name) {
                    represented.insert(g.clone(), json!(refs));
                    if selected.iter().all(|k| k == name || !b.contains_key(k)) {
                        private.push(g);
                    }
                }
            }
            ensure!(!private.is_empty(), "选择中存在无须承担的药位 {name}");
            support.insert(
                name.clone(),
                json!({"covers":represented,"lost_on_removal":private}),
            );
        }
    }
    Ok(
        json!({"problem":p,"answer":result,"single":joint,"members":item_data,"support":support,"pairs":warnings}),
    )
}

fn proof_refs(rule: &Value, src: &Value, references: &mut Object) -> Result<()> {
    for key in list(&rule["sources"])? {
        references.insert(
            key.to_owned(),
            src.get(key)
                .with_context(|| format!("出处缺失 {key}"))?
                .clone(),
        );
    }
    Ok(())
}
fn collect_subjects(
    index: &Index<'_>,
    a: &Application<'_>,
    q: &Value,
) -> Result<(Baskets, Value, BTreeMap<String, Fields>)> {
    let target = config::json("targets.json")?;
    let principles = config::json("principles.json")?;
    let mut sources = Object::new();
    let mut conditions = vec![];
    let trials = if q.get("trials").is_none() {
        strings(&index.cfg["allow_trials"])?
    } else {
        strings(&q["trials"])?
    };
    let mut unlinked = a.facts.clone();
    let mut candidates = Baskets::new();
    let mut shapes = a.targets.clone();
    for r in &a.active {
        proof_refs(r, &principles["sources"], &mut sources)?;
        for t in list(&r["needs"])? {
            unlinked.remove(t);
        }
    }
    if let Some(goals) = q.get("targets") {
        for (k, v) in obj(goals)? {
            ensure!(
                !k.trim().is_empty() && shapes.insert(k.clone(), validated(v)?).is_none(),
                "外给目标与原有目标重名 {k}"
            );
        }
    }
    for (id, fields) in &shapes {
        let b = candidates.entry(id.clone()).or_default();
        for entry in &index.m.data.subjects {
            if let Some(refs) = target_refs(index.m, entry, fields) {
                b.insert(entry.key.2.clone(), refs);
            }
        }
    }
    ensure!(
        trials.iter().all(|id| array(&target["trials"])
            .is_ok_and(|rows| rows.iter().any(|r| r["id"] == id.as_str()))),
        "未登记的主治试读"
    );
    let mut conditional = json!({});
    for (key, trial) in [("rules", false), ("trials", true)] {
        for r in array(&target[key])? {
            if trial && !trials.contains(string(&r["id"])?) {
                continue;
            }
            let need = strings(&r["needs"])?;
            if !need.is_subset(&a.facts) {
                continue;
            }
            let g = string(&r["goal"])?;
            ensure!(!shapes.contains_key(g), "要求与检索目标重名 {g}");
            let basket = candidates.entry(g.into()).or_default();
            for t in array(&r["terms"])? {
                let (field, v) = (string(&t["predicate"])?, string(&t["object"])?);
                for k in list(&t["refs"])? {
                    let e = index.by_ref.get(k).context("本草分项号未知")?;
                    ensure!(
                        fits(&index.m.facts[k], field, v)
                            && target["evidence"][k]["subject"] == e.key.2,
                        "所指与本草主体不符 {k}"
                    );
                    if !index.condition(k)? {
                        conditional[g][k] = target["evidence"][k].clone();
                        continue;
                    }
                    basket.entry(e.key.2.clone()).or_default().insert(k.into());
                }
            }
            proof_refs(r, &target["sources"], &mut sources)?;
            unlinked.retain(|f| !need.contains(f));
            conditions.push(r);
        }
    }
    let mut material = Object::new();
    for k in candidates.values().flat_map(|b| b.values()).flatten() {
        let row = &index.m.facts[k];
        material.insert(k.clone(),json!({"key":index.by_ref[k.as_str()].key,"quote":row["quote"],"line":row["line"],
            "object":row["object"],"predicate":row["formal"]["predicate"],"conditions":row["conditions"],"unless":row["unless"],"time":row["time"]}));
    }
    let notes = array(&target["gaps"])?
        .iter()
        .filter(|r| r["fact"].as_str().is_some_and(|f| unlinked.contains(f)))
        .collect::<Vec<_>>();
    let hypotheses: Object = a
        .assumptions
        .iter()
        .map(|k| (k.clone(), principles["assumptions"][k].clone()))
        .collect();
    let trace = json!({"derivations":a.active,"assumptions":hypotheses,"trials":trials,"rules":conditions,
                "sources":sources,"unlinked":unlinked,"notes":notes,"citations":material,"conditions_pending":conditional});
    Ok((candidates, trace, shapes))
}

fn derive(m: &Materia, q: &Value, old: Option<&Value>) -> Result<Value> {
    ensure!(
        obj(q)?.keys().all(|k| matches!(
            k.as_str(),
            "facts"
                | "assumptions"
                | "targets"
                | "exclude"
                | "trials"
                | "blocks"
                | "preparations"
                | "nth"
                | "inspect"
                | "loosen"
        )),
        "组药输入字段越界"
    );
    let cfg = config::json("synthesis.json")?;
    let a = rules(strings(&q["facts"])?, optional(q, "assumptions")?)?;
    let index = Index::new(m, cfg, q)?;
    let (raw, trace, shapes) = collect_subjects(&index, &a, q)?;
    let (admissible, rejections) = index.screen(&raw)?;
    let mut out = json!({"facts":a.facts,"requirements":shapes,"evidence":trace,"before_review":raw,
        "excluded":rejections,"admissible":admissible,"open":cfg["open"]});
    let known: Set = a
        .active
        .iter()
        .map(|r| format!("@{}", r["id"].as_str().unwrap_or("")))
        .chain(a.facts.iter().cloned())
        .collect();
    let mut conflicts = vec![];
    for b in array(&cfg["conflict_sets"])? {
        if strings(b)?.is_subset(&known) {
            conflicts.push(b);
        }
    }
    if !conflicts.is_empty() {
        out["conflicts"] = json!(conflicts);
        out["status"] = "相抵".into();
        return Ok(out);
    }
    if raw.is_empty() {
        out["status"] = "未取得药位要求".into();
        return Ok(out);
    }
    let exact = pursue(&index, &admissible, q, old.map(|d| &d["exact"]))?;
    let any = exact["answer"]["common"]["root"] != 0;
    out["exact"] = exact;
    out["status"] = if any {
        "有满足所列要求的药组"
    } else {
        "所列要求不能同取"
    }
    .into();
    if !any && q.get("loosen").map_or(Ok(true), |_| flag(q, "loosen"))? {
        let mut loose = admissible.clone();
        let mut by_goal = json!({});
        for (g, basket) in &mut loose {
            if !basket.is_empty() {
                continue;
            }
            let mut additions: BTreeMap<String, Vec<Value>> = BTreeMap::new();
            // 同一检索项在明文上无可用受事，再按邻性和原候选的完整性味分别试配。
            if let Some(shape) = shapes.get(g) {
                for (name, row) in index.relax(shape)? {
                    additions.entry(name).or_default().push(row);
                }
            }
            for reference in raw[g].keys().filter(|k| index.forbidden.contains_key(*k)) {
                for (name, row) in index.similarities(reference)? {
                    additions.entry(name).or_default().push(row);
                }
            }
            if !additions.is_empty() {
                for k in additions.keys() {
                    basket.insert(k.clone(), Set::new());
                }
                by_goal[g] = json!(additions);
            }
        }
        if !obj(&by_goal)?.is_empty() {
            let mut trial = pursue(&index, &loose, q, old.map(|d| &d["relaxed"]))?;
            trial["assumed"] = by_goal;
            out["relaxed"] = trial;
        }
    }
    if let Some(inspection) = q.get("inspect") {
        let which = inspection
            .get("layer")
            .map(string)
            .transpose()?
            .unwrap_or("exact");
        ensure!(
            matches!(which, "exact" | "relaxed") && out.get(which).is_some(),
            "该层没有药组问题"
        );
        let mut request = inspection.clone();
        request
            .as_object_mut()
            .context("指定药组须为对象")?
            .shift_remove("layer");
        let plan = &out[which];
        out["inspection"] = cover::selection(
            &Problem::deserialize(&plan["problem"])?,
            &plan["answer"],
            &request,
        )?;
    }
    Ok(out)
}
pub fn query(m: &Materia, q: &Value) -> Result<Value> {
    derive(m, q, None)
}
pub fn verify(m: &Materia, q: &Value, answer: &Value) -> Result<()> {
    ensure!(
        derive(m, q, Some(answer))? == *answer,
        "药位、条件或方义不符"
    );
    Ok(())
}

pub(crate) fn restrictions(m: &Materia, req: &Value, base: &Set) -> Result<Value> {
    let index = Index::new(m, config::json("synthesis.json")?, req)?;
    let mut excluded = Object::new();
    let mut unlinked = vec![];
    let mut unknown = vec![];
    let deny = optional(req, "exclude")?;
    for key in base {
        if let Some(reasons) = index.forbidden.get(key) {
            excluded.insert(key.clone(), json!(reasons));
        } else if deny.contains(key) {
            excluded.insert(key.clone(), json!([{"reason":"原题排除"}]));
        }
        if let Some(e) = index.by_name.get(key.as_str()) {
            if index.m.values(e, &index.m.fields["toxicity"]).is_null() {
                unknown.push(key);
            }
        } else {
            unlinked.push(key);
        }
    }
    Ok(json!({"excluded":excluded,"unlinked":unlinked,"toxicity_unspecified":unknown}))
}
