//! 药列、方证、服法与复察证据共同决定候选，保留不能入方的解释。
use crate::materia::{Materia, screening};
use crate::versions::Versions;
use anyhow::{Context, Result, ensure};
use serde::Deserialize;
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
};

type Names = BTreeSet<String>;
#[derive(Deserialize)]
struct Group {
    goal: String,
    refs: Vec<String>,
    transfer: bool,
    #[serde(skip)]
    members: Vec<String>,
}
#[derive(Deserialize)]
struct Example {
    target: [String; 3],
    steps: Vec<String>,
    condition: String,
    result: String,
    guards: Vec<String>,
}
#[derive(Deserialize)]
struct Rule {
    base: String,
    members: Vec<String>,
    position: usize,
    replacement: String,
    method: String,
    member: String,
    branches: Vec<String>,
    evidence: Vec<String>,
    groups: Vec<Group>,
    heat: Vec<String>,
    open: String,
    binary: [String; 2],
    heat_miss: String,
    fields: [String; 4],
    display: [String; 8],
    preparation: String,
    routes: BTreeMap<String, (String, Vec<String>)>,
    review: Option<String>,
    notice: String,
    missing: String,
    references: BTreeMap<String, String>,
    remarks: Value,
    cautions: Vec<(String, String, String)>,
    gaps: Vec<String>,
    extra_gap: String,
    transfer_gap: String,
    counter: Example,
}
pub struct Composition {
    versions: Versions,
    items: BTreeMap<String, Value>,
    domain: Names,
    primary: Vec<String>,
    alternate: String,
    spec: Rule,
}

#[derive(Deserialize, Default)]
#[serde(default, deny_unknown_fields)]
struct Query {
    goals: Names,
    heat: Option<String>,
    dry: Option<String>,
    thirst: Option<String>,
    aversion: Option<String>,
    cumulative: bool,
    transfer: bool,
    exclude: Names,
    review: bool,
    counterexample: bool,
}
fn expand<'a>(v: &'a Option<String>, domain: &'a [String], open: &str) -> Result<Vec<&'a str>> {
    if let Some(x) = v
        && x != open
    {
        ensure!(domain.contains(x), "诊次变量越界 {x}");
        return Ok(vec![x]);
    }
    Ok(domain.iter().map(String::as_str).collect())
}

fn list(v: &Value) -> &[Value] {
    v.as_array().map(Vec::as_slice).unwrap_or_default()
}

impl Composition {
    pub fn load(root: &Path) -> Result<Self> {
        let material = Materia::load(root)?;
        let versions = Versions::load(root)?;
        let mut spec = Rule::deserialize(crate::config::json("materia.composition.json")?)?;
        let mut items = BTreeMap::new();
        let example = &spec.counter;
        let ids = [
            &spec.method,
            &spec.replacement,
            &spec.preparation,
            &example.condition,
            &example.result,
        ];
        for id in ids
            .into_iter()
            .chain(&spec.evidence)
            .chain(&spec.branches)
            .chain(&spec.members)
            .chain(spec.groups.iter().flat_map(|g| &g.refs))
            .chain(spec.routes.values().map(|v| &v.0))
            .chain(spec.references.values())
            .chain(spec.cautions.iter().map(|c| &c.1))
            .chain(&example.steps)
            .chain(spec.review.iter())
        {
            items.insert(id.clone(), material.evidence(id)?);
        }
        let original = versions
            .iter()
            .find(|v| v["locations"][1] == spec.base)
            .context("缺原列")?;
        let slots = list(&original["slots"]);
        ensure!(
            slots.len() == spec.members.len() && (1..=slots.len()).contains(&spec.position),
            "替位超出原列"
        );
        let mut primary = vec![];
        for (x, id) in slots.iter().zip(&spec.members) {
            ensure!(
                x["material"] == items[id]["object"] && x["quantity"].is_null(),
                "原列药位或量不符"
            );
            primary.push(String::deserialize(&x["material"])?);
        }
        let alternate = String::deserialize(&items[&spec.replacement]["object"])?;
        let mut domain: Names = primary.iter().cloned().collect();
        ensure!(
            domain.insert(alternate.clone()) && domain.len() == primary.len() + 1,
            "底方重位"
        );
        for g in &mut spec.groups {
            ensure!(!g.refs.is_empty(), "加组为空");
            for id in &g.refs {
                let name =
                    String::deserialize(&items[id][if g.transfer { "subject" } else { "object" }])?;
                ensure!(domain.insert(name.clone()), "加组含重复药位 {name}");
                g.members.push(name);
            }
        }
        ensure!(
            spec.binary.iter().all(|k| spec.routes.contains_key(k))
                && spec.heat.contains(&spec.heat_miss),
            "服法或条件不完整"
        );
        Ok(Self {
            versions,
            items,
            domain,
            primary,
            alternate,
            spec,
        })
    }

    /// 整组取舍与逐味穷举等价的前提由读入时检查。同一目标的各证据组仍可分开。
    fn search(&self, q: &Query) -> Result<Vec<Vec<String>>> {
        let groups: Vec<_> = self
            .spec
            .groups
            .iter()
            .filter(|g| q.goals.contains(&g.goal))
            .collect();
        ensure!(
            q.goals
                .iter()
                .all(|goal| groups.iter().any(|g| g.goal == *goal))
                && q.exclude.is_subset(&self.domain),
            "域外目标或药位"
        );
        let active: Vec<_> = groups
            .into_iter()
            .filter(|g| !g.transfer || q.transfer)
            .collect();
        let n = 1usize
            .checked_shl(active.len() as u32)
            .context("独立组数超出机器字长")?;
        let mut solutions = vec![];
        for replace in [false, true] {
            for mask in 0..n {
                if !q.cumulative && mask.count_ones() > 1 {
                    continue;
                }
                let mut row = self.primary.clone();
                if replace {
                    row[self.spec.position - 1] = self.alternate.clone();
                }
                let mut goals = Names::new();
                for (i, g) in active.iter().enumerate() {
                    if mask & (1 << i) != 0 {
                        goals.insert(g.goal.clone());
                        row.extend(g.members.iter().cloned());
                    }
                }
                if goals == q.goals {
                    solutions.push(row);
                }
            }
        }
        Ok(solutions)
    }

    fn nearest(&self, members: &[String]) -> Value {
        let mut distances: BTreeMap<usize, Vec<&str>> = BTreeMap::new();
        for v in self.versions.iter() {
            let slots = list(&v["slots"]);
            let overlap = members
                .iter()
                .filter(|name| {
                    slots
                        .iter()
                        .any(|x| x["role"] == self.spec.member && x["material"] == name.as_str())
                })
                .count();
            let d = members.len() + slots.len() - 2 * overlap;
            distances
                .entry(d)
                .or_default()
                .push(v["locations"][1].as_str().unwrap_or_default());
        }
        let (d, mut keys) = distances.pop_first().expect("制本目录非空");
        keys.sort();
        json!({"增删数":d,"药列键":keys})
    }

    fn detail(&self, row: &[String], route: &str) -> Result<Value> {
        let spec = &self.spec;
        let added: Names = row[self.primary.len()..].iter().cloned().collect();
        let mut refs = spec.members.clone();
        let picked = &row[spec.position - 1];
        if picked == &self.alternate {
            refs.push(spec.replacement.clone());
        }
        let mut choices: BTreeMap<&String, Vec<&String>> = BTreeMap::new();
        let mut known = vec![Names::new()];
        let mut transferred = false;
        for g in &spec.groups {
            let group: Names = g.members.iter().cloned().collect();
            if group.is_subset(&added) {
                choices.entry(&g.goal).or_default().extend(&g.refs);
                refs.extend(g.refs.iter().cloned());
                transferred |= g.transfer;
            }
            if !g.transfer {
                known.push(group);
            }
        }
        let (source, steps) = &spec.routes[route];
        refs.push(spec.preparation.clone());
        refs.push(source.clone());
        let mut cautions = json!({});
        for (name, id, note) in &spec.cautions {
            if added.contains(name) {
                refs.push(id.clone());
                cautions[id] = json!(note);
            }
        }
        let mut quotes = json!({});
        for r in refs {
            quotes[&r] = self.items[&r]["quote"].clone();
        }
        let mut quantity = json!({});
        for (i, name) in row.iter().enumerate() {
            quantity[name] = json!(format!("q{}>0", i + 1));
        }
        let distance = |g: &Names| g.symmetric_difference(&added).count();
        let d = known.iter().map(distance).min().unwrap_or(0);
        let closest:Vec<_>=known.iter().filter(|g|distance(g)==d).map(|g|json!({
           "加组":g,"增":added.difference(g).collect::<Vec<_>>(),"删":g.difference(&added).collect::<Vec<_>>() })).collect();
        let mut gaps = spec.gaps.clone();
        if !added.is_empty() {
            gaps.push(spec.extra_gap.clone());
        }
        if transferred {
            gaps.push(spec.transfer_gap.clone());
        }
        let kind = if transferred {
            "跨方假说"
        } else if d > 0 {
            "多支合用假说"
        } else if added.is_empty() {
            "原方含替位"
        } else {
            "明文单支加法"
        };
        let follow = spec
            .review
            .as_ref()
            .map(|id| self.items[id]["quote"].clone())
            .unwrap_or_else(|| json!(spec.missing));
        Ok(
            json!({"药位":row,(&spec.display[4]):picked,"分类":kind,"治法":self.items[&spec.method]["object"],
          "加法依据":choices,"方后次序":steps,"复察":follow,
          "量域":quantity,"缺证":gaps,"本草待核":cautions,(&spec.display[5]):screening(row)?,
          "最近制本":self.nearest(row),(&spec.display[6]):closest,"原句":quotes}),
        )
    }

    pub fn query(&self, request: &Value) -> Result<Value> {
        let q: Query = serde_json::from_value(request.clone())?;
        if q.counterexample {
            ensure!(
                request.as_object().is_some_and(|o| o.len() == 1),
                "三位反例须单独查询"
            );
            return self.counterexample();
        }
        let candidates = self.search(&q)?;
        let spec = &self.spec;
        let heats = expand(&q.heat, &spec.heat, &spec.open)?;
        let dry = expand(&q.dry, &spec.binary, &spec.open)?;
        let thirsty = expand(&q.thirst, &spec.binary, &spec.open)?;
        let aversion = expand(&q.aversion, &spec.binary, &spec.open)?;
        let mut histories = vec![];
        let mut plans = json!({});
        let mut paths = BTreeMap::new();
        let mut common: Option<BTreeSet<usize>> = None;
        let mut losses = Vec::<(Names, usize)>::new();
        for h in heats {
            for &d in &dry {
                for &t in &thirsty {
                    let mut facts = vec![h];
                    if d == spec.binary[0] {
                        facts.push(spec.fields[1].as_str())
                    }
                    if t == spec.binary[0] {
                        facts.push(spec.fields[2].as_str())
                    }
                    let proof: Vec<_> = spec
                        .branches
                        .iter()
                        .map(String::as_str)
                        .filter(|r| {
                            list(&self.items[*r]["conditions"])
                                .iter()
                                .all(|cond| cond.as_str().is_some_and(|s| facts.contains(&s)))
                        })
                        .collect();
                    for &a in &aversion {
                        let mut ids = BTreeSet::new();
                        let mut missing = BTreeSet::new();
                        if proof.is_empty() {
                            for (field, absent) in [
                                (spec.fields[0].as_str(), h == spec.heat_miss),
                                (spec.fields[1].as_str(), d == spec.binary[1]),
                                (spec.fields[2].as_str(), t == spec.binary[1]),
                            ] {
                                if absent {
                                    missing.insert(field);
                                }
                            }
                        } else {
                            if candidates.is_empty() {
                                missing.insert("单支不能同时覆盖所给目标");
                            }
                            for (i, row) in candidates.iter().enumerate() {
                                let blocked: Names = row
                                    .iter()
                                    .filter(|m| q.exclude.contains(*m))
                                    .cloned()
                                    .collect();
                                if !blocked.is_empty() {
                                    if let Some((_, count)) =
                                        losses.iter_mut().find(|(m, _)| *m == blocked)
                                    {
                                        *count += 1
                                    } else {
                                        losses.push((blocked, 1));
                                    }
                                    continue;
                                }
                                if q.review && spec.review.is_none() {
                                    missing.insert("缺少明文服后复察");
                                    continue;
                                }
                                let next = paths.len() + 1;
                                if let std::collections::btree_map::Entry::Vacant(e) =
                                    paths.entry((i, a))
                                {
                                    plans[next.to_string()] = self.detail(row, a)?;
                                    e.insert(next);
                                }
                                let idx = paths[&(i, a)];
                                ids.insert(idx);
                            }
                            if ids.is_empty() && missing.is_empty() {
                                missing.insert("外给排除后无候选");
                            }
                        }
                        if let Some(shared) = &mut common {
                            shared.retain(|i| ids.contains(i));
                        } else {
                            common = Some(ids.clone());
                        }
                        histories.push(json!({(&spec.display[0]):h,(&spec.display[1]):d,(&spec.display[2]):t,(&spec.display[3]):a,"方证":proof,"方案号":ids,"缺项":missing}));
                    }
                }
            }
        }
        let mut quotes = json!({});
        for r in &spec.evidence {
            quotes[r] = self.items[r]["quote"].clone();
        }
        let mut goals = vec![];
        for g in &spec.groups {
            if q.goals.contains(&g.goal) && !goals.contains(&&g.goal) {
                goals.push(&g.goal);
            }
        }
        let mut contrast = spec.remarks.clone();
        for (key, id) in &spec.references {
            contrast[key] = self.items[id]["quote"].clone();
        }
        Ok(json!({"范围":spec.notice,"同词异方":contrast,
            "加法目标":goals,"累用":q.cumulative,(&spec.display[7]):q.transfer,"须明文复察":q.review,
            "外给排除":q.exclude,"受排除的行次":losses,"共同方案号":common,"可能方案号":(1..=paths.len()).collect::<Vec<_>>(),
            "解释":histories,"方案":plans,"依据":quotes,"反查制本数":self.versions.iter().len()}))
    }

    /// 保留角色和次序，逐对取投影，合回时不借用表外的药位。
    fn counterexample(&self) -> Result<Value> {
        let mut triples = vec![];
        for v in self
            .versions
            .iter()
            .filter(|v| list(&v["slots"]).len() == 3)
        {
            let term = |i: usize| -> Result<_> {
                Ok((
                    v["slots"][i]["material"].as_str().context("药目")?,
                    v["slots"][i]["role"].as_str().context("角色")?,
                ))
            };
            triples.push((&v["locations"][1], [term(0)?, term(1)?, term(2)?]));
        }
        let rows: BTreeSet<_> = triples.iter().map(|(_, r)| *r).collect();
        let example = &self.spec.counter;
        let fake = example
            .target
            .each_ref()
            .map(|x| (x.as_str(), self.spec.member.as_str()));
        let mut windows = json!({});
        for key in ["1", "2", "3", "12", "13", "23"] {
            let witnesses: Vec<_> = triples
                .iter()
                .filter(|(_, r)| {
                    key.bytes().all(|n| {
                        let i = (n - b'1') as usize;
                        r[i] == fake[i]
                    })
                })
                .map(|(id, _)| *id)
                .collect();
            ensure!(!witnesses.is_empty(), "缺局部见证 {key}");
            windows[key] = json!(witnesses);
        }
        let pairs = |i: usize, j: usize| rows.iter().map(|r| (r[i], r[j])).collect::<BTreeSet<_>>();
        let (ab, bc, ac) = (pairs(0, 1), pairs(1, 2), pairs(0, 2));
        let mut joined = BTreeSet::new();
        for &(a, b) in &ab {
            for &(y, c) in &bc {
                if b == y && ac.contains(&(a, c)) {
                    joined.insert([a, b, c]);
                }
            }
        }
        ensure!(
            joined.contains(&fake) && !rows.contains(&fake),
            "三位错配不再成立"
        );
        let steps: Vec<_> = example
            .steps
            .iter()
            .map(|r| &self.items[r]["quote"])
            .collect();
        let stop = &self.items[&example.result];
        let n = 1usize
            .checked_shl(example.guards.len() as u32)
            .context("复察项超出机器字长")?;
        let review: Vec<_> = (0..n)
            .map(|mask| {
                let mut record = json!({});
                for (i, field) in example.guards.iter().rev().enumerate() {
                    record[field] = json!(mask & (1 << i) != 0);
                }
                record["有据后件"] = if mask == n - 1 {
                    json!([stop["object"]])
                } else {
                    json!([])
                };
                record
            })
            .collect();
        Ok(
            json!({"三位制本数":triples.len(),"互异药列":rows.len(),"两两合回":joined.len(),
                 "错列":fake.map(|x|x.0),"局部见证":windows,"先后":steps,
                 "方证":self.items[&example.condition]["conditions"],"复察":review}),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn all_goals_and_exclusions() -> Result<()> {
        let s = Composition::load(Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap())?;
        for (cumulative, transfer, total) in [
            (false, false, 12),
            (false, true, 14),
            (true, false, 64),
            (true, true, 128),
        ] {
            let mut all = BTreeSet::new();
            for mask in 0..32 {
                let goals = s
                    .spec
                    .groups
                    .iter()
                    .filter(|g| !g.transfer)
                    .enumerate()
                    .filter_map(|(i, g)| (mask & (1 << i) != 0).then_some(g.goal.clone()))
                    .collect();
                for row in s.search(&Query {
                    goals,
                    cumulative,
                    transfer,
                    ..Default::default()
                })? {
                    assert_eq!(s.nearest(&row)["药列键"], json!(["WB01B.36"]));
                    assert!(all.insert(row));
                }
            }
            assert_eq!(all.len(), total);
        }
        let out = s.query(&json!({"goals":["宣肺气"],"exclude":["杏仁"],"transfer":true}))?;
        assert_eq!(list(&out["可能方案号"]).len(), 4);
        assert_eq!(out["共同方案号"], json!([]));
        assert_eq!(s.query(&json!({"review":true}))?["可能方案号"], json!([]));
        assert_eq!(s.counterexample()?["两两合回"], 72);
        Ok(())
    }
}
