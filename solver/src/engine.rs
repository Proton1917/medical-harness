//! 从原记录重建同诊、分家与复察的可行域。对每个命题分查有据、可行、必然。
use crate::{certificate, config, diagram, records, review, scheme, value::*};
use anyhow::{Context, Result, ensure};
use serde::Deserialize;
use serde_json::{Value, json};
use std::collections::HashMap;

fn forward(spec: &Value, given: &Set) -> Result<Object> {
    let mut facts: Object = given.iter().map(|k| (k.clone(), json!([k]))).collect();
    for entry in array(&spec["links"])? {
        let [x, y] = <[&str; 2]>::deserialize(entry)?;
        if facts.contains_key(x) && !facts.contains_key(y) {
            facts.insert(y.into(), json!([x]));
        }
    }
    for (k, r) in obj(&spec["rules"])? {
        let clauses = Vec::<Vec<&str>>::deserialize(&r["any"])?;
        if let Some(row) = clauses
            .iter()
            .find(|row| row.iter().all(|f| facts.contains_key(*f)))
        {
            facts.insert(k.clone(), json!(row));
        } else {
            let mut blocked = vec![];
            for body in &clauses {
                let Some(reason) = body
                    .iter()
                    .map(|t| opposite(t))
                    .find(|f| facts.contains_key(f))
                else {
                    blocked.clear();
                    break;
                };
                if !blocked.contains(&reason) {
                    blocked.push(reason);
                }
            }
            if !blocked.is_empty() || clauses.is_empty() {
                facts.insert(opposite(k), json!(blocked));
            }
        }
    }
    Ok(facts)
}

pub fn status(yes: bool, no: bool) -> &'static str {
    match (yes, no) {
        (true, true) => "未定",
        (true, false) => "必然",
        (false, true) => "排除",
        (false, false) => "相抵",
    }
}

/// 在未代入给证的图上作限制。各节点的可达值由子节点向上计算。
struct Domain<'a> {
    order: Vec<&'a str>,
    nodes: Vec<[usize; 3]>,
    root: usize,
}
impl<'a> Domain<'a> {
    fn read(cert: &'a Value) -> Result<Self> {
        Ok(Self {
            order: list(&cert["order"])?,
            nodes: Deserialize::deserialize(&cert["nodes"])?,
            root: number(&cert["domain"])?,
        })
    }
    fn reaches(&self, items: &Set) -> Vec<bool> {
        let gates: Vec<_> = self
            .order
            .iter()
            .map(|&x| (!items.contains(x), !items.contains(&opposite(x))))
            .collect();
        let mut r = vec![false, true];
        for &[i, l, h] in &self.nodes {
            let (low, high) = gates[i];
            r.push((low && r[l]) || (high && r[h]));
        }
        r
    }
    fn find(&self, items: &Set) -> Option<Set> {
        let live = self.reaches(items);
        let mut u = self.root;
        if !live[u] {
            return None;
        }
        let mut witness: Set = items
            .iter()
            .filter(|t| !t.starts_with('!'))
            .cloned()
            .collect();
        while u > 1 {
            let [i, l, h] = self.nodes[u - 2];
            let t = self.order[i];
            if !items.contains(&opposite(t)) && live[h] {
                witness.insert(t.into());
                u = h;
            } else {
                u = l;
            }
        }
        Some(witness)
    }
}

fn withdraw(spec: &Value, given: &Set, answers: &Object, facts: &Object) -> Result<Value> {
    let base = diagram::compile_spec(spec, &Set::new())?;
    certificate::check_diagram(spec, &Set::new(), &base)?;
    let domain = Domain::read(&base)?;
    let mut out = json!({});
    for f in given {
        let mut sub = given.clone();
        sub.remove(f);
        let labels = forward(spec, &sub)?;
        let live = domain.reaches(&sub);
        let mut different = Object::new();
        for (k, r) in answers {
            let [_, y, n] = <[usize; 3]>::deserialize(&base["queries"][k])?;
            let old = &r["status"];
            let new = status(live[y], live[n]);
            let (from, to) = (facts.contains_key(k), labels.contains_key(k));
            if old != new || from != to {
                different.insert(k.clone(), json!([old, new, from, to]));
            }
        }
        out[f] = different.into();
    }
    Ok(out)
}

fn conflict(spec: &Value, given: &Set, replay: Option<&Value>) -> Result<Value> {
    if let Some(t) = given
        .iter()
        .find(|t| !t.starts_with('!') && given.contains(&opposite(t)))
    {
        return Ok(json!({"kind":"同一坐标肯否相抵","core":[t,opposite(t)]}));
    }
    let base = match replay {
        Some(rec) => rec["conflict"]["base"].clone(),
        None => diagram::compile_spec(spec, &Set::new())?,
    };
    certificate::check_diagram(spec, &Set::new(), &base)?;
    let d = Domain::read(&base)?;
    let mut core = given.clone();
    for t in given {
        core.remove(t);
        if d.find(&core).is_some() {
            core.insert(t.clone());
        }
    }
    ensure!(d.find(&core).is_none(), "冲突核有解");
    let mut drops = Object::new();
    for t in &core {
        let mut partial = core.clone();
        partial.remove(t);
        let row = json!(d.find(&partial).context("冲突核非极小")?);
        let model = certificate::evaluate(spec, &Set::new(), &base["order"], &row)?;
        ensure!(
            partial
                .iter()
                .all(|x| model.contains(atom(x)) != x.starts_with('!')),
            "缺撤项见证"
        );
        drops.insert(t.clone(), row);
    }
    Ok(json!({"kind":"读法与输入相抵","core":core,"deletion":drops,"base":base}))
}

fn report(spec: &Value, given: &Set, cert: &Value, trace: bool) -> Result<Value> {
    let facts = forward(spec, given)?;
    let mut answers = Object::new();
    let mut models = HashMap::new();
    for (k, r) in obj(&cert["queries"])? {
        if spec["rules"][k]["kind"] == "约束" {
            continue;
        }
        let [_, yes, no] = <[usize; 3]>::deserialize(r)?;
        let state = status(yes != 0, no != 0);
        let derived = facts.contains_key(k);
        ensure!(
            (!derived || state == "必然") && (!facts.contains_key(&opposite(k)) || state == "排除"),
            "正向与补全相抵 {k}"
        );
        let mut answer = json!({"status":state,"derived":derived});
        for (direction, root, value) in [("for", yes, true), ("against", no, false)] {
            let filling = diagram::witness(cert, root)?;
            ensure!(filling.is_null() == (root == 0), "见证缺失");
            if root != 0 {
                let model = match models.entry(root) {
                    std::collections::hash_map::Entry::Vacant(entry) => entry.insert(
                        certificate::evaluate(spec, given, &cert["order"], &filling)?,
                    ),
                    std::collections::hash_map::Entry::Occupied(entry) => entry.into_mut(),
                };
                ensure!(model.contains(k) == value, "原条件回代不符 {k}");
            }
            answer[direction] = filling;
        }
        answers.insert(k.clone(), answer);
    }
    let (mut common, mut possible, mut positive, mut blocked) =
        (vec![], vec![], vec![], Object::new());
    for (k, p) in obj(&spec["plans"])? {
        if answers[k]["status"] == "必然" {
            common.push(k);
        }
        if !answers[k]["for"].is_null() {
            possible.push(k);
        }
        if facts.contains_key(string(&p["positive"])?) {
            positive.push(k);
            let bans: Vec<_> = list(&p["blocks"])?
                .into_iter()
                .filter(|t| facts.contains_key(*t))
                .collect();
            if !bans.is_empty() {
                blocked.insert(k.clone(), json!(bans));
            }
        }
    }
    let names: Vec<_> = obj(&spec["rules"])?
        .iter()
        .filter(|(k, r)| r["kind"] == "决定投影" && answers[*k]["status"] == "必然")
        .map(|(_, r)| &r["title"])
        .collect();
    let verdict = if !common.is_empty() {
        "有共同决定"
    } else {
        match string(&answers["noAction"]["status"])? {
            "必然" => "各解释均无通过所列审查的决定",
            "排除" => "逐份有据，不能共选",
            _ => "部分解释无据或受阻",
        }
    };
    let mut result = json!({"status":verdict,"common":common,"possible":possible,"names":names,"positive":positive,"blocked":blocked});
    if trace {
        result["withdraw"] = withdraw(spec, given, &answers, &facts)?;
    }
    result["answers"] = answers.into();
    result["proof"] = facts.into();
    Ok(result)
}

fn trial(
    spec: &Value,
    case: &Value,
    joint: bool,
    given: &Set,
    replay: Option<&Value>,
) -> Result<Value> {
    let cert = match replay {
        Some(x) => x["certificate"].clone(),
        None => diagram::compile_spec(spec, given)?,
    };
    certificate::check_diagram(spec, given, &cert)?;
    let mut result = if cert["domain"] == 0 {
        json!({"status":"相抵","conflict":conflict(spec,given,replay)?})
    } else {
        let mut r = report(spec, given, &cert, joint && flag(case, "trace")?)?;
        if joint {
            let inputs = strings(&spec["inputs"])?;
            let menu = case
                .get("menu")
                .map(strings)
                .transpose()?
                .unwrap_or_else(|| inputs.clone());
            ensure!(menu.is_subset(&inputs), "补证菜单越界");
            let mut supplement = Object::new();
            for name in optional(case, "supplement")? {
                ensure!(r["answers"].get(&name).is_some(), "补证问题未列 {name}");
                let basis = match replay {
                    Some(e) => e["supplements"][&name]["family"].clone(),
                    None => diagram::supplements(&cert, &name, &menu)?["family"].clone(),
                };
                certificate::check_supplements(&cert, &name, &menu, &basis)?;
                supplement.insert(name, diagram::describe(&cert, &basis)?);
            }
            r["supplements"] = supplement.into();
        }
        r
    };
    result["models"] = diagram::volume(&cert)?.into();
    result["certificate"] = cert;
    Ok(result)
}

fn combine(views: &[&Value], key: &str, intersection: bool) -> Result<Value> {
    let mut values = strings(&views[0][key])?;
    for view in views.iter().skip(1) {
        let given = strings(&view[key])?;
        if intersection {
            values.retain(|x| given.contains(x));
        } else {
            values.extend(given);
        }
    }
    Ok(json!(values))
}

fn derive(case: &Value, replay: Option<&Value>) -> Result<Value> {
    let cfg = scheme::data()?;
    let group = string(&cfg["joint"])?;
    let schools = list(&cfg["schools"])?;
    ensure!(schools.contains(&group), "缺少联合口径");
    let prepared = records::prepare(case)?;
    let (row, prior) = (&prepared["row"], &prepared["prior"]);
    let phase = string(&prepared["phase"])?;
    flag(case, "trace")?;
    let given = strings(&row["facts"])?;
    let (mut families, mut valid, mut invalid) = (Object::new(), vec![], vec![]);
    let mut active = Set::new();
    for (name, options) in scheme::readings(case)? {
        let old = replay.map(|o| &o["readings"][&name]);
        let main = scheme::specification(case, phase, &options, group)?;
        let mut views = Object::new();
        for &school in &schools {
            let separate;
            let joint = school == group;
            let spec = if joint {
                &main
            } else {
                separate = scheme::specification(case, phase, &options, school)?;
                &separate
            };
            let mut v = trial(spec, case, joint, &given, old.map(|o| &o["views"][school]))?;
            if !joint {
                v["local_rules"] = Value::Object(
                    obj(&spec["rules"])?
                        .iter()
                        .filter(|(k, r)| main["rules"].get(*k) != Some(*r))
                        .map(|(k, r)| (k.clone(), r.clone()))
                        .collect(),
                );
            }
            if v["status"] != "相抵" {
                active.extend(
                    strings(&v["positive"])?
                        .into_iter()
                        .filter(|k| cfg["versions"].get(k).is_some()),
                );
            }
            views.insert(school.to_string(), v);
        }
        let mut family = json!({"scheme":scheme::stamp(&main,&options)?});
        let singles = views
            .iter()
            .filter(|(k, _)| k.as_str() != group)
            .map(|(_, v)| v)
            .collect::<Vec<_>>();
        if !singles.is_empty() && singles.iter().all(|v| v["status"] != "相抵") {
            family["across_sources"] = json!({"names":combine(&singles,"names",true)?,"common":combine(&singles,"common",true)?});
        }
        if !prior.is_null() {
            let base = scheme::build(string(&cfg["first"])?, &options, group)?;
            let r = trial(
                &base,
                prior,
                true,
                &strings(&row["prior"]["facts"])?,
                old.map(|o| &o["as_of_first"]),
            )?;
            active.extend(optional(&r, "positive")?);
            family["as_of_first"] = r;
        }
        let current = &views[group];
        if current["status"] != "相抵" {
            valid.push(name.clone());
            for (k, r) in obj(&cfg["after"])? {
                if current["proof"].get(string(&r["trigger"])?).is_some() {
                    active.insert(k.clone());
                }
            }
        } else {
            invalid.push(name.clone());
        }
        family["views"] = views.into();
        families.insert(name, family);
    }
    let mut out = json!({"format":"medical-harness.application/1","case":case,"record":row,
          "feasible":valid,"inconsistent":invalid});
    if !valid.is_empty() {
        let views: Vec<_> = valid.iter().map(|k| &families[k]["views"][group]).collect();
        out["common"] = combine(&views, "common", true)?;
        out["possible"] = combine(&views, "possible", false)?;
        out["shared_names"] = combine(&views, "names", true)?;
    }
    out["readings"] = families.into();
    if !active.is_empty() || case.get("review").is_some() {
        out["review"] = review::attach(&out, &active)?;
    }
    if row.get("records").is_some() && config::json("records.json")?["protocol"]["later"] == phase {
        out["exposure"] = records::amounts(row)?;
    }
    Ok(out)
}

pub fn solve(case: &Value) -> Result<Value> {
    derive(case, None)
}
pub fn verify(case: &Value, data: &Value) -> Result<()> {
    ensure!(
        data.get("case") == Some(case) && data["readings"].is_object(),
        "要求完整的同一病历结果"
    );
    ensure!(
        derive(case, Some(data))? == *data,
        "答案、出处、审查或证书不符"
    );
    Ok(())
}
