//! 外给、正向闭包、真析取和撤项。否定文字与省去某个文字分别处理。
use super::*;

pub(super) struct Row {
    pub data: Value,
    pub known: Ids,
    pub fired: Rules,
    pub trace: Vec<usize>,
    pub choices: Map<usize, Vec<i64>>,
}
impl Row {
    pub fn ok(&self) -> bool {
        self.data["status"] == "model"
    }
    pub fn family(&self, scope: Option<&Ids>) -> Option<Family> {
        if !self.ok() {
            return None;
        }
        let visible = |x: &i64| scope.is_none_or(|s| s.contains(&x.abs()));
        let mut must: Ids = self.known.iter().copied().filter(visible).collect();
        let mut may = must.clone();
        may.extend(self.choices.values().flatten().copied().filter(visible));
        let hit: Map<usize, Vec<i64>> = self
            .choices
            .iter()
            .filter(|(_, xs)| xs.iter().all(|x| visible(x) && !must.contains(x)))
            .map(|(&i, xs)| (i, xs.clone()))
            .collect();
        must.extend(hit.values().filter(|xs| xs.len() == 1).map(|xs| xs[0]));
        Some(Family { must, may, hit })
    }
}

#[derive(Serialize)]
pub(super) struct Family {
    pub must: Ids,
    pub may: Ids,
    pub hit: Map<usize, Vec<i64>>,
}
impl Family {
    pub fn avoid(&self, drop: &Ids) -> Option<Ids> {
        let left = &self.may - drop;
        (self.must.is_subset(&left)
            && self
                .hit
                .values()
                .all(|xs| xs.iter().any(|x| left.contains(x))))
        .then_some(left)
    }
    pub fn outside(src: Option<&Self>, dst: Option<&Self>) -> Option<Ids> {
        let src = src?;
        let Some(dst) = dst else {
            return Some(src.may.clone());
        };
        if !src.may.is_subset(&dst.may) {
            return Some(src.may.clone());
        }
        dst.must
            .iter()
            .map(|&x| Set::from([x]))
            .chain(dst.hit.values().map(|v| v.iter().copied().collect()))
            .find_map(|drop| src.avoid(&drop))
    }
}
pub(super) fn shrink<T: Ord + Copy>(xs: &Set<T>, fails: impl Fn(&Set<T>) -> bool) -> Set<T> {
    let mut out = xs.clone();
    for &x in xs {
        out.remove(&x);
        if !fails(&out) {
            out.insert(x);
        }
    }
    out
}

impl Library {
    pub(super) fn legal(&self, facts: &Ids) -> bool {
        let mut recipe = None;
        let mut orders = Set::new();
        let mut days = Map::<&str, Ids>::new();
        for &x in facts {
            if facts.contains(&-x) {
                return false;
            }
            if x < 0 {
                continue;
            }
            let t = &self.atoms[x as usize];
            match t[0].as_str() {
                Some("formulation") => {
                    if recipe.is_some_and(|r| r != &t[1]) {
                        return false;
                    }
                    recipe = Some(&t[1]);
                }
                Some("before") => {
                    let a = t[1].to_string();
                    let b = t[2].to_string();
                    if orders.contains(&(b.clone(), a.clone())) {
                        return false;
                    }
                    orders.insert((a, b));
                }
                Some("time") => {
                    let Some(attrs) = t[1].as_array() else {
                        continue;
                    };
                    let get = |name: &str| attrs.iter().find(|p| p[0] == name).map(|p| &p[1]);
                    if !matches!(
                        get("op").and_then(Value::as_str),
                        Some("day_in" | "day_number" | "day_index" | "course_day" | "day_choice")
                    ) {
                        continue;
                    }
                    let anchor = get("anchor")
                        .and_then(Value::as_str)
                        .unwrap_or("illness_onset");
                    let xs: Ids = if let Some(list) = get("days")
                        .or_else(|| get("choices"))
                        .and_then(Value::as_array)
                    {
                        list.iter().filter_map(Value::as_i64).collect()
                    } else {
                        get("value")
                            .or_else(|| get("day"))
                            .and_then(Value::as_i64)
                            .into_iter()
                            .collect()
                    };
                    let domain = days
                        .entry(anchor)
                        .and_modify(|d| d.retain(|v| xs.contains(v)))
                        .or_insert(xs);
                    if domain.is_empty() {
                        return false;
                    }
                }
                _ => {}
            }
        }
        true
    }

    pub fn solve(&self, facts: &Ids) -> Result<Value> {
        for &x in facts {
            self.atom(x)?;
        }
        Ok(self.run(facts, &Ids::new(), None).data)
    }

    pub(super) fn run(&self, facts: &Ids, omit: &Ids, selected: Option<&Rules>) -> Row {
        let enabled = |j: &usize| selected.is_none_or(|ids| ids.contains(j));
        let mut known = &self.background | facts;
        let mut queue: VecDeque<_> = known.iter().copied().collect();
        let mut fired = Rules::new();
        let mut trace = vec![];
        while let Some(x) = queue.pop_front() {
            for &j in self.fan.get(&x).into_iter().flatten() {
                if fired.contains(&j) || !enabled(&j) {
                    continue;
                }
                let Law(body, h, _, _) = &self.laws[j];
                if !body.iter().all(|y| known.contains(y)) {
                    continue;
                }
                fired.insert(j);
                if *h != 0 && known.insert(*h) {
                    queue.push_back(*h);
                    trace.push(j);
                }
            }
        }
        let mut reasons = vec![];
        for &j in &fired {
            if self.laws[j].1 == 0 {
                reasons.push(json!({"kind":"denial","law":j}));
            }
        }
        for &x in &known {
            if x > 0 && known.contains(&-x) {
                reasons.push(json!({"kind":"opposite","atom":x}));
            }
        }
        for x in known.intersection(omit) {
            reasons.push(json!({"kind":"absent","literal":x}));
        }
        for x in known.difference(&self.fixed) {
            if self.shared.contains(&x.abs()) {
                reasons.push(json!({"kind":"fixed","literal":x}));
            }
        }
        if reasons.is_empty() && !self.legal(&known) {
            reasons.push(json!({"kind":"binding"}));
        }
        let mut choices = Map::new();
        for (&i, o) in &self.options {
            if !enabled(&o.denial) || !known.contains(&o.trigger) {
                continue;
            }
            let xs: Vec<_> = o
                .members
                .iter()
                .filter(|&&(a, b)| {
                    !known.contains(&b) && !known.contains(&-a) && !omit.contains(&a)
                })
                .map(|p| p.0)
                .collect();
            if xs.is_empty() {
                reasons.push(json!({"kind":"no_member","option":i}));
            }
            choices.insert(i, xs);
        }
        let mut data =
            json!({"input":facts,"omit":omit,"trace":trace,"fired":fired,"available":choices});
        if reasons.is_empty() {
            let mut model = known.clone();
            let mut chosen = Map::new();
            for (&i, xs) in &choices {
                let a = xs
                    .iter()
                    .copied()
                    .find(|a| model.contains(a))
                    .unwrap_or(xs[0]);
                model.insert(a);
                chosen.insert(i, a);
            }
            data["status"] = json!("model");
            data["model"] = json!(model);
            data["chosen"] = json!(chosen);
        } else {
            data["status"] = json!("incompatible");
            data["reasons"] = json!(reasons);
        }
        Row {
            data,
            known,
            fired,
            trace,
            choices,
        }
    }

    fn support(&self, row: &Row, facts: &Ids) -> (Ids, Rules) {
        let why = &row.data["reasons"][0];
        let mut pending = Ids::new();
        let mut used = Rules::new();
        match why["kind"].as_str() {
            Some("denial") => {
                let j = why["law"].as_u64().unwrap() as usize;
                used.insert(j);
                pending.extend(&self.laws[j].0);
            }
            Some("opposite") => {
                let x = why["atom"].as_i64().unwrap();
                pending.extend([x, -x]);
            }
            Some("absent" | "fixed") => {
                pending.insert(why["literal"].as_i64().unwrap());
            }
            Some("no_member") => {
                let o = &self.options[&(why["option"].as_u64().unwrap() as usize)];
                used.insert(o.denial);
                pending.insert(o.trigger);
                for &(a, b) in &o.members {
                    pending.extend([-a, b]);
                }
            }
            _ => return (facts.clone(), row.trace.iter().copied().collect()),
        }
        for &j in row.trace.iter().rev() {
            let Law(xs, h, _, _) = &self.laws[j];
            if pending.remove(h) {
                pending.extend(xs);
                used.insert(j);
            }
        }
        (&pending & facts, used)
    }
}

#[derive(Default)]
pub(super) struct Certificate {
    pub terms: Ids,
    pub used: Rules,
    pub options: Rules,
}
impl Certificate {
    pub fn row(&mut self, lib: &Library, facts: &Ids, omit: &Ids, selected: Option<&Rules>) -> Row {
        let row = lib.run(facts, omit, selected);
        self.terms.extend(facts);
        self.terms.extend(omit);
        self.used.extend(&row.fired);
        self.options.extend(row.choices.keys());
        row
    }
    pub fn trial(&mut self, lib: &Library, facts: &Ids, omit: &Ids) -> Result<Row> {
        let mut row = self.row(lib, facts, omit, None);
        if row.ok() {
            return Ok(row);
        }
        let small = shrink(&lib.support(&row, facts).0, |s| {
            !lib.run(s, omit, None).ok()
        });
        let proof = self.row(lib, &small, omit, None);
        ensure!(!proof.ok(), "缩小条件后反证失效");
        let necessary = lib.support(&proof, &small).1;
        let groups = &lib.groups;
        let initial = necessary.iter().map(|j| groups.owners[j]).collect();
        let expand = |ids: &Rules| {
            ids.iter()
                .flat_map(|k| groups.rules[k].iter().copied())
                .collect::<Rules>()
        };
        let selected = shrink(&initial, |ids| {
            !lib.run(&small, omit, Some(&expand(ids))).ok()
        });
        let rules = expand(&selected);
        self.used.extend(&rules);
        let both = self.row(lib, &small, omit, Some(&rules));
        ensure!(!both.ok(), "分组后反证失效");
        let mut fixed_drops = Map::new();
        let mut drop_input = Map::new();
        for &x in &small {
            let fewer = &small - &Set::from([x]);
            let full = self.row(lib, &fewer, omit, None);
            let part = self.row(lib, &fewer, omit, Some(&rules));
            ensure!(full.ok() && part.ok(), "撤输入缺恢复见证");
            fixed_drops.insert(x, full.data);
            drop_input.insert(x, part.data);
        }
        let mut drop_group = Map::new();
        let mut origins = Map::new();
        let mut members = Map::new();
        for &k in &selected {
            let fewer = expand(&(&selected - &Set::from([k])));
            let recovered = self.row(lib, &small, omit, Some(&fewer));
            ensure!(recovered.ok(), "撤语义组缺恢复见证");
            drop_group.insert(k, recovered.data);
            members.insert(k, &groups.rules[&k]);
            if let Some(v) = groups.origins.get(&k) {
                origins.insert(k, v);
            }
        }
        row.data["core"] = json!({
           "full":{"proof":proof.data,"drop_input":fixed_drops},
           "grouped":{"proof":both.data,"groups":members,"origins":origins,"drop_input":drop_input,"drop_group":drop_group}
        });
        Ok(row)
    }

    pub fn annotate(mut self, lib: &Library, r: &mut Value) -> Result<()> {
        let mut rules = Map::new();
        let mut refs = Map::new();
        let mut sources = Map::new();
        let mut decisions = Map::new();
        let mut options = Map::new();
        for &i in &self.options {
            let opt = &lib.options[&i];
            self.used.insert(opt.denial);
            options.insert(i, &opt.raw);
            for &(a, b) in &opt.members {
                self.terms.extend([a, b]);
            }
        }
        for j in self.used {
            let law = &lib.laws[j];
            self.terms.extend(law.terms());
            let live: Vec<_> = law.refs().collect();
            rules.insert(
                j,
                json!({"body":law.0,"head":law.1,"kind":law.2,"refs":live}),
            );
            for k in live {
                if refs.contains_key(k) {
                    continue;
                }
                let origin = lib.origin(k)?;
                for key in origin["items"].as_array().context("出处分项")? {
                    let id = key.as_str().context("原文编号")?;
                    if sources.contains_key(id) {
                        continue;
                    }
                    let src = lib.item(id)?;
                    for rid in src["readings"].as_array().context("读法列表")? {
                        let name = rid.as_str().context("读法号")?;
                        decisions
                            .insert(name.to_owned(), lib.readings.get(name).context("缺读法")?);
                    }
                    sources.insert(id.to_owned(), src);
                }
                refs.insert(k, origin);
            }
        }
        let atoms = self
            .terms
            .iter()
            .map(|x| (x.abs(), &lib.atoms[x.unsigned_abs() as usize]))
            .collect::<Map<_, _>>();
        r["rules"] = serde_json::to_value(rules)?;
        r["references"] = serde_json::to_value(refs)?;
        r["sources"] = serde_json::to_value(sources)?;
        r["decisions"] = serde_json::to_value(decisions)?;
        r["options"] = serde_json::to_value(options)?;
        r["atoms"] = serde_json::to_value(atoms)?;
        Ok(())
    }
}
