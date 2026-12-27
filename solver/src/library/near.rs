//! 在全部允许外给项上求各具名分支的极小支持。查询时扣除已有项，再按同一列核对。
use super::*;
type Input = Vec<i64>;
type Antichain = Vec<Input>;

#[derive(Default)]
struct Trie {
    end: bool,
    children: HashMap<i64, Trie>,
}
impl Trie {
    fn covers(&self, xs: &[i64]) -> bool {
        self.end
            || xs.iter().enumerate().any(|(i, x)| {
                self.children
                    .get(x)
                    .is_some_and(|node| node.covers(&xs[i + 1..]))
            })
    }
    fn insert(&mut self, xs: &[i64]) {
        let mut n = self;
        for &x in xs {
            n = n.children.entry(x).or_default();
        }
        n.end = true;
    }
}

fn minimal(mut sets: Antichain) -> Antichain {
    if sets.len() < 2 {
        return sets;
    }
    sets.sort_unstable_by(|a, b| a.len().cmp(&b.len()).then(a.cmp(b)));
    sets.dedup();
    if sets[0].len() == sets.last().unwrap().len() {
        return sets;
    }
    let mut trie = Trie::default();
    sets.retain(|s| {
        if trie.covers(s) {
            false
        } else {
            trie.insert(s);
            true
        }
    });
    sets
}

fn join(body: &[i64], columns: &HashMap<i64, Antichain>) -> Antichain {
    let mut order = body.to_vec();
    if order.iter().any(|x| columns[x].is_empty()) {
        return vec![];
    }
    // 同一组上游条件可能同时给出多个前件。分支数相同的前件先合并，避免保留可删的交叉组合。
    let sizes: Vec<_> = order.iter().map(|k| columns[k].len()).collect();
    order.sort_by_key(|k| {
        let n = columns[k].len();
        (n > 1 && sizes.iter().filter(|v| **v == n).count() == 1, n)
    });
    let mut prefix = vec![vec![]];
    for k in order {
        let factor = &columns[&k];
        if factor.is_empty() {
            return vec![];
        }
        if factor[0].is_empty() {
            continue;
        }
        let mut products = vec![];
        for xs in prefix {
            if factor
                .iter()
                .any(|s| s.iter().all(|a| xs.binary_search(a).is_ok()))
            {
                products.push(xs);
            } else {
                for s in factor {
                    let mut pair = xs.clone();
                    pair.extend(s);
                    pair.sort_unstable();
                    pair.dedup();
                    products.push(pair);
                }
            }
        }
        prefix = minimal(products);
    }
    prefix
}

struct Branch {
    j: usize,
    target: i64,
    option: Option<usize>,
    refs: Vec<String>,
}
pub(super) struct Supports {
    text: Map<String, Vec<Branch>>,
    raw: Map<usize, Antichain>,
}
impl Supports {
    fn build(lib: &Library) -> Result<Self> {
        let mut text = Map::<String, Vec<Branch>>::new();
        let mut goals = Rules::new();
        let mut terms = Ids::new();
        for (name, paths) in &lib.routes {
            for r in paths {
                let key = lib.basis(r)?;
                if key["role"] != "text" {
                    continue;
                }
                let refs = key["basis"]
                    .as_array()
                    .context("缺依据")?
                    .iter()
                    .filter(|v| v["layer"] == lib.settings.source_layer)
                    .map(|v| v["id"].as_str().unwrap().to_owned())
                    .collect();
                text.entry(name.clone()).or_default().push(Branch {
                    j: r.law,
                    target: r.target,
                    option: r.option,
                    refs,
                });
                goals.insert(r.law);
                terms.extend(&lib.laws[r.law].0);
            }
        }
        // 只取能正向推出用方前件的律。全部拒绝和其他律仍参与后面的同史试验。
        let mut upstream = Rules::new();
        loop {
            let n = terms.len();
            for &j in &lib.active {
                let Law(xs, h, _, _) = &lib.laws[j];
                if terms.contains(h) {
                    upstream.insert(j);
                    terms.extend(xs);
                }
            }
            if terms.len() == n {
                break;
            }
        }
        let mut columns: HashMap<i64, Antichain> = terms
            .iter()
            .map(|&x| {
                (
                    x,
                    if lib.background.contains(&x) {
                        vec![vec![]]
                    } else if lib.external.contains(&x) {
                        vec![vec![x]]
                    } else {
                        vec![]
                    },
                )
            })
            .collect();
        loop {
            let mut changed = false;
            for &j in &upstream {
                let Law(xs, h, _, _) = &lib.laws[j];
                let mut supports = join(xs, &columns);
                let current = columns.get_mut(h).unwrap();
                supports.extend(current.iter().cloned());
                let merged = minimal(supports);
                if merged != *current {
                    *current = merged;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        let raw = goals
            .into_iter()
            .map(|j| (j, join(&lib.laws[j].0, &columns)))
            .collect();
        Ok(Self { text, raw })
    }
}

#[derive(Default)]
struct Checks {
    index: HashMap<Input, usize>,
    trials: Vec<Value>,
    used: Rules,
}
impl Checks {
    fn check(
        &mut self,
        lib: &Library,
        facts: &Ids,
        add: &Input,
        b: &Branch,
    ) -> Result<(usize, bool)> {
        let i = if let Some(&i) = self.index.get(add) {
            i
        } else {
            let input = facts.iter().copied().chain(add.iter().copied()).collect();
            let row = lib.run(&input, &Ids::new(), None);
            self.used.extend(&row.trace);
            for reason in row.data["reasons"].as_array().into_iter().flatten() {
                if let Some(j) = reason["law"].as_u64() {
                    self.used.insert(j as usize);
                }
            }
            let mut test = project(&row.data, &["status", "trace", "available"]);
            test["add"] = json!(add);
            if !row.ok() {
                test["reasons"] = row.data["reasons"].clone();
            }
            let i = self.trials.len();
            self.trials.push(test);
            self.index.insert(add.clone(), i);
            i
        };
        let t = &self.trials[i];
        let ok = t["status"] == "model"
            && b.option.is_none_or(|id| {
                t["available"][id.to_string()]
                    .as_array()
                    .is_some_and(|v| v.contains(&json!(b.target)))
            });
        Ok((i, ok))
    }
}

impl Library {
    fn support_index(&self) -> Result<&Supports> {
        if self.supports.get().is_none() {
            let index = Supports::build(self)?;
            let _ = self.supports.set(index);
        }
        self.supports.get().context("缺用方条件索引")
    }

    pub fn near(&self, facts: &Ids, menu: &Ids, formula: Option<&str>) -> Result<Value> {
        ensure!(
            facts
                .union(menu)
                .all(|x| self.external.contains(x) && !self.background.contains(x)),
            "给证或菜单含非外给项或固定量"
        );
        ensure!(
            formula.is_none_or(|name| !name.trim().is_empty()),
            "方名不能为空"
        );
        let base = self.run(facts, &Ids::new(), None);
        let mut out = json!({"format":"application.near/1","profile":self.settings.profile,"facts":facts,"menu":menu,
          "formula":formula,"base":base.data,"status":base.data["status"],"current":[],"forms":[],"trials":[],"limit":self.settings.near_limit});
        let mut audit = Certificate {
            used: base.fired.clone(),
            terms: &self.background | facts,
            options: base.choices.keys().copied().collect(),
        };
        if !base.ok() {
            audit.annotate(self, &mut out)?;
            return Ok(out);
        }
        let index = self.support_index()?;
        let mut checks = Checks::default();
        let mut forms = vec![];
        let mut current = vec![];
        let mut used_support = Ids::new();
        for (name, branches) in &index.text {
            if formula.is_some_and(|s| s != "*" && self.norm(s) != name) {
                continue;
            }
            let mut accepted = Map::<Input, Rules>::new();
            let mut paths = vec![];
            let mut outside_menu = false;
            for b in branches {
                audit.used.insert(b.j);
                audit.options.extend(b.option);
                let mut additions = vec![];
                for xs in &index.raw[&b.j] {
                    if xs.iter().all(|x| facts.contains(x) || menu.contains(x)) {
                        additions.push(xs.iter().copied().filter(|x| !facts.contains(x)).collect());
                    }
                }
                let mut sets = vec![];
                let mut blocked = vec![];
                let mut minimum = None;
                for add in minimal(additions) {
                    let (i, ok) = checks.check(self, facts, &add, b)?;
                    used_support.extend(&add);
                    if ok {
                        minimum.get_or_insert(add.len());
                        accepted.entry(add).or_default().insert(b.j);
                        sets.push(i);
                    } else {
                        blocked.push(i);
                    }
                }
                let missing: Ids = self.laws[b.j]
                    .0
                    .iter()
                    .copied()
                    .filter(|x| !base.known.contains(x))
                    .collect();
                let direct = if sets.is_empty() {
                    let xs = missing.iter().copied().collect();
                    let (i, ok) = checks.check(self, facts, &xs, b)?;
                    outside_menu |= ok;
                    Some((i, ok))
                } else {
                    None
                };
                let status = match minimum {
                    Some(0) => "current",
                    Some(_) => "reachable",
                    None if direct.unwrap().1 => "outside_menu",
                    None => "blocked",
                };
                paths.push(json!({"law":b.j,"target":b.target,"option":b.option,"refs":b.refs,"missing":missing,"status":status,
                    "minimum":minimum,"sets":sets,"blocked":blocked,"direct":direct.map(|x|x.0)}));
            }
            let keys = minimal(accepted.keys().cloned().collect());
            let minimum = keys.first().map(Vec::len);
            let status = match minimum {
                Some(0) => "current",
                Some(_) => "reachable",
                None if outside_menu => "outside_menu",
                None => "blocked",
            };
            if minimum == Some(0) {
                current.push(name);
            }
            let sets: Vec<_> = keys
                .iter()
                .map(|s| json!({"add":s,"laws":accepted[s],"trial":checks.index[s]}))
                .collect();
            forms.push(
                json!({"name":name,"minimum":minimum,"sets":sets,"branches":paths,"status":status}),
            );
        }
        forms.sort_by(|a, b| {
            a["minimum"]
                .as_u64()
                .unwrap_or(u64::MAX)
                .cmp(&b["minimum"].as_u64().unwrap_or(u64::MAX))
                .then(a["name"].as_str().cmp(&b["name"].as_str()))
        });
        out["current"] = json!(current);
        out["forms"] = Value::Array(forms);
        out["trials"] = Value::Array(checks.trials);
        audit.used.extend(checks.used);
        audit.terms.extend(used_support);
        audit.annotate(self, &mut out)?;
        Ok(out)
    }

    pub fn verify_near(
        &self,
        facts: &Ids,
        menu: &Ids,
        formula: Option<&str>,
        answer: &Value,
    ) -> Result<()> {
        ensure!(
            self.near(facts, menu, formula)? == *answer,
            "补证组、同史核验或出处与原问题不合"
        );
        self.verify_row(facts, &answer["base"])?;
        for t in answer["trials"].as_array().context("缺补证试验")? {
            let add = Ids::deserialize(&t["add"])?;
            let all = facts | &add;
            let row = self.solve(&all)?;
            self.verify_row(&all, &row)?;
            ensure!(
                t["status"] == row["status"]
                    && t["trace"] == row["trace"]
                    && t["available"] == row["available"]
                    && t.get("reasons") == row.get("reasons"),
                "补证见证不合"
            );
        }
        Ok(())
    }
}
