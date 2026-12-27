//! 末端的局部充分条件。外给、上游推导及原有路径不变。
use super::*;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    facts: Vec<i64>,
    choices: Vec<String>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Table {
    reading: String,
    terminal_modes: Set<String>,
    anchors: Vec<Anchor>,
    choices: Map<String, Choice>,
    endpoints: Vec<Endpoint>,
    conditional_notes: Vec<Note>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Anchor {
    law: usize,
    body: Ids,
    head: i64,
    role: String,
}
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Choice {
    replace: i64,
    requires: Ids,
    anchor: Option<usize>,
    refs: Vec<String>,
    reading: String,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Endpoint {
    law: usize,
    source: String,
    choices: Vec<String>,
    label_slot: usize,
    version_line: Option<usize>,
}
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Note {
    laws: Vec<usize>,
    refs: Vec<String>,
    note: String,
}

struct Patch<'a> {
    endpoint: &'a Endpoint,
    head: i64,
    id: Option<usize>,
    needs: Ids,
    basis: Vec<&'a str>,
}

impl Table {
    fn patches<'a>(&'a self, lib: &Library, chosen: &Set<String>) -> Result<Vec<Patch<'a>>> {
        ensure!(self.reading == lib.settings.profile, "转用条件与读法不合");
        ensure!(
            chosen.iter().all(|k| self.choices.contains_key(k)),
            "未登记的对应"
        );
        let mut anchored = Rules::new();
        for a in &self.anchors {
            ensure!(
                anchored.insert(a.law) && lib.active.contains(&a.law),
                "重复或未启用的依据律 {}",
                a.law
            );
            let Law(xs, h, _, _) = &lib.laws[a.law];
            ensure!(
                *h == a.head && xs.iter().copied().collect::<Ids>() == a.body,
                "原律前件或后件改变 {}",
                a.law
            );
        }
        let mut terminals = Ids::new();
        let mut views = vec![];
        let mut next = lib.laws.len();
        let mut enabled = Set::new();
        for ep in &self.endpoints {
            ensure!(anchored.contains(&ep.law), "缺末端原律");
            let Law(xs, h, _, _) = &lib.laws[ep.law];
            let h = *h;
            ensure!(
                h > 0
                    && terminals.insert(h)
                    && self
                        .terminal_modes
                        .contains(lib.atom(h)?[0].as_str().context("无语气")?)
                    && !lib.shared.contains(&h)
                    && [h, -h].iter().all(|a| !lib.external.contains(a)
                        && !lib.background.contains(a)
                        && !lib.fan.contains_key(a))
                    && !lib.options.values().any(|o| o.trigger.abs() == h
                        || o.members.iter().any(|(a, b)| a.abs() == h || b.abs() == h)),
                "后件 {} 不是独立的正面末端",
                h
            );
            ensure!(
                lib.laws[ep.law].refs().any(|s| s == ep.source),
                "依据不属于末端律"
            );
            let original = lib.item(&ep.source)?;
            let mut needs = xs.iter().copied().collect::<Ids>();
            let mut basis = vec![];
            let mut slots = Ids::new();
            for name in &ep.choices {
                enabled.insert(name);
                let c = self.choices.get(name).context("未定义的末端对应")?;
                ensure!(
                    xs.contains(&c.replace)
                        && lib.external.contains(&c.replace)
                        && lib
                            .settings
                            .observations
                            .contains(lib.atom(c.replace)?[0].as_str().context("缺原条件种类")?)
                        && slots.insert(c.replace)
                        && !c.requires.is_empty()
                        && !c.requires.contains(&c.replace)
                        && c.refs.contains(&ep.source),
                    "替代条件未限定到原句"
                );
                for k in &c.refs {
                    let src = lib.item(k)?;
                    ensure!(
                        src["book"] == original["book"]
                            && src["chapter"] == original["chapter"]
                            && src["clause"] == original["clause"]
                            && !src["clause"].is_null(),
                        "跨条对应 {k}"
                    );
                }
                if let Some(j) = c.anchor {
                    ensure!(
                        anchored.contains(&j)
                            && c.requires.contains(&lib.laws[j].1)
                            && lib.laws[j].refs().any(|r| c.refs.iter().any(|s| r == s)),
                        "对应缺原条推导"
                    );
                }
                ensure!(
                    c.requires
                        .iter()
                        .all(|a| xs.contains(a) || c.anchor.is_some_and(|j| lib.laws[j].1 == *a)),
                    "替代所需项未见于原条件或指定判断"
                );
                if chosen.contains(name) {
                    needs.remove(&c.replace);
                    needs.extend(&c.requires);
                    basis.push(name.as_str());
                }
            }
            ensure!(
                !needs.is_empty()
                    && lib
                        .options
                        .values()
                        .all(|o| o.members.iter().all(|(a, _)| !needs.contains(a)))
                    && basis
                        .iter()
                        .all(|k| self.choices[*k].requires.is_subset(&needs)),
                "替代条件互相删除"
            );
            let id = if basis.is_empty() {
                None
            } else {
                next += 1;
                Some(next - 1)
            };
            views.push(Patch {
                endpoint: ep,
                head: h,
                id,
                needs,
                basis,
            });
        }
        ensure!(
            enabled.len() == self.choices.len()
                && views
                    .iter()
                    .all(|p| p.needs.iter().all(|x| !terminals.contains(&x.abs())))
                && lib
                    .active
                    .iter()
                    .all(|j| !terminals.contains(&-lib.laws[*j].1)),
            "对应未接入、末端被回用或有反向后件"
        );
        Ok(views)
    }
}

impl Library {
    // 末端既不驱动原律，也不参与析取，原列求解时的队列顺序可重用。
    fn extended_row(&self, base: &Row, patches: &[Patch]) -> Result<Value> {
        let mut known = &self.background | &Ids::deserialize(&base.data["input"])?;
        let mut fired = base.fired.clone();
        let mut trace = vec![];
        let queue: Vec<_> = known
            .iter()
            .copied()
            .chain(base.trace.iter().map(|&j| self.laws[j].1))
            .collect();
        for a in queue {
            for &j in self.fan.get(&a).into_iter().flatten() {
                let Law(xs, h, _, _) = &self.laws[j];
                if *h != 0 && xs.iter().all(|x| known.contains(x)) && known.insert(*h) {
                    trace.push(j);
                }
            }
            for p in patches {
                if let Some(id) = p.id
                    && p.needs.contains(&a)
                    && p.needs.is_subset(&known)
                {
                    fired.insert(id);
                    if known.insert(p.head) {
                        trace.push(id);
                    }
                }
            }
        }
        // 另一方向只在已求出的原闭包上查前件。相等才允许沿用其余条件。
        let mut expected = base.known.clone();
        for p in patches {
            if let Some(id) = p.id {
                let hit = p.needs.is_subset(&base.known);
                ensure!(fired.contains(&id) == hit, "末端触发不合");
                if hit {
                    expected.insert(p.head);
                }
            }
        }
        ensure!(known == expected, "改变了末端之外的判断");
        let mut result = base.data.clone();
        result["fired"] = json!(fired);
        result["trace"] = json!(trace);
        if base.ok() {
            let model = Ids::deserialize(&base.data["model"])?;
            let full = &model | &known;
            ensure!(self.legal(&full), "末端改变绑定");
            result["model"] = json!(full);
        }
        Ok(result)
    }

    pub fn transfer(&self, req: &Value) -> Result<Value> {
        let Request { facts, choices } = Request::deserialize(req)?;
        let given: Ids = facts.iter().copied().collect();
        let chosen: Set<_> = choices.iter().cloned().collect();
        ensure!(
            given.len() == facts.len() && chosen.len() == choices.len(),
            "输入或对应重复"
        );
        ensure!(
            given.is_subset(&self.external) && given.is_disjoint(&self.background),
            "给证超过原外给域"
        );
        let table = Table::deserialize(crate::config::json("transfer.json")?)?;
        let patches = table.patches(self, &chosen)?;
        let base = self.run(&given, &Ids::new(), None);
        let extended = self.extended_row(&base, &patches)?;
        let mut audit = Certificate {
            terms: &self.background | &given,
            used: base.fired.clone(),
            options: base.choices.keys().copied().collect(),
        };
        let mut added = vec![];
        let mut branches = vec![];
        let mut versions = vec![];
        let mut notes = vec![];
        let mut explanations = vec![];
        let mut extra_sources = Set::new();
        let mut hits = base.fired.clone();
        for p in &patches {
            let ep = p.endpoint;
            let j = ep.law;
            let original = self.item(&ep.source)?;
            let book = ep.source.get(..2).context("分书编号")?;
            let term = self.atom(p.head)?;
            let name = term[ep.label_slot].as_str().context("末端没有名称")?;
            let line = ep
                .version_line
                .unwrap_or(original["line"].as_u64().context("条文行")? as usize);
            let old = base.fired.contains(&j);
            let firing = p.id.is_some() && p.needs.is_subset(&base.known);
            let new = base.ok() && firing && !base.known.contains(&p.head);
            let evidence: Map<_, _> = p.basis.iter().map(|&k| (k, &table.choices[k])).collect();
            for spec in evidence.values() {
                extra_sources.extend(spec.refs.iter().map(String::as_str));
            }
            audit.used.insert(j);
            audit.terms.extend(&p.needs);
            let mut record = json!({"law":j,"rule":p.id,"target":p.head,"term":term,"book":book,"line":line,
                "name":name,"basis":evidence,"source":ep.source,"needs":p.needs,
                "missing":&p.needs-&base.known,"original_missing":self.laws[j].0.iter().copied().filter(|x|!base.known.contains(x)).collect::<Ids>(),
                "original":old,"fired":firing,"added":new,"version":null});
            if firing {
                hits.insert(j);
            }
            if base.ok() && (old || firing) && ep.version_line.is_some() {
                let catalog = Versions::load(&self.root)?;
                let v = catalog.get(book, line)?;
                let selector = v["selector"].as_i64().context("制本选择号")?;
                ensure!(
                    v["name"] == name
                        && self
                            .selectors
                            .get(&selector)
                            .is_some_and(|s| s == self.norm(name))
                        && v["conditions"]
                            .as_array()
                            .context("方证条件")?
                            .iter()
                            .any(|c| c["id"] == ep.source && c["local"] == true),
                    "末端与制本未同条相接"
                );
                let trial = audit.row(self, &(&given | &Set::from([selector])), &Ids::new(), None);
                let attempt = self.extended_row(&trial, &patches)?;
                let mut item = project(
                    &v,
                    &[
                        "book",
                        "line",
                        "name",
                        "id",
                        "selector",
                        "slots",
                        "post",
                        "same_name",
                        "gaps",
                    ],
                );
                item["law"] = json!(j);
                item["base"] = trial.data;
                item["extended"] = attempt;
                if item["extended"]["status"] == "model" {
                    let model = Ids::deserialize(&item["extended"]["model"])?;
                    ensure!(
                        model.contains(&p.head) && model.contains(&selector),
                        "末端与制本不能同取"
                    );
                    item["review"] = catalog.review(book, line, &v["candidate"], &model)?;
                }
                record["version"] = json!(versions.len());
                versions.push(item);
            }
            if new {
                added.push(record.clone());
            }
            branches.push(record);
        }
        if base.ok() {
            for a in &table.anchors {
                if !hits.contains(&a.law) {
                    continue;
                }
                let id = if base.fired.contains(&a.law) {
                    a.law
                } else {
                    patches
                        .iter()
                        .find(|p| p.endpoint.law == a.law)
                        .and_then(|p| p.id)
                        .context("末端缺依据")?
                };
                explanations.push(json!({"role":a.role,"law":a.law,"rule":id,"target":a.head,"term":self.atom(a.head)?}));
            }
            for note in &table.conditional_notes {
                if note.laws.iter().all(|j| hits.contains(j)) {
                    extra_sources.extend(note.refs.iter().map(String::as_str));
                    notes.push(note);
                }
            }
        }
        let mut result = json!({"format":"application.transfer/1","profile":table.reading,"choices":chosen,
            "facts":given,"status":base.data["status"],"base":base.data,"extended":extended,"added":added,
            "branches":branches,"versions":versions,"judgments":explanations,"notes":notes});
        audit.annotate(self, &mut result)?;
        for k in extra_sources {
            if result["sources"].get(k).is_none() {
                result["sources"][k] = self.item(k)?;
                result["references"][k] = self.origin(k)?;
            }
        }
        for p in &patches {
            if let Some(id) = p.id {
                let original = &self.laws[p.endpoint.law];
                let refs: Set<_> = original
                    .refs()
                    .chain(
                        p.basis
                            .iter()
                            .flat_map(|k| table.choices[*k].refs.iter().map(String::as_str)),
                    )
                    .collect();
                result["rules"][id.to_string()] = json!({"kind":original.2,"body":p.needs,"head":p.head,"refs":refs,
                    "original":p.endpoint.law,"choices":p.basis});
            }
        }
        Ok(result)
    }

    pub fn verify_transfer(&self, req: &Value, res: &Value) -> Result<()> {
        ensure!(self.transfer(req)? == *res, "局部转用与原问题不合");
        let facts = Ids::deserialize(&req["facts"])?;
        let mut rows = vec![(&res["base"], &res["extended"], facts.clone())];
        for v in res["versions"].as_array().context("制本试验")? {
            let selector = v["selector"].as_i64().context("制本号")?;
            rows.push((&v["base"], &v["extended"], &facts | &Set::from([selector])));
        }
        for (base, extended, input) in rows {
            self.verify_row(&input, base)?;
            let mut live = &input | &self.background;
            for j in Vec::<usize>::deserialize(&extended["trace"])? {
                let rule = &res["rules"][j.to_string()];
                let body = Ids::deserialize(&rule["body"])?;
                let h = rule["head"].as_i64().context("后件")?;
                ensure!(
                    h != 0 && body.is_subset(&live) && live.insert(h),
                    "扩展列第 {j} 步不能重放"
                );
            }
            if extended["status"] == "model" {
                let mut model = Ids::deserialize(&base["model"])?;
                for b in res["branches"].as_array().context("分支")? {
                    if !b["rule"].is_null() && Ids::deserialize(&b["needs"])?.is_subset(&live) {
                        model.insert(b["target"].as_i64().context("末端")?);
                    }
                }
                ensure!(
                    live.is_subset(&model) && json!(model) == extended["model"],
                    "差量超出末端"
                );
            }
        }
        Ok(())
    }
}

#[cfg(test)]
pub(super) fn check_examples(db: &Library) -> Result<()> {
    let drink = Set::from([56591, 56864, 56865]);
    let joints = Set::from([49494, 55882, 55883, 55884, 55885]);
    let joined = Set::from([
        35020, 51454, 51738, 51739, 51740, 51741, 51742, 55882, 55883, 55884, 55885,
    ]);
    let names = ["同句湿蕴", "舌目与湿热", "寒战与经络"];
    for (facts, choices, ends, line) in [
        (&drink, &names[..1], vec![56867], 884),
        (&joints, &names[1..], vec![55879, 51885], 781),
        (&joined, &names[1..], vec![55879, 51885], 781),
    ] {
        let req = json!({"facts":facts,"choices":choices});
        let mut answer = db.transfer(&req)?;
        db.verify_transfer(&req, &answer)?;
        let before = Ids::deserialize(&answer["base"]["model"])?;
        let after = Ids::deserialize(&answer["extended"]["model"])?;
        assert_eq!(&after - &before, ends.into_iter().collect());
        assert!(before.is_subset(&after));
        assert!(after.is_disjoint(&Set::from([56868, 55880, 55881])));
        assert_eq!(answer["versions"][0]["line"], line);
        assert_eq!(answer["versions"][0]["extended"]["status"], "model");
        if facts == &drink {
            assert!(before.is_superset(&Set::from([
                56863, 56866, 56349, 56869, 56880, 56881, -56882
            ])));
            assert!(!after.contains(&56875));
        }
        assert_eq!(
            !answer["notes"].as_array().unwrap().is_empty(),
            facts == &joined
        );
        for &x in facts {
            let r = db.transfer(&json!({"facts":facts-&Set::from([x]),"choices":choices}))?;
            assert_eq!(r["added"], json!([]));
        }
        for &x in choices {
            let subset = choices.iter().filter(|&&v| v != x).collect::<Vec<_>>();
            let r = db.transfer(&json!({"facts":facts,"choices":subset}))?;
            assert_eq!(r["added"], json!([]));
        }
        answer["extended"]["model"] = json!(before);
        assert!(db.verify_transfer(&req, &answer).is_err());
        assert_eq!(db.solve(facts)?, answer["base"]);
    }
    let already = db.transfer(&json!({"facts":[56591,56864,56865,56868],"choices":names}))?;
    assert_eq!(already["added"], json!([]));
    assert_eq!(already["versions"][0]["line"], 884);
    let conflict = db.transfer(&json!({"facts":[56591,56864,56865,35121],"choices":names}))?;
    assert_eq!(
        conflict["versions"][0]["extended"]["status"],
        "incompatible"
    );
    let req = json!({"facts":[56591,56864,56865,3289,48727],"choices":names});
    let incompatible = db.transfer(&req)?;
    assert_eq!(incompatible["status"], "incompatible");
    assert_eq!(incompatible["added"], json!([]));
    db.verify_transfer(&req, &incompatible)?;
    for x in [56349, 56868] {
        let r = db.transfer(&json!({"facts":[x],"choices":names}))?;
        assert_eq!(r["added"], json!([]));
    }
    let config = crate::config::json("transfer.json")?;
    let picks = names.iter().map(|s| s.to_string()).collect();
    let mut table = Table::deserialize(config)?;
    table
        .choices
        .get_mut(names[0])
        .unwrap()
        .requires
        .insert(721);
    assert!(table.patches(db, &picks).is_err());
    let mut table = Table::deserialize(config)?;
    table
        .choices
        .get_mut(names[1])
        .unwrap()
        .refs
        .push("WB02K.1@5".to_string());
    assert!(table.patches(db, &picks).is_err());
    let mut table = Table::deserialize(config)?;
    table.anchors[0].head = 56868;
    assert!(table.patches(db, &picks).is_err());
    let mut table = Table::deserialize(config)?;
    table.endpoints[0].law = 41082;
    assert!(table.patches(db, &picks).is_err());
    Ok(())
}
