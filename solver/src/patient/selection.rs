//! 原条、补充对应与同名制本各自保留。只把已定位到原药列的正据送入审方。
use crate::{Solver, adjust, assembly, config, distance, materia, scheme, value::*};
use anyhow::{Result, ensure};
use serde_json::{Value, json};
use std::collections::BTreeMap;

#[derive(Default)]
struct Selection {
    parts: Object,
    unresolved: Vec<Value>,
    negatives: Vec<Value>,
}
fn key(book: &str, line: usize) -> String {
    format!("{book}/{line}")
}

impl Selection {
    fn attach(&mut self, row: &Value, basis: Value, blocked: bool, uncertain: bool) -> Result<()> {
        let name = string(&row["name"])?;
        if row["line"].is_null() {
            self.unresolved
                .push(json!({"name":name,"basis":basis,"blocked":blocked,"pending":uncertain}));
            return Ok(());
        }
        let (book, line) = (string(&row["book"])?, number(&row["line"])?);
        let part = self.parts.entry(key(book, line)).or_insert_with(
            || json!({"book":book,"line":line,"name":name,"sources":[],"blocks":[],"pending":[]}),
        );
        ensure!(part["name"] == name, "同处制本名称不符 {book} {line}");
        let slot = if blocked {
            "blocks"
        } else if uncertain {
            "pending"
        } else {
            "sources"
        };
        part[slot].as_array_mut().unwrap().push(basis);
        Ok(())
    }
    fn library(&mut self, source: &Value, cfg: &Value) -> Result<()> {
        let reader = &source["result"];
        let scope = strings(&cfg["primary_links"])?;
        let eligible = strings(&cfg["consult_names"])?;
        let refusal = strings(&cfg["inspect_only"])?;
        let Some(forms) = reader["forms"].as_object() else {
            return Ok(());
        };
        for (id, form) in forms {
            for branch in array(&form["routes"])? {
                if !array(&branch["missing"])?.is_empty() {
                    continue;
                }
                let role = string(&branch["role"])?;
                let name = form["versions"][0]["name"]
                    .as_str()
                    .or(cfg["interpret_names"][id].as_str())
                    .unwrap_or(id);
                let mut basis = json!({"via":"library","name":name,"law":branch["law"],"status":branch["status"],
                                     "sources":branch["basis"],"role":role});
                if refusal.contains(role) {
                    if branch["status"] != "blocked" {
                        self.negatives.push(basis);
                    }
                    continue;
                }
                if !eligible.contains(role) {
                    continue;
                }
                let mut placed = false;
                for v in array(&form["versions"])? {
                    let local = array(&branch["basis"])?.iter().any(|b| {
                        b["id"].as_str().is_some_and(|k| {
                            v["links"][k].as_str().is_some_and(|l| scope.contains(l))
                        })
                    });
                    if !local {
                        continue;
                    }
                    let trial = number(&branch["versions"][number(&v["id"])?.to_string()])?;
                    basis["trial"] = trial.into();
                    self.attach(
                        v,
                        basis.clone(),
                        reader["trials"][trial]["status"] != "model"
                            || branch["status"] == "blocked",
                        branch["status"] != "forced",
                    )?;
                    placed = true;
                }
                if !placed {
                    self.unresolved.push(basis);
                }
            }
        }
        Ok(())
    }

    fn charts(&mut self, laboratory: &Value) -> Result<()> {
        if let Some(study) = laboratory.get("application") {
            let cfg = scheme::data()?;
            let joint = string(&cfg["joint"])?;
            for (reading, f) in obj(&study["readings"])? {
                let v = &f["views"][joint];
                if v["status"] == "相抵" {
                    continue;
                }
                for id in list(&v["positive"])? {
                    let Some(row) = cfg["versions"].get(id) else {
                        continue;
                    };
                    let info = &study["review"]["versions"][id];
                    let basis = json!({"via":"application","reading":reading,"id":id,
                        "review":info["gates"][reading],"blocks":v["blocked"][id]});
                    let record = json!({"book":row[0],"line":row[1],"name":row[2]});
                    self.attach(
                        &record,
                        basis,
                        v["blocked"].get(id).is_some(),
                        !list(&study["common"])?.contains(&id),
                    )?;
                }
            }
        }
        for (topic, table) in obj(&laboratory["conditions"])? {
            for r in array(&table["routes"])? {
                if r["matched"] != true {
                    continue;
                }
                let basis = json!({"via":topic,"id":r["id"],"needs":r["needs"],"goals":r["goals"],
                    "parts":r["parts"],"base":r["base"],"blocks":r["blocked"],
                    "uncertain":r["uncertain_blocks"],"checks":r["checks"],"sources":r["sources"]});
                self.attach(
                    r,
                    basis,
                    !array(&r["blocked"])?.is_empty(),
                    !array(&r["uncertain_blocks"])?.is_empty(),
                )?;
            }
        }
        for r in array(&laboratory["transfer"]["added"])? {
            if let Some(v) = r.get("version").and_then(Value::as_u64) {
                let t = &laboratory["transfer"]["versions"][v as usize];
                let basis = json!({"via":"transfer","id":r["source"],"law":r["law"],"rule":r["rule"],"needs":r["needs"],"mapping":r["basis"]});
                self.attach(r, basis, t["extended"]["status"] != "model", false)?;
            }
        }
        Ok(())
    }

    fn review(&mut self, solver: &Solver, facts: &Set, exclude: &Set) -> Result<()> {
        let recipes = solver.versions()?;
        for (id, r) in &mut self.parts {
            let book = string(&r["book"])?;
            let line = number(&r["line"])?;
            let v = recipes.get(book, line)?;
            ensure!(r["name"] == v["name"], "指向另一制本 {id}");
            let adjustment =
                adjust::query(recipes, &json!({"book":book,"line":line,"facts":facts}))?;
            let changed = adjustment["matched"]
                .as_array()
                .is_some_and(|s| !s.is_empty());
            let ingredients = if changed {
                array(&adjustment["slots"])?
                    .iter()
                    .map(|s| Ok(string(&s["material"])?.to_owned()))
                    .collect::<Result<Vec<_>>>()?
            } else {
                distance::members(&v)?
            };
            let excluded = ingredients
                .iter()
                .filter(|x| exclude.contains(*x))
                .collect::<Vec<_>>();
            let screened = materia::screening(&ingredients)?;
            let post: Vec<_> = array(&v["post"])?
                .iter()
                .map(|x| json!({"id":x["id"],"quote":x["quote"]}))
                .collect();
            let opposed: Vec<_> = self
                .negatives
                .iter()
                .filter(|x| x["name"] == r["name"])
                .collect();
            let blocked = !array(&r["blocks"])?.is_empty()
                || !excluded.is_empty()
                || adjustment["status"] == "相抵";
            let pending = array(&r["sources"])?.is_empty()
                || !array(&r["pending"])?.is_empty()
                || !opposed.is_empty()
                || !array(&screened)?.is_empty();
            let classification = if blocked {
                "受阻"
            } else if pending {
                "待核"
            } else {
                "有据"
            };
            r["status"] = classification.into();
            r["id"] = v["id"].clone();
            r["reference"] = json!({"slots":v["slots"],"post":post,"gaps":v["gaps"],"ratios":v["ratios"],"same_name":v["same_name"]});
            r["ingredients"] = json!(ingredients);
            r["review"] = json!({"excluded":excluded,"pairs":screened,"opposed":opposed});
            r["changed"] = changed.into();
            r["adjustment"] = adjustment;
        }
        Ok(())
    }

    fn composition(&self, solver: &Solver, cfg: &Value, exclude: &Set) -> Result<Value> {
        let mut sets = BTreeMap::<String, Set>::new();
        let mut parents = Set::new();
        for (id, row) in &self.parts {
            if row["status"] != "有据"
                || row["changed"] == true
                || row["adjustment"]["complete"] == false
            {
                continue;
            }
            let mut demands = Set::new();
            for src in array(&row["sources"])? {
                if let (Some(book), Some(line)) =
                    (src["base"]["book"].as_str(), src["base"]["line"].as_u64())
                {
                    parents.insert(key(book, line as usize));
                }
                if let Some(gs) = src["goals"].as_array() {
                    for g in gs {
                        demands.insert(format!("{}/{}", string(&src["via"])?, string(g)?));
                    }
                }
            }
            if demands.is_empty() {
                demands.insert(id.clone());
            }
            sets.insert(id.clone(), demands);
        }
        sets.retain(|id, _| !parents.contains(id));
        if sets.len() < 2 {
            return Ok(Value::Null);
        }
        let mut versions = json!({});
        let mut needs = BTreeMap::<String, Vec<Vec<String>>>::new();
        for (id, goals) in &sets {
            let r = &self.parts[id];
            versions[id] = json!({"book":r["book"],"line":r["line"]});
            for g in goals {
                needs.entry(g.clone()).or_default().push(vec![id.clone()]);
            }
        }
        let request = json!({"worlds":[{"id":"同诊并取","needs":needs}],"versions":versions,"exclude":exclude});
        Ok(
            json!({"assumption":cfg["inference"]["juxtapose"],"scope":cfg["inference"]["operands"],
                  "request":request,"answer":assembly::query(solver.versions()?,&request)?}),
        )
    }
}

pub(super) fn select(solver: &Solver, laboratory: &Value, facts: &Set, q: &Value) -> Result<Value> {
    let cfg = config::json("patient.json")?;
    let mut selected = Selection::default();
    selected.library(&laboratory["library"], cfg)?;
    selected.charts(laboratory)?;
    let exclude = optional(q, "exclude")?;
    selected.review(solver, facts, &exclude)?;
    let combination = selected.composition(solver, cfg, &exclude)?;
    Ok(
        json!({"versions":selected.parts,"unlocated":selected.unresolved,"negative":selected.negatives,"combination":combination}),
    )
}
