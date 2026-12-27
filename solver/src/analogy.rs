//! 案组只用当诊签名比较。固定候选之后，再读原选、药列与加减。
use anyhow::{Context, Result, ensure};
use serde::Deserialize;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

type Facts = BTreeSet<String>;
#[derive(Deserialize)]
struct Profile {
    facts: Facts,
    group: String,
    removal: Option<String>,
}
#[derive(Deserialize)]
struct Index {
    allowed: Facts,
    implications: BTreeMap<String, String>,
    profiles: BTreeMap<String, Profile>,
    pools: BTreeMap<String, String>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Input {
    facts: Facts,
}

fn opposite(x: &str) -> String {
    x.strip_prefix('!')
        .map(str::to_owned)
        .unwrap_or_else(|| format!("!{x}"))
}

impl Index {
    fn closure(&self, mut facts: Facts) -> Result<Facts> {
        for x in &facts {
            ensure!(
                self.allowed.contains(x.strip_prefix('!').unwrap_or(x)),
                "不在当诊签名中 {x}"
            );
        }
        loop {
            let before = facts.len();
            for (a, b) in &self.implications {
                if facts.contains(a) {
                    facts.insert(b.clone());
                }
            }
            if before == facts.len() {
                break;
            }
        }
        ensure!(
            facts.iter().all(|x| !facts.contains(&opposite(x))),
            "当诊输入正反相抵"
        );
        Ok(facts)
    }
    fn retrieve(&self, facts: &Facts) -> Result<Value> {
        let mut excluded = json!({});
        let mut dominated = json!({});
        let mut unknown = vec![];
        let mut groups: BTreeMap<_, BTreeMap<_, _>> =
            self.pools.keys().map(|k| (k, BTreeMap::new())).collect();
        for (id, profile) in &self.profiles {
            if let Some(reason) = &profile.removal {
                excluded[id] = json!(reason);
                continue;
            }
            let seen = self.closure(profile.facts.clone())?;
            let opposite_facts: Vec<_> = facts
                .iter()
                .filter(|x| seen.contains(&opposite(x)))
                .collect();
            let shared: Facts = facts.intersection(&seen).cloned().collect();
            if !opposite_facts.is_empty() {
                excluded[id] = json!(opposite_facts);
            } else if shared.is_empty() {
                unknown.push(id);
            } else {
                groups
                    .get_mut(&profile.group)
                    .context("检索层未登记")?
                    .insert(id, (seen, shared));
            }
        }
        let mut out = json!({});
        for (group, rows) in groups {
            let mut winners = vec![];
            for (id, (seen, shared)) in &rows {
                let better: Vec<_> = rows
                    .iter()
                    .filter_map(|(j, (_, more))| {
                        (shared.len() < more.len() && shared.is_subset(more)).then_some(j)
                    })
                    .collect();
                if !better.is_empty() {
                    dominated[*id] = json!(better);
                } else {
                    winners.push(json!({"案号":id,"同证":shared,
                    "原案未记":facts.difference(seen).collect::<Vec<_>>(),
                    "本诊未给":seen.difference(facts).collect::<Vec<_>>()}));
                }
            }
            out[&self.pools[group]] = json!(winners);
        }
        out["排除"] = excluded;
        out["同证被包含"] = dominated;
        out["未共享"] = json!(unknown);
        Ok(out)
    }
}

fn array(v: &Value) -> Result<&[Value]> {
    v.as_array().map(Vec::as_slice).context("配置须为数组")
}
fn assess(needs: &Value, facts: &Facts, index: &Index) -> Result<Value> {
    let wanted: Facts = serde_json::from_value(needs.clone())?;
    let (mut missing, mut opposed) = (vec![], vec![]);
    for x in wanted.difference(facts) {
        if index
            .closure(Facts::from([x.clone()]))?
            .iter()
            .any(|y| facts.contains(&opposite(y)))
        {
            opposed.push(x);
        } else {
            missing.push(x);
        }
    }
    Ok(json!({"未给":missing,"明反":opposed,"齐备":missing.is_empty()&&opposed.is_empty()}))
}

fn disclose(data: &Value, facts: &Facts, row: &mut Value, index: &Index) -> Result<()> {
    let id = row["案号"].as_str().context("案号")?.to_owned();
    let case = &data["cases"][&id];
    row.as_object_mut()
        .context("案组")?
        .extend(case.as_object().context("缺原案")?.clone());
    let names = array(&case["方名"])?;
    let drugs = &case["药位"];
    let full = !drugs.is_null() && drugs["明细"] == data["full"];
    let mut observed = BTreeMap::new();
    let mut extra = vec![];
    let mut raw = vec![];
    if let Some(items) = drugs["药位"].as_str() {
        for item in items.split_whitespace().filter(|x| *x != ".") {
            let (name, pos) = item.split_once(':').unwrap_or((item, ""));
            raw.push(name.split('（').next().unwrap_or_default());
            if pos.is_empty() {
                extra.push(name);
            } else {
                ensure!(
                    observed
                        .insert(pos.trim_start_matches('?'), (name, pos.starts_with('?')))
                        .is_none(),
                    "药位重复 {item}"
                );
            }
        }
    }
    extra.sort();
    let mut delta = json!({});
    for v in array(&data["versions"])? {
        if drugs.is_null() || !names.contains(&v["base"]) {
            continue;
        }
        let mut aligned = json!({});
        let (mut uncertain, mut missing) = (vec![], vec![]);
        for (key, orig) in v["slots"].as_object().context("制本原位")? {
            let name = observed.get(key.as_str()).map(|(s, _)| *s);
            aligned[key] = json!([orig, name]);
            if let Some((s, trial)) = observed.get(key.as_str()) {
                if *trial
                    || !s.starts_with(
                        orig.as_str()
                            .context("药位名")?
                            .split('（')
                            .next()
                            .unwrap_or_default(),
                    )
                {
                    uncertain.push(key);
                }
            } else {
                missing.push(key);
            }
        }
        missing.sort();
        uncertain.sort();
        delta[v["code"].as_str().context("制本键")?] = json!({"原位与案位":aligned,"待核身份":uncertain,
            "列外或待核":extra,"全列未见或待核":full.then_some(missing)});
    }
    row["制本差值"] = delta;
    let mut paths = json!({});
    for branch in array(&data["branches"])? {
        if !names.contains(&branch["base"]) {
            continue;
        }
        let mut result = assess(&branch["needs"], facts, index)?;
        result["禁例"] = branch["ban"].clone();
        paths[branch["path"].as_str().context("原支")?] = result;
    }
    let mut trial = vec![];
    for rule in array(&data["edits"])? {
        if !names.contains(&rule["base"]) || (!rule["case"].is_null() && rule["case"] != id) {
            continue;
        }
        let checked = assess(&rule["needs"], facts, index)?;
        let mut supports = vec![];
        for p in array(&rule["path"])? {
            if paths[p.as_str().context("加减支")?]["齐备"] == true {
                supports.push(p);
            }
        }
        let bans: Vec<_> = array(&data["branches"])?
            .iter()
            .filter(|b| b["base"] == rule["base"] && b["ban"] == true)
            .filter_map(|b| b["path"].as_str())
            .filter(|p| paths[*p]["齐备"] == true)
            .collect();
        let ok = full && !supports.is_empty() && bans.is_empty() && checked["齐备"] == true;
        let (mut present, mut add) = (vec![], vec![]);
        for m in array(&rule["add"])? {
            let drug = m.as_str().context("加味名")?;
            if raw.iter().any(|s| s.contains(drug)) {
                present.push(drug);
            } else {
                add.push(drug);
            }
        }
        let remove = rule
            .get("remove")
            .map(array)
            .transpose()?
            .unwrap_or_default();
        let missing: Vec<_> = remove
            .iter()
            .filter(|item| !raw.iter().any(|m| *item == *m))
            .collect();
        let ok = ok && missing.is_empty();
        trial.push(json!({"去味未核齐":missing,"试去药位":ok.then_some(remove),"依据":rule["source"],"原句":rule["quote"],"前件":rule["needs"],"核对":checked,
            "基方支":supports,"禁例支":bans,"原案已见":present,"试加药位":ok.then_some(add),"边界":rule["limit"]}));
    }
    row["本诊复核"] = json!({"各支":paths,"加减":trial});
    Ok(())
}

pub fn query(req: &Value) -> Result<Value> {
    let input: Input = serde_json::from_value(req.clone())?;
    let data = crate::config::json("analogy.json")?;
    let index = Index::deserialize(data)?;
    let facts = index.closure(input.facts)?;
    let mut result = index.retrieve(&facts)?;
    for group in index.pools.values() {
        for row in result[group].as_array_mut().context("检索层")? {
            disclose(data, &facts, row, &index)?;
        }
    }
    result["说明"] = data["notice"].clone();
    result["本诊"] = json!(facts);
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn only_first_visit() -> Result<()> {
        let q = query(&json!({"facts":["头痛","发热","汗出","恶风","鼻鸣","干呕"]}))?;
        assert_eq!(q["近案"][0]["案号"], "A03");
        assert!(q["近案"][0]["本诊复核"]["加减"][0]["试加药位"].is_null());
        let ties = query(&json!({"facts":["头痛","发热","!汗出","恶寒"]}))?;
        assert_eq!(array(&ties["近案"])?.len(), 2);
        assert_eq!(query(&json!({"facts":["脉沉"]}))?["近案"], json!([]));
        assert!(query(&json!({"facts":["自汗","!汗出"]})).is_err());
        assert!(query(&json!({"facts":["桂枝汤"]})).is_err());
        Ok(())
    }
}
