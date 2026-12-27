//! 固定制本后按同次观察判断方后分项。药名、时点、合取与选择关系由运行时表指定。
//! 药位操作按原段次序回放，另查同一阶段相反的终值要求。
use crate::versions::Versions;
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

fn list(x: &Value) -> Result<&[Value]> {
    x.as_array().map(Vec::as_slice).context("应为列表")
}
fn word(x: &Value) -> Result<&str> {
    x.as_str()
        .filter(|s| !s.trim().is_empty())
        .context("缺名称")
}
fn opposite(k: &str) -> String {
    k.strip_prefix('!')
        .map(str::to_owned)
        .unwrap_or_else(|| format!("!{k}"))
}
fn signed(x: &Value) -> Result<&str> {
    let s = word(x)?;
    ensure!(!s.starts_with("!!") && s != "!", "有号事实格式不合");
    Ok(s)
}

fn evidence<'a>(entry: &'a Value, given: &'a [Value]) -> Result<BTreeSet<&'a str>> {
    let mut facts = given.iter().map(signed).collect::<Result<BTreeSet<_>>>()?;
    let links = entry
        .get("links")
        .map(list)
        .transpose()?
        .unwrap_or_default();
    loop {
        let n = facts.len();
        for edge in links {
            let [a, b] = list(edge)? else {
                anyhow::bail!("须有明确对应方向")
            };
            if facts.contains(signed(a)?) {
                facts.insert(signed(b)?);
            }
        }
        if n == facts.len() {
            return Ok(facts);
        }
    }
}

// 外层任一满足即可。某一合取有明确相反项才排除，未问的一项不作相反证据。
fn evaluate(paths: &Value, facts: &BTreeSet<&str>) -> Result<(i8, Vec<Value>)> {
    let mut details = vec![];
    let mut best = -1;
    for path in list(paths)? {
        let mut missing = vec![];
        let mut opposed = vec![];
        for item in list(path)? {
            let k = signed(item)?;
            if facts.contains(opposite(k).as_str()) {
                opposed.push(k);
            } else if !facts.contains(k) {
                missing.push(k);
            }
        }
        best = best.max(if !opposed.is_empty() {
            -1
        } else if !missing.is_empty() {
            0
        } else {
            1
        });
        details.push(json!({"needs":path,"missing":missing,"opposed":opposed}));
    }
    Ok((best, details))
}

fn actions(table: &Value, part: &Value) -> Result<Vec<Value>> {
    let args = &part["args"];
    let op = word(&table["operations"][word(&part["relation"])?])?;
    let inputs = args
        .get("components")
        .map(list)
        .transpose()?
        .unwrap_or_else(|| std::slice::from_ref(args));
    ensure!(!inputs.is_empty(), "加减分项没有药位");
    inputs
        .iter()
        .map(|a| {
            let name = word(a.get("material").unwrap_or(&part["object"]))?;
            Ok(json!({"op":op,"material":name,"quantity":a["quantity"]}))
        })
        .collect()
}
fn initial(v: &Value) -> Result<Vec<Value>> {
    let mut names = BTreeSet::new();
    list(&v["slots"])?
        .iter()
        .map(|s| {
            ensure!(names.insert(word(&s["material"])?), "重名药位需另给位置");
            Ok(
                json!({"root":s["root"],"material":s["material"],"position":s["position"],
            "quantity":s["quantity"],"process":s["process"]}),
            )
        })
        .collect()
}

#[derive(Default)]
struct State {
    slots: Vec<Value>,
    steps: Vec<Value>,
    unresolved: Vec<Value>,
    // 同一阶段校验去留。跨阶段的前置加药、后续去药可以共存。
    requirements: BTreeMap<(String, String), Vec<(String, bool)>>,
}

impl State {
    fn execute(
        &mut self,
        rule: &Value,
        changes: &[Value],
        facts: &BTreeSet<&str>,
        carry: bool,
    ) -> Result<()> {
        let source = word(&rule["id"])?;
        let phase = word(&rule["phase"])?;
        let before = self.slots.clone();
        let mut applied = vec![];
        for change in changes {
            let op = word(&change["op"])?;
            let raw = word(&change["material"])?;
            let mut name = raw;
            if let Some(pair) = rule["bindings"].get(raw) {
                let [guard, material] = list(pair)? else {
                    anyhow::bail!("药名对应须有条件和所指")
                };
                if !facts.contains(signed(guard)?) {
                    self.unresolved.push(json!({"id":source,"material":raw,"requires":guard,
                        "reason":if facts.contains(opposite(signed(guard)?).as_str()){"同指被否定"}else{"同指未定"}}));
                    continue;
                }
                name = word(material)?;
            }
            let need = self
                .requirements
                .entry((phase.to_string(), name.to_string()))
                .or_default();
            for (other, remove) in need.iter() {
                if *remove != (op == "remove") {
                    self.unresolved.push(json!({"id":source,"other":other,"material":name,"reason":"同阶段去留相抵"}));
                }
            }
            need.push((source.to_owned(), op == "remove"));
            let position = self.slots.iter().position(|s| s["material"] == name);
            let mut event = json!({"op":op,"material":name,"source_material":raw,"quantity":change["quantity"]});
            match (op,position){
                ("remove",Some(i))=>{self.slots.remove(i);}
                ("remove",None)=>event["already_absent"]=json!(true),
                ("add",None)=>self.slots.push(json!({"root":source,"material":name,"process":[],"quantity":change["quantity"]})),
                ("add",Some(_))=>{
                    self.unresolved.push(json!({"id":source,"material":name,"reason":"同味重复，未定是否累加"}));
                    continue;
                }
                ("set",Some(i))=>{
                    ensure!(!change["quantity"].is_null(),"缺目标量");
                    self.slots[i]["quantity"]=change["quantity"].clone();
                }
                ("keep",Some(_))=>{}
                ("keep"|"set",None)=>{
                    self.unresolved.push(json!({"id":source,"material":name,"reason":"原位缺失"}));
                    continue;
                }
                _=>anyhow::bail!("未知加减操作 {op}"),
            }
            applied.push(event);
        }
        for (i, s) in self.slots.iter_mut().enumerate() {
            s["position"] = json!(i + 1);
        }
        self.steps.push(json!({"id":source,"phase":phase,"carry":carry,"before":before,"applied":applied,"after":self.slots}));
        Ok(())
    }
}

fn locate<'a>(versions: &'a Versions, req: &Value) -> Result<Option<(&'static Value, &'a Value)>> {
    let book = word(&req["book"])?;
    let line = req["line"].as_u64().context("须指定药列行号")?;
    let table = crate::config::json("adjust.json")?;
    let Some(entry) = table["forms"].get(format!("{book}/{line}")) else {
        return Ok(None);
    };
    ensure!(entry["book"] == book && entry["line"] == line, "制本键不合");
    let v = versions
        .iter()
        .find(|v| v["book"] == book && v["line"] == line)
        .context("制本未收录")?;
    ensure!(entry["id"] == v["id"], "制本编号与出处不合");
    Ok(Some((entry, v)))
}

pub fn query(versions: &Versions, req: &Value) -> Result<Value> {
    ensure!(
        req.as_object()
            .context("须为对象")?
            .keys()
            .all(|k| matches!(k.as_str(), "book" | "line" | "facts")),
        "只读取 book、line、facts"
    );
    let Some((entry, v)) = locate(versions, req)? else {
        return Ok(json!({"supported":false}));
    };
    let table = crate::config::json("adjust.json")?;
    let given = req.get("facts").map(list).transpose()?.unwrap_or_default();
    let facts = evidence(entry, given)?;
    if facts.iter().any(|&k| facts.contains(opposite(k).as_str())) {
        return Ok(
            json!({"supported":true,"status":"相抵","complete":false,"confirmed_slots":null}),
        );
    }
    let mut out = json!({"supported":true,"id":v["id"],"name":v["name"],"book":v["book"],"line":v["line"],
        "facts":given,"evidence":facts,"notes":entry["notes"],"matched":[],"opposed":[],"pending":[],"blocked":[]});
    out["texts"] = Value::Array(
        list(&v["locations"])?
            .iter()
            .map(|key| Ok(v["sources"][word(key)?].clone()))
            .collect::<Result<_>>()?,
    );
    let mut state = State {
        slots: initial(v)?,
        ..Default::default()
    };
    out["original"] = json!(state.slots);
    let mut branches = vec![];
    let mut prior = BTreeMap::new();
    let mut last = None;
    for rule in list(&entry["rules"])? {
        let id = word(&rule["id"])?;
        let (index, part) = list(&v["post"])?
            .iter()
            .enumerate()
            .find(|(_, p)| p["id"] == id)
            .with_context(|| format!("方后缺少 {id}"))?;
        ensure!(last.is_none_or(|j| index > j), "分项顺序或重复错误");
        last = Some(index);
        let (need, paths) = evaluate(&rule["needs"], &facts)?;
        let (ban, blocks) = evaluate(&rule["blocks"], &facts)?;
        let label = match (need, ban) {
            (-1, _) => "opposed",
            (_, 1) => "blocked",
            (0, _) | (_, 0) => "pending",
            _ => "matched",
        };
        let changes = actions(table, part)?;
        if label == "matched" {
            if let Some(from) = rule.get("carry") {
                let k = word(from)?;
                if !list(&out["matched"])?.contains(from) {
                    let (old_rule, old_actions): &(&Value, Vec<Value>) =
                        prior.get(k).context("缺少先行药列")?;
                    state.execute(old_rule, old_actions, &facts, true)?;
                }
            }
            state.execute(rule, &changes, &facts, false)?;
        }
        out[label]
            .as_array_mut()
            .context("状态分组")?
            .push(json!(id));
        let mut item = rule.clone();
        item["paths"] = Value::Array(paths);
        item["exceptions"] = Value::Array(blocks);
        item["state"] = json!(label);
        item["quote"] = part["quote"].clone();
        item["actions"] = json!(changes);
        branches.push(item);
        prior.insert(id, (rule, changes));
    }
    for slot in &state.slots {
        let qty = &slot["quantity"];
        if qty.is_null() || qty.get("unquantified").is_some() {
            state
                .unresolved
                .push(json!({"id":slot["root"],"material":slot["material"],"reason":"用量未定"}));
        }
    }
    let complete = list(&out["pending"])?.is_empty() && state.unresolved.is_empty();
    out["complete"] = json!(complete);
    out["branches"] = Value::Array(branches);
    out["steps"] = Value::Array(state.steps);
    out["slots"] = Value::Array(state.slots);
    out["unresolved"] = Value::Array(state.unresolved);
    out["confirmed_slots"] = if complete {
        out["slots"].clone()
    } else {
        Value::Null
    };
    Ok(out)
}

/// 由原药位回放实际操作。按材料逐项重新核对数量与制法，核对每一步的前后药列。
pub fn verify(versions: &Versions, req: &Value, out: &Value) -> Result<()> {
    ensure!(query(versions, req)? == *out, "加减证书与制本或事实不符");
    if out.get("slots").is_none() {
        return Ok(());
    }
    let (_, v) = locate(versions, req)?.context("制本未登记")?;
    let mut slots = initial(v)?;
    for step in list(&out["steps"])? {
        ensure!(list(&step["before"])? == slots, "前一步与本步未接合");
        for e in list(&step["applied"])? {
            let name = word(&e["material"])?;
            match word(&e["op"])? {
                "remove" => slots.retain(|s| s["material"] != name),
                "add" => {
                    ensure!(!slots.iter().any(|s| s["material"] == name), "重复药位");
                    slots.push(json!({"root":step["id"],"material":name,"quantity":e["quantity"],"process":[]}));
                }
                "set" | "keep" => {
                    let x = slots
                        .iter_mut()
                        .find(|s| s["material"] == name)
                        .context("缺原药位")?;
                    if e["op"] == "set" {
                        x["quantity"] = e["quantity"].clone();
                    }
                }
                _ => anyhow::bail!("未知操作"),
            }
        }
        for (i, s) in slots.iter_mut().enumerate() {
            s["position"] = json!(i + 1);
        }
        ensure!(list(&step["after"])? == slots, "中间药列回放不合");
    }
    ensure!(list(&out["slots"])? == slots, "终值回放不合");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn checked(vs: &Versions, line: u64, facts: &[&str]) -> Result<Value> {
        let req = json!({"book":"WB","line":line,"facts":facts});
        let out = query(vs, &req)?;
        verify(vs, &req, &out)?;
        Ok(out)
    }
    fn includes(v: &Value, k: &str) -> bool {
        v["slots"]
            .as_array()
            .is_some_and(|slots| slots.iter().any(|s| s["material"] == k))
    }

    #[test]
    fn complete_or_underdetermined() -> Result<()> {
        let vs = Versions::load(crate::config::root())?;
        let x = checked(&vs, 781, &["痛甚"])?;
        ensure!(list(&x["confirmed_slots"])?.len() == 11 && x["complete"] == true);
        ensure!(
            x["slots"][9]["material"] == "片子姜黄"
                && x["slots"][9]["quantity"]["terms"][0]["numerator"] == 2
        );
        ensure!(
            x["slots"][10]["material"] == "海桐皮"
                && x["slots"][10]["quantity"]["terms"][0]["numerator"] == 3
        );
        let mut corrupt = x;
        corrupt["steps"][1]["before"][0]["material"] = json!("替换");
        ensure!(
            verify(
                &vs,
                &json!({"book":"WB","line":781,"facts":["痛甚"]}),
                &corrupt
            )
            .is_err()
        );
        ensure!(checked(&vs, 781, &[])?["confirmed_slots"].is_null());
        ensure!(list(&checked(&vs, 781, &["!痛甚"])?["confirmed_slots"])?.len() == 9);
        ensure!(checked(&vs, 781, &["痛甚", "!痛甚"])?["status"] == "相抵");
        ensure!(checked(&vs, 100, &["痛甚"])? == json!({"supported":false}));
        Ok(())
    }
    #[test]
    fn guards_and_temporal_order() -> Result<()> {
        let vs = Versions::load(crate::config::root())?;
        let x = checked(&vs, 103, &["胸膈闷", "衄", "项肿", "渴甚"])?;
        ensure!(
            includes(&x, "藿香")
                && includes(&x, "郁金")
                && includes(&x, "花粉")
                && !includes(&x, "芥穗")
        );
        ensure!(includes(&x, "淡豆豉") && !includes(&x, "元参") && x["complete"] == false);
        ensure!(!includes(
            &checked(&vs, 103, &["衄", "豆豉指淡豆豉"])?,
            "淡豆豉"
        ));
        ensure!(!includes(
            &checked(&vs, 103, &["热渐入里", "病犹在肺"])?,
            "细生地"
        ));
        ensure!(includes(
            &checked(&vs, 103, &["第三日", "热渐入里", "病犹在肺"])?,
            "细生地"
        ));
        ensure!(!includes(
            &checked(&vs, 103, &["承接麦地", "小便短", "初起"])?,
            "黄芩"
        ));
        ensure!(includes(
            &checked(&vs, 103, &["承接麦地", "小便短", "!初起"])?,
            "黄芩"
        ));
        let y = checked(&vs, 111, &["在血分", "微渴"])?;
        ensure!(
            !includes(&y, "薄荷")
                && !includes(&y, "苇根")
                && includes(&y, "丹皮")
                && !includes(&y, "花粉")
        );
        ensure!(!includes(&checked(&vs, 392, &["咳不止"])?, "苏梗"));
        let z = checked(
            &vs,
            392,
            &["无汗", "脉紧", "汗后", "咳不止", "热甚", "泄泻腹满"],
        )?;
        ensure!(
            !includes(&z, "苏叶")
                && !includes(&z, "羌活")
                && includes(&z, "苏梗")
                && !includes(&z, "黄芩")
        );
        Ok(())
    }
    #[test]
    fn exact_target_and_clashes() -> Result<()> {
        let vs = Versions::load(crate::config::root())?;
        let r = checked(&vs, 677, &["腹中痛", "术指白术", "吐多", "下多"])?;
        ensure!(
            r["slots"][0]["quantity"]["numerator"] == 9
                && r["slots"][0]["quantity"]["denominator"] == 2
        );
        ensure!(
            list(&r["unresolved"])?
                .iter()
                .any(|s| s["reason"] == "同阶段去留相抵")
        );
        let d = checked(&vs, 1031, &["自汗", "悸", "喘"])?;
        ensure!(
            list(&d["slots"])?
                .iter()
                .filter(|s| s["material"] == "人参")
                .count()
                == 1
        );
        ensure!(d["confirmed_slots"].is_null());
        Ok(())
    }
}
