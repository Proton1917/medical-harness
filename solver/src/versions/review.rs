//! 候选差异按位置检查。原制本的有号前件只在原制本内核对。
use super::{Versions, candidate, list, text};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::collections::{BTreeSet, HashMap, HashSet};

#[derive(Clone, Copy, PartialEq, Eq)]
struct Amount(u128, u128);
impl Amount {
    fn new(n: u128, d: u128) -> Result<Self> {
        ensure!(n > 0 && d > 0, "量须为正有理数");
        let (mut x, mut y) = (n, d);
        while y != 0 {
            (x, y) = (y, x % y);
        }
        Ok(Self(n / x, d / x))
    }
    fn add(self, r: Self) -> Result<Self> {
        let (a, b) = (self.0.checked_mul(r.1), r.0.checked_mul(self.1));
        Self::new(
            a.zip(b)
                .and_then(|(a, b)| a.checked_add(b))
                .context("量相加超界")?,
            self.1.checked_mul(r.1).context("分母超界")?,
        )
    }
    fn divide(self, r: Self) -> Result<Self> {
        Self::new(
            self.0.checked_mul(r.1).context("量比超界")?,
            self.1.checked_mul(r.0).context("量比超界")?,
        )
    }
    fn display(self) -> String {
        if self.1 == 1 {
            self.0.to_string()
        } else {
            format!("{}/{}", self.0, self.1)
        }
    }
    fn parse(v: &Value) -> Result<Self> {
        if let Some(n) = v.as_u64() {
            return Self::new(n as u128, 1);
        }
        let s = v.as_str().context("体积须为正整数或有理数文本")?.trim();
        if let Some((n, d)) = s.split_once('/') {
            return Self::new(n.parse()?, d.parse()?);
        }
        let (digits, scale) = if let Some((a, b)) = s.split_once('.') {
            ensure!(b.bytes().all(|c| c.is_ascii_digit()), "体积小数");
            (
                format!("{a}{b}"),
                10u128
                    .checked_pow(u32::try_from(b.len())?)
                    .context("小数位数超界")?,
            )
        } else {
            (s.to_string(), 1)
        };
        Self::new(digits.parse()?, scale)
    }
}

type Unit<'a> = (&'a str, &'a str);
fn simple(q: &Value) -> Result<Option<(Unit<'_>, Amount)>> {
    if !matches!(text(&q["op"]), "sum" | "components") {
        return Ok(None);
    }
    let mut total: Option<(Unit<'_>, Amount)> = None;
    for term in list(&q["terms"]) {
        let unit = (text(&term["dimension"]), text(&term["unit"]));
        let (Some(n), Some(d)) = (term["numerator"].as_u64(), term["denominator"].as_u64()) else {
            return Ok(None);
        };
        if n == 0 || d == 0 || unit.0.is_empty() || unit.1.is_empty() {
            return Ok(None);
        }
        let qty = Amount::new(n.into(), d.into())?;
        total = Some(match total {
            None => (unit, qty),
            Some((u, x)) if unit == u => (unit, x.add(qty)?),
            _ => return Ok(None),
        });
    }
    Ok(total)
}

pub(super) fn ratios(slots: &[Value], rules: &Value) -> Result<Value> {
    let mut order = Vec::new();
    let mut groups = HashMap::new();
    for slot in slots {
        if slot["role"] == rules["member"]
            && let Some((unit, amount)) = simple(&slot["quantity"])?
        {
            if !groups.contains_key(&unit) {
                order.push(unit);
            }
            groups
                .entry(unit)
                .or_insert_with(Vec::new)
                .push((&slot["position"], amount));
        }
    }
    let mut result = Vec::new();
    for u in order {
        let g = &groups[&u];
        if g.len() < 2 {
            continue;
        }
        let positions: Vec<_> = g.iter().map(|(p, _)| p).collect();
        let ratios = g
            .iter()
            .map(|(_, x)| x.divide(g[0].1).map(Amount::display))
            .collect::<Result<Vec<_>>>()?;
        result.push(json!({"dimension":u.0,"unit":u.1,"positions":positions,"ratios":ratios}));
    }
    Ok(Value::Array(result))
}

fn compare(expected: &Value, got: &Value) -> Result<Vec<Value>> {
    let obj = got.as_object().context("候选须为对象")?;
    ensure!(
        obj.len() == 2 && obj.contains_key("slots") && obj.contains_key("post"),
        "候选只读取 slots 与 post"
    );
    let mut changes = Vec::new();
    for section in ["slots", "post"] {
        let before = list(&expected[section]);
        let after = got[section].as_array().context("药位或方后须为列表")?;
        ensure!(after.iter().all(Value::is_object), "{section} 须为对象列表");
        for i in 0..before.len().max(after.len()) {
            let (Some(a), Some(b)) = (before.get(i), after.get(i)) else {
                let change = if i >= before.len() {
                    "新增"
                } else {
                    "缺项"
                };
                changes.push(json!({"section":section,"position":i+1,"change":change,
                    "record":before.get(i).or_else(||after.get(i))}));
                continue;
            };
            if a == b {
                continue;
            }
            let keys: BTreeSet<_> = a
                .as_object()
                .context("原分项")?
                .keys()
                .chain(b.as_object().context("候选分项")?.keys())
                .collect();
            for k in keys {
                if a.get(k) != b.get(k) {
                    let change = if a.get(k).is_none() {
                        "新增"
                    } else if b.get(k).is_none() {
                        "缺项"
                    } else {
                        "差异"
                    };
                    changes.push(json!({"section":section,"position":i+1,"field":k,
                        "change":change,"original":a[k],"candidate":b[k]}));
                }
            }
        }
    }
    Ok(changes)
}

fn consistent(facts: &BTreeSet<i64>) -> Result<()> {
    ensure!(
        !facts
            .iter()
            .any(|&x| x == 0 || x == i64::MIN || facts.contains(&-x)),
        "给证须为非零有号原子，不可同时取正反项"
    );
    Ok(())
}

fn branches<'a>(
    parts: impl IntoIterator<Item = &'a Value>,
    facts: &BTreeSet<i64>,
) -> Result<Vec<Value>> {
    let mut result = Vec::new();
    for a in parts {
        for law in list(&a["laws"]) {
            let mut missing = Vec::new();
            let mut opposed = Vec::new();
            for t in list(&law["body"]) {
                let x = t.as_i64().context("律前件")?;
                if !facts.contains(&x) {
                    missing.push(x);
                    if facts.contains(&-x) {
                        opposed.push(x);
                    }
                }
            }
            let status = if !opposed.is_empty() {
                "有反证"
            } else if !missing.is_empty() {
                "缺证"
            } else {
                "前件齐"
            };
            result.push(
                json!({"id":a["id"],"law":law["id"],"kind":law["kind"],"head":law["head"],
                "status":status,"missing":missing,"opposed":opposed,"strength":a["strength"],
                "layer":a["layer"],"link":a["link"]}),
            );
        }
    }
    Ok(result)
}

pub(super) fn check(v: &Value, got: &Value, facts: &BTreeSet<i64>, rules: &Value) -> Result<Value> {
    consistent(facts)?;
    let selector = v["selector"].as_i64().context("制本选择号")?;
    ensure!(!facts.contains(&-selector), "输入否定所核制本");
    let changes = compare(&candidate(v), got)?;
    let mut order = Vec::new();
    let mut counts = HashMap::new();
    for slot in list(&got["slots"]) {
        if slot["role"] != rules["removed"]
            && let Some(m) = slot["material"].as_str()
        {
            if !counts.contains_key(m) {
                order.push(m);
            }
            *counts.entry(m).or_insert(0usize) += 1;
        }
    }
    let repeated: Vec<_> = order.into_iter().filter(|m| counts[m] > 1).collect();
    let needed: HashSet<_> = ["ingredients", "conditions", "post", "context"]
        .into_iter()
        .flat_map(|k| list(&v[k]))
        .flat_map(|a| list(&a["laws"]))
        .flat_map(|law| list(&law["body"]))
        .filter_map(Value::as_i64)
        .map(i64::abs)
        .collect();
    let used: BTreeSet<_> = facts
        .iter()
        .filter(|x| needed.contains(&x.abs()))
        .copied()
        .collect();
    let unused: Vec<_> = facts.difference(&used).collect();
    let mut local = used.clone();
    local.insert(selector);
    let conditions = branches(list(&v["conditions"]), &used)?;
    let mut positive = BTreeSet::new();
    let mut forbidden = BTreeSet::new();
    for a in &conditions {
        if a["layer"] == rules["main_layer"] && a["kind"] == "direct" && a["status"] == "前件齐"
        {
            if list(&rules["positive"]).contains(&a["strength"]) {
                positive.insert(text(&a["id"]));
            }
            if list(&rules["negative"]).contains(&a["strength"]) {
                forbidden.insert(text(&a["id"]));
            }
        }
    }
    Ok(
        json!({"book":v["book"],"line":v["line"],"matches":changes.is_empty(),
        "differences":changes,"repeated":repeated,
        "ratios":{"original":v["ratios"],"candidate":ratios(list(&got["slots"]),rules)?},
        "unused":unused,"reference_checks":{"conditions":conditions,"positive":positive,"forbidden":forbidden,
            "ingredients":branches(list(&v["ingredients"]),&local)?,
            "post":branches(list(&v["post"]),&local)?,"context":branches(list(&v["context"]),&used)?},
        "gaps":v["gaps"],"scope":rules["review"]["scope"],"unchecked":rules["review"]["unchecked"]}),
    )
}

pub(super) fn reference(rows: &Versions, q: &Value, facts: &BTreeSet<i64>) -> Result<Value> {
    consistent(facts)?;
    if q.get("reference").is_some() && q.get("volumes").is_some() {
        bail!("只能给一组体积");
    }
    let volumes = list(q.get("reference").unwrap_or(&q["volumes"]));
    let spec = &rows.rules["reference"];
    let method = list(&spec["methods"]);
    ensure!(
        !method.is_empty() && volumes.len() == method.len(),
        "体积项数与回指条件不符"
    );
    let flag = |k: &str| {
        q.get(k)
            .map(|x| x.as_bool().context("回指假设须为布尔值"))
            .transpose()
            .map(|b| b.unwrap_or(false))
    };
    let same_review = flag("same_review")?;
    let same_sweat = flag("same_sweat")?;
    let warm = flag("warm")?;
    let target = rows.at(&spec["target"])?;
    let origin = rows.at(&spec["origin"])?;
    let selector = target["selector"].as_i64().context("回指制本")?;
    ensure!(
        ![
            selector,
            -selector,
            -origin["selector"].as_i64().context("来源制本")?
        ]
        .iter()
        .any(|x| facts.contains(x)),
        "试读只固定来源制本"
    );
    let part = |k: &Value| {
        list(&target["post"])
            .iter()
            .chain(list(&origin["context"]))
            .find(|a| a["id"] == *k)
            .context("缺少回指原句")
    };
    let mut scale = Vec::new();
    for (k, x) in method.iter().zip(volumes) {
        let (_, amount) = simple(&part(k)?["args"]["quantity"])?.context("回指量")?;
        scale.push(Amount::parse(x)?.divide(amount)?);
    }
    let mut tests = Vec::new();
    if same_review {
        let mut local = facts.clone();
        local.insert(selector);
        tests = branches([part(&spec["stop"])?, part(&spec["repeat"])?], &local)?;
    }
    tests.extend(branches([part(&spec["prohibition"])?], facts)?);
    let hit = |k: &str| {
        tests
            .iter()
            .any(|t| t["id"] == spec[k] && t["status"] == "前件齐")
    };
    let [a, b]: [i64; 2] = serde_json::from_value(spec["align"].clone())?;
    ensure!(a > 0 && b > 0, "同指原子编号应为正");
    let incompatible = same_sweat
        && ((facts.contains(&a) && facts.contains(&-b))
            || (facts.contains(&-a) && facts.contains(&b)));
    let conflict =
        (!incompatible).then(|| same_review && warm && hit("repeat") && hit("prohibition"));
    Ok(
        json!({"source":spec["source"],"method":method,"proportional":scale.iter().all(|x|*x==scale[0]),
        "same_values":scale.iter().all(|x|x.0==x.1),"same_review":same_review,"warm":warm,
        "same_sweat":same_sweat,"input_conflict":incompatible,"repeat_conflict":conflict,"branches":tests,
        "scope":spec["scope"]}),
    )
}
