//! 一次决定的可见记录、跨诊接续和按实服事件核算的剂量。
use anyhow::{Context, Result, ensure};
use serde_json::{Map, Value, json};
use std::collections::{HashMap, HashSet};

const IDENTITY: [&str; 3] = ["patient", "course", "episode"];
const VISIT: [&str; 2] = ["visit", "phase"];

fn has(values: &Value, item: &Value) -> bool {
    values.as_array().is_some_and(|v| v.contains(item))
}

fn settings() -> Result<&'static Value> {
    let c = crate::config::json("records.json")?;
    for k in [
        "first",
        "later",
        "order",
        "dose",
        "history",
        "review",
        "pulse",
        "comparison",
        "explicit",
        "firstDose",
        "exam",
    ] {
        ensure!(text(&c["protocol"][k]), "缺记录字段 {k}");
    }
    Ok(c)
}

fn text(v: &Value) -> bool {
    v.as_str().is_some_and(|s| !s.trim().is_empty())
}

fn provided(v: &Value) -> bool {
    match v {
        Value::Null => false,
        Value::Bool(b) => *b,
        Value::Number(n) => n.as_f64() != Some(0.0),
        Value::String(s) => !s.is_empty(),
        Value::Array(a) => !a.is_empty(),
        Value::Object(o) => !o.is_empty(),
    }
}

fn atom(s: &str) -> &str {
    s.strip_prefix('!').unwrap_or(s)
}

fn same(a: &Value, b: &Value, fields: &[&str]) -> bool {
    fields.iter().all(|k| a[*k] == b[*k])
}

fn reserved<'a>(term: &str, cfg: &Value, data: &'a Value) -> Option<&'a Value> {
    if has(&cfg["except"], &json!(term)) {
        return None;
    }
    let p = &cfg["protocol"];
    let k = data[p["first"].as_str()?]
        .get(term)
        .or_else(|| data[p["later"].as_str()?].get(term))?;
    has(&cfg["reservedKinds"], k).then_some(k)
}

enum Order<'a> {
    Number,
    Symbols(HashMap<&'a str, HashSet<&'a str>>),
}

impl<'a> Order<'a> {
    fn new(d: &'a Value) -> Result<Self> {
        if d["at"].is_u64() {
            ensure!(d.get("before").is_none(), "离散序号与符号时标不能混用");
            return Ok(Self::Number);
        }
        ensure!(text(&d["at"]), "决定时点须为非负序号或符号时标");
        let mut edges: HashMap<&str, HashSet<&str>> = HashMap::new();
        if let Some(before) = d.get("before") {
            for pair in before.as_array().context("时序须为时标对")? {
                ensure!(
                    pair.as_array()
                        .is_some_and(|p| p.len() == 2 && p.iter().all(text)),
                    "时序须为时标对"
                );
                edges
                    .entry(pair[0].as_str().unwrap())
                    .or_default()
                    .insert(pair[1].as_str().unwrap());
            }
        }
        // 只补偏序的传递后果，不从时标名称推定间隔。
        for via in edges.keys().copied().collect::<Vec<_>>() {
            let next = edges[via].clone();
            for targets in edges.values_mut().filter(|s| s.contains(via)) {
                targets.extend(&next);
            }
        }
        ensure!(edges.iter().all(|(k, v)| !v.contains(k)), "时序成环");
        Ok(Self::Symbols(edges))
    }

    fn le(&self, a: &Value, b: &Value) -> bool {
        match self {
            Self::Number => a.as_u64().zip(b.as_u64()).is_some_and(|(x, y)| x <= y),
            Self::Symbols(edges) => {
                text(a)
                    && text(b)
                    && (a == b
                        || edges
                            .get(a.as_str().unwrap())
                            .is_some_and(|set| set.contains(b.as_str().unwrap())))
            }
        }
    }
}

fn visible_exclusion<'a>(
    r: &'a Value,
    d: &Value,
    order: &Order,
    cfg: &'a Value,
    data: &Value,
) -> Option<&'a str> {
    let protocol = &cfg["protocol"];
    if !same(r, d, &IDENTITY) {
        return Some("患者、病程或发作未对齐");
    }
    if r["kind"] != protocol["dose"] && !same(r, d, &VISIT) {
        return Some("诊次或时相未对齐");
    }
    if !order.le(&r["occurred"], &d["at"]) {
        return Some("尚未发生或发生先后未定");
    }
    if !order.le(&r["known"], &d["at"]) {
        return Some("尚未获知或获知先后未定");
    }
    if !order.le(&r["occurred"], &r["known"]) {
        return Some("发生与获知次序不明或相抵");
    }
    if r["kind"] == protocol["order"] {
        return Some("只有医嘱");
    }
    if let Some(reason) = cfg["external"].get(r["kind"].as_str()?)
        && !has(&d["reveal"], &r["kind"])
    {
        return reason.as_str();
    }
    if let Some(s) = r["status"].as_str().filter(|s| *s != protocol["explicit"]) {
        return Some(s);
    }
    let Some(f) = r["fact"].as_str() else {
        return Some("未编码");
    };
    let term = atom(f);
    if cfg["hidden"]
        .get(term)
        .is_some_and(|k| !has(&d["reveal"], k))
    {
        return Some("未揭示既往病类");
    }
    let class = reserved(term, cfg, data);
    if class.is_some_and(|k| &r["kind"] != k) {
        return Some("所给条件与记录类别不符");
    }
    if r["kind"] == protocol["dose"] && (r["id"] != d["dose"] || f.starts_with('!')) {
        return Some("未经指定的肯定实服");
    }
    let p = &r["pulse"];
    if (class == Some(&protocol["pulse"]) || has(&cfg["otherPulse"], &json!(term))) && !provided(p)
    {
        return Some("缺取脉报告");
    }
    if r.get("pulse").is_some() {
        if r["kind"] != protocol["pulse"]
            || !["side", "site", "pressure", "report"]
                .iter()
                .all(|k| text(&p[*k]))
            || !has(&cfg["modes"], &p["mode"])
        {
            return Some("取脉坐标或读法不全");
        }
        if p["mode"] == protocol["comparison"]
            && (!text(&p["reference"]) || p["reference"] == p["side"])
        {
            return Some("脉象比较缺少参照");
        }
        if let Some(rule) = cfg["pulseConstraints"].get(term)
            && rule["requires"]
                .as_object()?
                .iter()
                .any(|(field, values)| !has(values, &p[field]))
        {
            return rule["reason"].as_str();
        }
        if d.get("report").is_some() && p["report"] != d["report"] {
            return Some("非所选脉诊报告");
        }
    }
    None
}

// 分组依首次出现次序，组内保留全部转录号。
fn groups<'a, T: 'a>(
    rows: impl IntoIterator<Item = &'a T>,
    key: impl Fn(&'a T) -> &'a str,
) -> Vec<(&'a str, Vec<&'a T>)> {
    let mut slots = HashMap::new();
    let mut out = Vec::new();
    for r in rows {
        let name = key(r);
        let i = *slots.entry(name).or_insert_with(|| {
            out.push((name, Vec::new()));
            out.len() - 1
        });
        out[i].1.push(r);
    }
    out
}

fn id(r: &Value) -> &str {
    r["id"].as_str().unwrap()
}

pub(crate) fn same_position(x: &Value, y: &Value) -> bool {
    same(
        x,
        y,
        &["event", "occurred", "site", "method", "dose", "review"],
    ) && same(
        &x["pulse"],
        &y["pulse"],
        &["report", "site", "side", "pressure", "mode", "reference"],
    ) && (x["pulse"].is_null() || x["source"] == y["source"])
}

/// 给求解端的事实与供核对的原始材料分列。
pub fn collect(case: &Value) -> Result<Value> {
    let cfg = settings()?;
    let protocol = &cfg["protocol"];
    let data = crate::config::json("inputs.json")?;
    let d = &case["decision"];
    let rows = case["records"].as_array().context("原记录须为列表")?;
    ensure!(
        IDENTITY.iter().chain(&VISIT).all(|k| text(&d[*k])),
        "须指明本次决定的身份、诊次及时相"
    );
    ensure!(
        d.get("reveal")
            .is_none_or(|v| v.as_array().is_some_and(|a| a.iter().all(|x| x
                .as_str()
                .is_some_and(|name| cfg["external"].get(name).is_some())))),
        "另给的判断限病类与治法"
    );
    let order = Order::new(d)?;
    let mut seen = HashSet::new();
    let mut skip = HashMap::new();
    for r in rows {
        ensure!(
            ["id", "kind", "raw", "event", "source"]
                .iter()
                .all(|k| text(&r[*k])),
            "原记录不全"
        );
        let i = id(r);
        let k = r["kind"].as_str().unwrap();
        ensure!(r.get("status").is_none_or(text), "{i} 记录状态不明");
        ensure!(
            seen.insert(i)
                && (has(&cfg["exams"], &r["kind"])
                    || cfg["external"].get(k).is_some()
                    || ["order", "dose", "review", "history"]
                        .iter()
                        .any(|name| protocol[*name] == k)),
            "{i} 记录号重复或类别不明"
        );
        ensure!(
            r["fact"].is_null()
                || r["fact"].as_str().is_some_and(|s| s.trim() == s
                    && !atom(s).trim().is_empty()
                    && !atom(s).contains('!')),
            "{i} 有号条件格式有误"
        );
        if let Some(reason) = visible_exclusion(r, d, &order, cfg, data) {
            skip.insert(i, reason);
        }
    }

    let dose = rows.iter().find(|r| {
        r["id"] == d["dose"] && r["kind"] == protocol["dose"] && !skip.contains_key(id(r))
    });
    let mut pulses = Vec::new();
    let mut reviews = Vec::new();
    for r in rows {
        if skip.contains_key(id(r)) {
            continue;
        }
        if r["kind"] == protocol["review"] {
            if let Some(a) = dose.filter(|a| a["id"] == r["dose"]) {
                if !order.le(&a["occurred"], &r["occurred"]) || a["occurred"] == r["occurred"] {
                    skip.insert(id(r), "未证实先服后察");
                } else if d.get("review").is_some() && r["review"] != d["review"] {
                    skip.insert(id(r), "非所选复察");
                } else {
                    reviews.push(r);
                }
            } else {
                skip.insert(id(r), "未连到本次指定的可见实服");
            }
        }
        if r.get("pulse").is_some() {
            pulses.push(r);
        }
    }
    let mut disputes = Vec::new();
    let visible = rows.iter().filter(|r| !skip.contains_key(id(r)));
    for (term, reports) in groups(visible, |r| atom(r["fact"].as_str().unwrap())) {
        if reports.iter().all(|r| r["fact"] == reports[0]["fact"]) {
            continue;
        }
        let aligned = reports.iter().all(|r| same_position(r, reports[0]));
        let ids: Vec<_> = reports.iter().map(|r| id(r)).collect();
        disputes.push(json!({"term":term, "ids":ids, "aligned":aligned}));
        if !aligned {
            for i in ids {
                skip.insert(i, "异议记录尚未对齐");
            }
        }
    }
    let mut direct = pulses
        .iter()
        .filter(|r| r["pulse"]["mode"] != protocol["comparison"]);
    let mixed = direct.next().is_some_and(|first| {
        direct.any(|r| !same(&r["pulse"], &first["pulse"], &["side", "mode"]))
    });
    if mixed
        || pulses.iter().any(|r| {
            !same(r, pulses[0], &["source", "occurred", "method"])
                || !same(
                    &r["pulse"],
                    &pulses[0]["pulse"],
                    &["report", "site", "pressure"],
                )
        })
    {
        for r in pulses {
            skip.insert(id(r), "脉诊来源、时点、部位、压力或读法有别，须分查");
        }
    }
    if reviews
        .iter()
        .any(|r| !same(r, reviews[0], &["review", "occurred"]))
    {
        for r in reviews {
            skip.insert(id(r), "同剂不同复察，须分查");
        }
    }
    let (mut by_fact, mut by_record) = (Map::new(), Map::new());
    let mut excluded = Vec::new();
    for r in rows {
        let i = id(r);
        if let Some(reason) = skip.get(i) {
            excluded.push(json!({"id":i, "reason":reason}));
            by_record.insert(i.into(), json!([]));
        } else {
            let f = r["fact"].as_str().unwrap();
            by_record.insert(i.into(), json!([f]));
            by_fact
                .entry(f)
                .or_insert_with(|| json!([]))
                .as_array_mut()
                .unwrap()
                .push(json!(i));
        }
    }
    Ok(
        json!({"decision":d, "facts":by_fact.keys().collect::<Vec<_>>(), "by_fact":by_fact,
        "by_record":by_record, "records":rows, "excluded":excluded, "disputes":disputes}),
    )
}

fn take(case: &Value) -> Result<(&str, Value)> {
    let cfg = settings()?;
    let protocol = &cfg["protocol"];
    let data = crate::config::json("inputs.json")?;
    const FIELDS: [&str; 12] = [
        "decision",
        "records",
        "phase",
        "facts",
        "options",
        "supplement",
        "menu",
        "together",
        "compare",
        "review",
        "trace",
        "prior",
    ];
    ensure!(
        case.as_object()
            .is_some_and(|o| o.keys().all(|k| FIELDS.contains(&k.as_str()))),
        "输入字段不合约定"
    );
    let raw = case.get("decision").is_some();
    let (phase, row) = if raw {
        ensure!(
            case.get("records").is_some()
                && case.get("phase").is_none()
                && case.get("facts").is_none(),
            "不得混用原记录与简式"
        );
        let row = collect(case)?;
        (case["decision"]["phase"].as_str().unwrap(), row)
    } else {
        ensure!(
            case.get("facts").is_some()
                && case.get("records").is_none()
                && case.get("prior").is_none(),
            "须给 facts 或原记录"
        );
        let msg = "facts 须为非空字符串组成的列表";
        let facts = case["facts"].as_array().context(msg)?;
        let mut by_fact = Map::new();
        for (i, v) in facts.iter().enumerate() {
            let f = v.as_str().filter(|f| !f.is_empty()).context(msg)?;
            ensure!(
                by_fact
                    .insert(f.into(), json!([format!("e{}", i + 1)]))
                    .is_none(),
                "facts 有重复项"
            );
        }
        let phase = case
            .get("phase")
            .map_or(protocol["first"].as_str(), Value::as_str)
            .context("首题时相须为初诊或复察")?;
        (
            phase,
            json!({"facts":facts, "type":"同一患者、发作、时点与决定的条件设例", "by_fact":by_fact}),
        )
    };
    ensure!(
        phase == protocol["first"] || phase == protocol["later"],
        "首题时相须为初诊或复察"
    );
    let domain = &data[phase];
    if raw {
        for r in row["records"].as_array().unwrap() {
            if row["by_record"][id(r)][0].is_null() {
                continue;
            }
            let term = atom(r["fact"].as_str().unwrap());
            let group = domain[term]
                .as_str()
                .unwrap_or(protocol["exam"].as_str().unwrap());
            if group == protocol["exam"] {
                ensure!(has(&cfg["exams"], &r["kind"]), "{term} 需明确诊察来源");
            } else {
                ensure!(r["kind"] == group, "{term} 必须来自{group}");
            }
        }
    }
    let outside: Vec<_> = row["facts"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(Value::as_str)
        .filter(|s| domain.get(atom(s)).is_none())
        .collect();
    ensure!(outside.is_empty(), "不在本时相的可给域 {outside:?}");
    Ok((phase, row))
}

/// 联合时，封存的首诊和本诊各留一份取证结果。两者只共用原始记录。
pub fn prepare(case: &Value) -> Result<Value> {
    let cfg = settings()?;
    let protocol = &cfg["protocol"];
    let data = crate::config::json("inputs.json")?;
    let (phase, mut row) = take(case)?;
    let mut prior = Value::Null;
    if let Some(first) = case.get("prior") {
        ensure!(
            phase == protocol["later"] && case.get("decision").is_some(),
            "跨诊求解须以复察决定及原记录为准"
        );
        let d = &case["decision"];
        ensure!(
            first["phase"] == protocol["first"]
                && same(first, d, &IDENTITY)
                && first["visit"] != d["visit"],
            "前诊须同人、同病程、同发作，另有诊次"
        );
        let dose = row["records"]
            .as_array()
            .unwrap()
            .iter()
            .find(|r| {
                r["id"] == d["dose"]
                    && !row["by_record"][id(r)][0].is_null()
                    && r["kind"] == protocol["dose"]
                    && r["fact"].as_str().and_then(|s| reserved(s, cfg, data))
                        == Some(&protocol["dose"])
                    && r["visit"] == first["visit"]
            })
            .context("全程要求有前诊所指的实际服药，单诊可另查")?;
        ensure!(
            Order::new(d)?.le(&first["at"], &dose["occurred"]) && first["at"] != dose["occurred"],
            "须有初诊决定、实服、复察的顺序"
        );
        ensure!(
            !row["facts"]
                .as_array()
                .unwrap()
                .iter()
                .filter_map(Value::as_str)
                .any(|f| has(&cfg["binding"], &json!(atom(f)))),
            "联合病史从前诊提取既往前提，不能在后诊另给一次"
        );
        prior = json!({"decision":first, "records":case["records"]});
        let (_, mut earlier) = take(&prior)?;
        earlier.as_object_mut().unwrap().shift_remove("records");
        let mut current = row.clone();
        current.as_object_mut().unwrap().shift_remove("records");
        let mut by_record = earlier["by_record"].clone();
        for (i, local) in current["by_record"].as_object().unwrap() {
            by_record[i]
                .as_array_mut()
                .unwrap()
                .extend_from_slice(local.as_array().unwrap());
        }
        row["excluded"]
            .as_array_mut()
            .unwrap()
            .retain(|r| by_record[id(r)][0].is_null());
        row["by_record"] = by_record;
        row["facts"] = earlier["facts"].clone();
        row["facts"]
            .as_array_mut()
            .unwrap()
            .extend_from_slice(current["facts"].as_array().unwrap());
        row["by_fact"] = earlier["by_fact"].clone();
        for (f, ids) in current["by_fact"].as_object().unwrap() {
            row["by_fact"][f] = ids.clone();
        }
        row["prior"] = earlier;
        row["current"] = current;
    }
    Ok(json!({"phase":phase, "row":row, "prior":prior}))
}

// 以约分后的正有理数核对同一次实服，超出表示范围时报错，不作浮点近似。
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Quantity(u128, u128);

fn gcd(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

impl Quantity {
    fn reduced(n: u128, d: u128) -> Self {
        let g = gcd(n, d);
        Self(n / g, d / g)
    }

    fn parse(s: &str) -> Result<Self> {
        let s = s.trim();
        let negative = s.starts_with('-');
        let s = s.strip_prefix(['+', '-']).unwrap_or(s);
        let s: String = s
            .chars()
            .map(|c| match c {
                '０'..='９' => (b'0' + (c as u32 - '０' as u32) as u8) as char,
                _ => c,
            })
            .collect();
        let digits = |p: &str| -> Result<u128> {
            ensure!(p.bytes().all(|c| c.is_ascii_digit()), "实服量不合法");
            p.parse().context("实服量不合法或超出有理数范围")
        };
        let (n, d) = if let Some((num, den)) = s.split_once('/') {
            (digits(num)?, digits(den)?)
        } else {
            let (num, exp) = if let Some((num, power)) = s.split_once(['e', 'E']) {
                (num, power.parse::<i32>().context("实服量不合法")?)
            } else {
                (s.as_str(), 0)
            };
            let (whole, part) = num.split_once('.').unwrap_or((num, ""));
            let n = digits(&format!("{whole}{part}"))?;
            let scale = exp
                .checked_sub(i32::try_from(part.len())?)
                .context("实服量指数过大")?;
            let factor = 10u128
                .checked_pow(scale.unsigned_abs())
                .context("实服量指数过大")?;
            if scale >= 0 {
                (n.checked_mul(factor).context("实服量超出有理数范围")?, 1)
            } else {
                (n, factor)
            }
        };
        ensure!(d > 0, "实服量不合法");
        ensure!(n > 0 && !negative, "实服量须为正");
        Ok(Self::reduced(n, d))
    }

    fn plus(self, other: Self) -> Result<Self> {
        let g = gcd(self.1, other.1);
        let a = other.1 / g;
        let b = self.1 / g;
        let msg = "累计实服量超出有理数范围";
        let n = self
            .0
            .checked_mul(a)
            .and_then(|x| x.checked_add(other.0.checked_mul(b)?))
            .context(msg)?;
        Ok(Self::reduced(n, self.1.checked_mul(a).context(msg)?))
    }
}

impl std::fmt::Display for Quantity {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.0)?;
        if self.1 > 1 {
            write!(f, "/{}", self.1)?;
        }
        Ok(())
    }
}

struct Dose<'a> {
    event: &'a str,
    ids: Vec<&'a str>,
    batch: &'a str,
    medicine: &'a str,
    time: &'a Value,
    ordinal: Option<u64>,
    amount: Option<(&'a str, Quantity)>,
}

fn read_amount(a: &Value) -> Result<(&str, Quantity)> {
    let msg = "实服量须为正有理数并带单位";
    ensure!(
        a.as_object().is_some_and(|o| o.len() == 2) && text(&a["unit"]),
        "{msg}"
    );
    let v = &a["value"];
    let q = if let Some(s) = v.as_str() {
        Quantity::parse(s)?
    } else {
        ensure!(v.is_u64() || v.is_i64(), "{msg}");
        Quantity(
            v.as_u64().filter(|n| *n > 0).context("实服量须为正")? as u128,
            1,
        )
    };
    Ok((a["unit"].as_str().unwrap(), q))
}

/// 不从方文补写服量。用量累计只取同一发作、已知、实服且能归入同一剂的事件。
pub fn amounts(row: &Value) -> Result<Value> {
    let cfg = settings()?;
    let protocol = &cfg["protocol"];
    let data = crate::config::json("inputs.json")?;
    let d = &row["decision"];
    let order = Order::new(d)?;
    let rows = row["records"].as_array().context("原记录须为列表")?;
    let facts = row["facts"].as_array().context("须给已核准的复察事实")?;
    let visible = rows.iter().filter(|r| {
        r["kind"] == protocol["dose"]
            && r.get("status").is_none_or(|s| *s == protocol["explicit"])
            && r["fact"].as_str().and_then(|s| reserved(s, cfg, data)) == Some(&protocol["dose"])
            && same(r, d, &IDENTITY)
            && order.le(&r["occurred"], &r["known"])
            && order.le(&r["known"], &d["at"])
    });
    let (mut doses, mut unknown, mut conflicts) = (Vec::new(), Vec::new(), Vec::new());
    for (event, members) in groups(visible, |r| r["event"].as_str().unwrap_or_default()) {
        ensure!(
            !event.is_empty() && members.iter().all(|r| text(&r["id"])),
            "原记录不全"
        );
        let ids = members.iter().map(|r| id(r)).collect::<Vec<_>>();
        let (mut lots, mut steps, mut volumes) = (HashSet::new(), HashSet::new(), HashSet::new());
        for r in &members {
            if !r["amount"].is_null() {
                volumes.insert(read_amount(&r["amount"])?);
            }
            if !r["ordinal"].is_null() {
                steps.insert(
                    r["ordinal"]
                        .as_u64()
                        .filter(|i| *i > 0)
                        .context("实服次序须为正整数")?,
                );
            }
            let lot = &r["batch"];
            if provided(lot) {
                lots.insert(
                    lot.as_str()
                        .filter(|s| !s.trim().is_empty())
                        .context("一剂标识无效")?,
                );
            }
        }
        let first = members[0];
        if members
            .iter()
            .any(|r| !same(r, first, &["fact", "occurred"]))
            || lots.len() > 1
            || steps.len() > 1
            || volumes.len() > 1
        {
            conflicts
                .push(json!({"reason":"同一实服的制本、时点、药剂、序号或用量不一致","ids":ids}));
            continue;
        }
        let Some(batch) = lots.into_iter().next() else {
            unknown.push(json!({"reason":"尚不能归入一剂", "ids":ids}));
            continue;
        };
        doses.push(Dose {
            event,
            ids,
            batch,
            medicine: first["fact"].as_str().unwrap(),
            time: &first["occurred"],
            ordinal: steps.into_iter().next(),
            amount: volumes.into_iter().next(),
        });
    }
    let mut batches = Vec::new();
    let refs = &data["amounts"];
    for (batch, events) in groups(&doses, |a| a.batch) {
        let medicine = events[0].medicine;
        let limits = cfg["doses"].get(medicine).context("实服条件未登记")?;
        let mut numbers = HashSet::new();
        if events
            .iter()
            .any(|a| a.medicine != medicine || a.ordinal.is_some_and(|n| !numbers.insert(n)))
        {
            conflicts.push(json!({"reason":"一剂内有不同制本或同序异次","batch":batch}));
            continue;
        }
        let (mut problems, mut missing, mut detail) = (Vec::new(), Vec::new(), Vec::new());
        let mut totals = HashMap::<&str, Quantity>::new();
        let mut observed = Map::new();
        for a in &events {
            let amount = if let Some((unit, q)) = a.amount {
                let total = match totals.get(unit) {
                    Some(t) => t.plus(q)?,
                    None => q,
                };
                totals.insert(unit, total);
                observed.insert(unit.into(), json!(total.to_string()));
                if let Some(single) = limits["single"].as_str()
                    && unit == limits["unit"]
                    && q != Quantity::parse(single)?
                {
                    problems.push(format!(
                        "{} {}",
                        limits["singleError"].as_str().context("缺服量说明")?,
                        a.event
                    ));
                }
                json!({"unit":unit, "value":q.to_string()})
            } else {
                missing.push(format!("实服量未给 {}", a.event));
                Value::Null
            };
            if let Some(n) = a.ordinal {
                for t in &events {
                    if t.ordinal.is_some_and(|m| m > n) && order.le(t.time, a.time) {
                        problems.push(format!("服次与事件先后相抵 {}", t.event));
                    }
                }
                if d["dose"].as_str().is_some_and(|i| a.ids.contains(&i))
                    && facts.iter().any(|f| {
                        (*f == protocol["firstDose"] && n != 1)
                            || (f.as_str().and_then(|s| s.strip_prefix('!'))
                                == protocol["firstDose"].as_str()
                                && n == 1)
                    })
                {
                    problems.push(format!("初服记录与序号相抵 {}", a.event));
                }
            } else {
                missing.push(format!("服次未给 {}", a.event));
            }
            detail.push(json!({"event":a.event,"ids":a.ids,"medicine":medicine,
                "time":a.time,"ordinal":a.ordinal,"amount":amount}));
        }
        if let Some(unit) = limits["unit"].as_str() {
            for (key, amount) in limits["refs"].as_object().context("缺剂量出处")? {
                ensure!(refs[key]["object"] == *amount, "原量词变动 {key}");
            }
            let bound = limits["total"].as_u64().context("缺同剂煮取量")?;
            if totals
                .get(unit)
                .is_some_and(|q| q.0.div_ceil(q.1) > u128::from(bound))
            {
                problems.push(
                    limits["totalError"]
                        .as_str()
                        .context("缺累计量说明")?
                        .into(),
                );
            }
            if totals.keys().any(|u| *u != unit) {
                missing.push("与原煮取量单位不同，未换算".into());
            }
            if let Some(max) = limits["count"].as_u64()
                && (events.len() as u64 > max || numbers.iter().any(|n| *n > max))
            {
                problems.push(limits["countError"].as_str().context("缺服次说明")?.into());
            }
        } else {
            missing.push(limits["gap"].as_str().context("缺未定量说明")?.into());
        }
        batches.push(
            json!({"batch":batch, "medicine":medicine, "events":detail, "observed":observed,
            "conflicts":problems, "missing":missing}),
        );
    }
    Ok(
        json!({"batches":batches, "unresolved":unknown, "conflicts":conflicts, "sources":refs,
        "limit":cfg["limit"]}),
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    fn first() -> Value {
        json!({"patient":"P1", "course":"C1", "episode":"A1", "visit":"V1", "phase":"初诊", "at":2})
    }

    fn record(d: &Value, i: &str, k: &str, f: &str, extra: Value) -> Value {
        let mut r = json!({"id":i,"event":i,"kind":k,"raw":f,"fact":f,"source":"示例记录",
            "occurred":d["at"], "known":d["at"]});
        for field in IDENTITY.iter().chain(&VISIT) {
            r[*field] = d[*field].clone();
        }
        r.as_object_mut()
            .unwrap()
            .extend(extra.as_object().unwrap().clone());
        r
    }

    #[test]
    fn mask_and_dispute() -> Result<()> {
        let d = first();
        let mut case = json!({"decision":d,"records":[
            record(&d,"Q1","问","头痛",json!({})),
            record(&d,"Q2","问","身热",json!({})),
            record(&d,"O1","望","汗出",json!({})),
            record(&d,"Q3","问","恶风",json!({"occurred":1,"known":3})),
            record(&d,"Q4","问","口渴",json!({"patient":"P2"})),
            record(&d,"Q5","问","发热",json!({"visit":"V2","phase":"复诊","occurred":4,"known":4})),
            record(&d,"C1","病类","太阳病",json!({})),
            record(&d,"A1","医嘱","拟用桂枝汤",json!({"fact":null})),
            record(&d,"U","闻","咳声",json!({"fact":null})),
        ]});
        let row = prepare(&case)?;
        assert_eq!(row["row"]["facts"], json!(["头痛", "身热", "汗出"]));
        assert_eq!(row["row"]["excluded"][5]["reason"], "未编码");
        case["decision"]["reveal"] = json!(["病类"]);
        case["records"].as_array_mut().unwrap().push(record(
            &d,
            "Q6",
            "问",
            "!头痛",
            json!({"source":"乙"}),
        ));
        assert_eq!(collect(&case)?["facts"], json!(["身热", "汗出", "太阳病"]));
        case["records"][9]["event"] = json!("Q1");
        let row = collect(&case)?;
        assert_eq!(
            row["facts"],
            json!(["头痛", "身热", "汗出", "太阳病", "!头痛"])
        );
        assert_eq!(
            row["disputes"],
            json!([{"term":"头痛","ids":["Q1","Q6"],"aligned":true}])
        );
        Ok(())
    }

    #[test]
    fn sides_and_order() -> Result<()> {
        let mut d = first();
        d["at"] = json!("决定");
        d["before"] = json!([["切", "知"], ["知", "决定"]]);
        let mut c = json!({"decision":d,"records":[
            record(&d,"M1","切","右脉洪大而数",json!({"occurred":"切","known":"知","pulse":{
                "report":"M","side":"右","site":"未详","pressure":"未详","mode":"原称"}})),
            record(&d,"M2","切","左脉小于右",json!({"occurred":"切","known":"知","pulse":{
                "report":"M","side":"左","site":"未详","pressure":"未详","mode":"比较","reference":"右"}})),
            record(&d,"Q","问","口渴",json!({"known":null}))
        ]});
        assert_eq!(
            prepare(&c)?["row"]["facts"],
            json!(["右脉洪大而数", "左脉小于右"])
        );
        c["records"][1]["pulse"]["pressure"] = json!("按");
        assert_eq!(collect(&c)?["facts"], json!([]));
        c["decision"]["before"][1][1] = json!("切");
        assert!(collect(&c).is_err());
        Ok(())
    }

    fn review() -> Value {
        let d = first();
        let mut later = d.clone();
        later["phase"] = json!("复察");
        later["at"] = json!(4);
        later["visit"] = json!("V2");
        later["dose"] = json!("D1");
        let a = record(
            &d,
            "D1",
            "实服",
            "已服仲景桂枝汤",
            json!({"phase":"服药","occurred":3,"known":3,
            "batch":"B1","ordinal":1,"amount":{"unit":"升","value":1}}),
        );
        let mut duplicate = a.clone();
        duplicate["id"] = json!("D1copy");
        let b = record(
            &d,
            "D2",
            "实服",
            "已服仲景桂枝汤",
            json!({"phase":"服药","occurred":5,"known":5,
            "batch":"B1","ordinal":2,"amount":{"unit":"升","value":"5/2"}}),
        );
        json!({"decision":later,"prior":d,"records":[
            record(&d,"Q1","问","头痛",json!({})),a,duplicate,b,
            record(&later,"R1","复察","初服",json!({"dose":"D1"})),
            record(&later,"R2","复察","服后汗出",json!({"dose":"D1"})),
            record(&later,"R3","复察","病差",json!({"dose":"D1"})),
            record(&later,"R4","复察","不知",json!({"dose":"D0"}))
        ]})
    }

    #[test]
    fn history_and_doses() -> Result<()> {
        let mut c = review();
        let result = prepare(&c)?;
        let row = &result["row"];
        assert_eq!(row["prior"]["facts"], json!(["头痛"]));
        assert_eq!(
            row["current"]["facts"],
            json!(["已服仲景桂枝汤", "初服", "服后汗出", "病差"])
        );
        let actual = amounts(row)?;
        assert_eq!(actual["batches"][0]["observed"], json!({"升":"1"}));
        assert_eq!(
            actual["batches"][0]["events"][0]["ids"],
            json!(["D1", "D1copy"])
        );
        c["decision"]["at"] = json!(6);
        let later = amounts(&prepare(&c)?["row"])?;
        assert_eq!(later["batches"][0]["observed"], json!({"升":"7/2"}));
        assert_eq!(
            later["batches"][0]["conflicts"].as_array().unwrap().len(),
            2
        );
        c["records"][2]["ordinal"] = json!(3);
        assert_eq!(
            amounts(&collect(&c)?)?["conflicts"][0]["ids"],
            json!(["D1", "D1copy"])
        );
        c["records"][1]["kind"] = json!("医嘱");
        assert!(prepare(&c).is_err());
        assert_eq!(collect(&c)?["facts"], json!([]));
        for key in IDENTITY {
            let mut changed = review();
            changed["prior"][key] = json!("其他");
            assert!(prepare(&changed).is_err());
        }
        Ok(())
    }

    #[test]
    fn domains_and_fractions() -> Result<()> {
        assert_eq!(
            prepare(&json!({"facts":["头痛","!口渴"]}))?["row"]["by_fact"]["!口渴"],
            json!(["e2"])
        );
        for bad in [
            json!({"facts":["初服"]}),
            json!({"facts":["头痛","头痛"]}),
            json!({"facts":["W4G"]}),
            json!({"facts":["发热"],"scope":"SH"}),
        ] {
            assert!(prepare(&bad).is_err());
        }
        assert_eq!(
            Quantity::parse("2.5e-1")?.plus(Quantity::parse("1/4")?)?,
            Quantity(1, 2)
        );
        for bad in ["0", "-2", "1/0", "0.1/3", "1e99999", "1_000", "1 / 2"] {
            assert!(Quantity::parse(bad).is_err());
        }
        Ok(())
    }
}
