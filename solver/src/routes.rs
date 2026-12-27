//! 共用的条件表。观察只沿显式有向边传递，处置、解释和参考制本不能倒填观察。
//! 以出现次序对齐同一材料的药位，逐位保留原量与处理。合方倍率另按给定量制试算。
use crate::versions::Versions;
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

fn table(topic: &str) -> Result<&'static Value> {
    crate::config::json(match topic {
        "variants" => "variants.json",
        "paired" => "paired.json",
        "concurrent" => "concurrent.json",
        _ => anyhow::bail!("未注册的条件表 {topic}"),
    })
}
fn config() -> Result<&'static Value> {
    crate::config::json("routes.json")
}
fn array(x: &Value) -> Result<&[Value]> {
    x.as_array().map(Vec::as_slice).context("缺少列表")
}
fn text(x: &Value) -> Result<&str> {
    x.as_str().filter(|s| !s.is_empty()).context("缺少非空名称")
}
fn literal(x: &Value) -> Result<&str> {
    let k = text(x)?;
    ensure!(
        !k.trim_start_matches('!').trim().is_empty() && !k.starts_with("!!"),
        "非法有号事实 {k}"
    );
    Ok(k)
}
fn flip(k: &str) -> String {
    k.strip_prefix('!')
        .map(str::to_owned)
        .unwrap_or_else(|| format!("!{k}"))
}
fn subset(x: &Value, keys: &[&str]) -> Value {
    Value::Object(
        keys.iter()
            .filter_map(|k| x.get(k).map(|a| (k.to_string(), a.clone())))
            .collect(),
    )
}

fn closure<'a>(spec: &'a Value, given: &'a [Value]) -> Result<(BTreeSet<&'a str>, Vec<Value>)> {
    let mut links: BTreeMap<_, Vec<_>> = BTreeMap::new();
    for edge in array(&spec["links"])? {
        let [from, to] = array(edge)? else {
            anyhow::bail!("对应须为一对有号事实")
        };
        links.entry(literal(from)?).or_default().push(literal(to)?);
    }
    let mut seen = given.iter().map(literal).collect::<Result<BTreeSet<_>>>()?;
    let mut queue: VecDeque<_> = seen.iter().copied().collect();
    let mut trace = vec![];
    while let Some(k) = queue.pop_front() {
        for &next in links.get(k).into_iter().flatten() {
            if seen.insert(next) {
                trace.push(json!([k, next]));
                queue.push_back(next);
            }
        }
    }
    Ok((seen, trace))
}

fn status(row: &Value, seen: &BTreeSet<&str>) -> Result<Value> {
    let mut answer = row.clone();
    let mut missing = vec![];
    let mut opposed = vec![];
    for target in array(&row["needs"])? {
        let k = literal(target)?;
        if seen.contains(flip(k).as_str()) {
            opposed.push(k);
        } else if !seen.contains(k) {
            missing.push(k);
        }
    }
    let mut blocked = vec![];
    let mut uncertain = vec![];
    for group in row
        .get("blocks")
        .map(array)
        .transpose()?
        .unwrap_or_default()
    {
        let terms = array(group)?
            .iter()
            .map(literal)
            .collect::<Result<Vec<_>>>()?;
        if terms.iter().all(|s| seen.contains(s)) {
            blocked.push(group);
        } else if terms.iter().all(|s| !seen.contains(flip(s).as_str())) {
            uncertain.push(group);
        }
    }
    answer["matched"] = json!(missing.is_empty() && opposed.is_empty());
    answer["missing"] = json!(missing);
    answer["opposed"] = json!(opposed);
    answer["blocked"] = json!(blocked);
    answer["uncertain_blocks"] = json!(uncertain);
    Ok(answer)
}

fn version<'a>(vs: &'a Versions, r: &Value) -> Result<&'a Value> {
    let book = text(&r["book"])?;
    let line = r["line"].as_u64().context("缺少药列行号")?;
    vs.iter()
        .find(|v| v["book"] == book && v["line"] == line)
        .with_context(|| format!("缺制本 {book} {line}"))
}

fn summary(v: &Value) -> Result<Value> {
    let mut out = subset(
        v,
        &["id", "book", "line", "name", "title", "slots", "ratios"],
    );
    let texts = array(&v["locations"])?
        .iter()
        .map(|k| Ok(&v["sources"][text(k)?]))
        .collect::<Result<Vec<_>>>()?;
    out["texts"] = json!(texts);
    out["post"] = Value::Array(
        array(&v["post"])?
            .iter()
            .map(|p| {
                subset(
                    p,
                    &[
                        "id", "quote", "subject", "relation", "object", "mode", "when", "unless",
                        "timing", "args",
                    ],
                )
            })
            .collect(),
    );
    Ok(out)
}

// 同一种材料出现多次时保留全部出现，不用映射表覆盖重复药位。
fn differences(before: &Value, after: &Value) -> Result<Value> {
    let original = array(&before["slots"])?;
    let target = array(&after["slots"])?;
    let mut taken = BTreeSet::new();
    let mut slots = vec![];
    for source in original {
        let key = text(&source["material"])?;
        let dest = target
            .iter()
            .enumerate()
            .find(|(i, t)| t["material"] == key && !taken.contains(i));
        if let Some((i, t)) = dest {
            taken.insert(i);
            let changed: Vec<_> = [
                "position",
                "role",
                "quantity",
                "proportions",
                "process",
                "subsidiary",
            ]
            .into_iter()
            .filter(|&k| source[k] != t[k])
            .collect();
            slots.push(json!({"material":key,"before":source["position"],"after":t["position"],"changed":changed}));
        } else {
            slots.push(json!({"material":key,"before":source["position"],"after":null,"changed":["removed"]}));
        }
    }
    for (i, t) in target.iter().enumerate() {
        if !taken.contains(&i) {
            slots.push(json!({"material":t["material"],"before":null,"after":t["position"],"changed":["added"]}));
        }
    }
    // 保留两边的原句。条件和时点均相同才标作共同，转引不作等价替换。
    let a = array(&before["post"])?;
    let b = array(&after["post"])?;
    let mut common = vec![];
    let mut left = vec![];
    let mut right = vec![];
    taken.clear();
    for x in a {
        if let Some((i, y)) = b.iter().enumerate().find(|(i, y)| {
            !taken.contains(i)
                && [
                    "quote", "relation", "object", "mode", "when", "unless", "timing",
                ]
                .iter()
                .all(|&k| x[k] == y[k])
        }) {
            taken.insert(i);
            common.push(json!([x["id"], y["id"]]));
        } else {
            left.push(&x["id"]);
        }
    }
    for (i, y) in b.iter().enumerate() {
        if !taken.contains(&i) {
            right.push(&y["id"]);
        }
    }
    Ok(
        json!({"reference":before,"slots":slots,"post":{"same":common,"before_only":left,"after_only":right}}),
    )
}

#[derive(Copy, Clone, Eq, PartialEq)]
struct Ratio(u128, u128);
impl Ratio {
    fn new(a: u128, b: u128) -> Result<Self> {
        ensure!(b > 0, "量比分母为零");
        let (mut x, mut y) = (a, b);
        while y != 0 {
            (x, y) = (y, x % y);
        }
        Ok(Self(a / x, b / x))
    }
    fn term(v: &Value) -> Result<Self> {
        let n = v["numerator"].as_u64().context("缺分子")?;
        ensure!(n > 0, "正量");
        Self::new(
            n.into(),
            v["denominator"].as_u64().context("缺分母")?.into(),
        )
    }
    fn integer(v: &Value) -> Result<Self> {
        let n = v.as_u64().context("缺单位换算或次数")?;
        ensure!(n > 0, "倍率和次数须为正");
        Ok(Self(n.into(), 1))
    }
    fn times(self, r: Self) -> Result<Self> {
        let (a, b) = (Self::new(self.0, r.1)?, Self::new(r.0, self.1)?);
        Self::new(
            a.0.checked_mul(b.0).context("倍率分子超界")?,
            a.1.checked_mul(b.1).context("倍率分母超界")?,
        )
    }
    fn over(self, r: Self) -> Result<Self> {
        self.times(Self::new(r.1, r.0)?)
    }
    fn plus(self, r: Self) -> Result<Self> {
        let (l, h) = (self.0.checked_mul(r.1), r.0.checked_mul(self.1));
        Self::new(
            l.zip(h)
                .and_then(|(i, j)| i.checked_add(j))
                .context("合量超界")?,
            self.1.checked_mul(r.1).context("合量分母超界")?,
        )
    }
    fn show(self) -> String {
        if self.1 == 1 {
            self.0.to_string()
        } else {
            format!("{}/{}", self.0, self.1)
        }
    }
}
type Amounts<'a> = BTreeMap<&'a str, (&'a str, Ratio)>;
fn measure<'a>(value: &'a Value, rates: &Value) -> Result<(&'a str, Ratio)> {
    let terms = array(&value["terms"])?;
    let dim = text(&terms.first().context("量词为空")?["dimension"])?;
    let mut total = Ratio(0, 1);
    for t in terms {
        ensure!(t["dimension"] == dim, "异量纲相加");
        total = total.plus(Ratio::term(t)?.times(Ratio::integer(&rates[text(&t["unit"])?])?)?)?;
    }
    Ok((dim, total))
}
fn amounts<'a>(version: &'a Value, rates: &Value) -> Result<Amounts<'a>> {
    let mut out = BTreeMap::new();
    for s in array(&version["slots"])? {
        ensure!(
            out.insert(text(&s["material"])?, measure(&s["quantity"], rates)?)
                .is_none(),
            "混合量试算需要单一药位"
        );
    }
    Ok(out)
}

fn calculate(vs: &Versions, spec: &Value, r: &Value) -> Result<Value> {
    let cfg = config()?;
    let target = version(vs, r)?;
    let (a, b, c) = (
        amounts(version(vs, &r["base"])?, &spec["rates"])?,
        amounts(version(vs, &r["other"])?, &spec["rates"])?,
        amounts(target, &spec["rates"])?,
    );
    let [left, right] = array(&spec["anchors"])? else {
        anyhow::bail!("两制本各须一个锚点")
    };
    let (u, v) = (text(left)?, text(right)?);
    ensure!(
        a.contains_key(u)
            && b.contains_key(v)
            && !b.contains_key(u)
            && !a.contains_key(v)
            && a.keys().chain(b.keys()).copied().collect::<BTreeSet<_>>()
                == c.keys().copied().collect(),
        "药列或锚点不合"
    );
    let (x, y) = (c[u].1.over(a[u].1)?, c[v].1.over(b[v].1)?);
    let (mut wanted, mut mixed, mut different) = (json!({}), json!({}), vec![]);
    for row in array(&target["slots"])? {
        let k = text(&row["material"])?;
        let mut total = Ratio(0, 1);
        for (source, factor) in [(&a, x), (&b, y)] {
            if let Some(&(dim, qty)) = source.get(k) {
                ensure!(dim == c[k].0, "同药位量纲不同，{k}");
                total = total.plus(factor.times(qty)?)?;
            }
        }
        wanted[k] = json!(c[k].1.show());
        mixed[k] = json!(total.show());
        if total != c[k].1 {
            different.push(k);
        }
    }
    let fields = &cfg["volume_fields"];
    let q = &r["post"]["quantities"];
    let entries = |role: &str| -> Result<&[Value]> { array(&q[text(&fields[role])?]) };
    let volume = |role: &str| -> Result<Ratio> {
        let [record] = entries(role)? else {
            anyhow::bail!("体积项不唯一")
        };
        let (d, n) = measure(record, &spec["units"])?;
        ensure!(d == cfg["volume_dimension"], "体积量纲不合");
        Ok(n)
    };
    let mut terms = vec![];
    for record in entries("portions")? {
        terms.extend(array(&record["terms"])?);
    }
    let [p1, p2] = terms.as_slice() else {
        anyhow::bail!("两方份量不全")
    };
    ensure!(
        p1["unit"] == p2["unit"] && p1["dimension"] == p2["dimension"],
        "份数单位不同"
    );
    let (a1, a2) = (Ratio::term(p1)?, Ratio::term(p2)?);
    let sum = a1.plus(a2)?;
    let combined = q
        .get(text(&fields["combined"])?)
        .map(|_| volume("combined"))
        .transpose()?;
    let serving = if q.get(text(&fields["serving"])?).is_some() {
        volume("serving")?
    } else {
        let post = text(&r["post"]["text"])?;
        let matches: Vec<_> = cfg["equal_servings"]
            .as_object()
            .context("缺分服条件")?
            .iter()
            .filter(|(s, _)| post.contains(*s))
            .collect();
        let [(_, count)] = matches.as_slice() else {
            anyhow::bail!("分服次数未定")
        };
        combined.context("缺合量")?.over(Ratio::integer(count)?)?
    };
    let repeat_numeric = r
        .get("repeat")
        .map(|item| -> Result<_> { Ok(amounts(version(vs, item)?, &spec["rates"])? == c) })
        .transpose()?;
    Ok(
        json!({"id":r["id"],"scale":[x.show(),y.show()],"target":wanted,"mixed":mixed,
        "different":different,"by_volume":[a1.over(sum)?.times(serving)?.show(),a2.over(sum)?.times(serving)?.show()],
        "combined":combined.map(Ratio::show),"water":volume("water")?.show(),"capacity":volume("yield")?.over(volume("dose")?)?.show(),
        "repeat_numeric":repeat_numeric}),
    )
}

fn enrich(vs: &Versions, spec: &Value, answer: &mut Value) -> Result<()> {
    if answer["matched"] != true || answer["line"].is_null() {
        return Ok(());
    }
    let v = version(vs, answer)?;
    ensure!(
        v["name"] == answer["name"],
        "方名与药列不符，{}",
        answer["id"]
    );
    let version_summary = summary(v)?;
    let mut comparisons = json!({});
    for field in array(&config()?["references"])? {
        let k = text(field)?;
        if let Some(reference) = answer.get(k) {
            let before = summary(version(vs, reference)?)?;
            comparisons[k] = differences(&before, &version_summary)?;
        }
    }
    if spec.get("anchors").is_some() && answer.get("other").is_some() {
        answer["calculation"] = calculate(vs, spec, answer)?;
    }
    answer["comparisons"] = comparisons;
    answer["version"] = version_summary;
    Ok(())
}

pub fn query(versions: &Versions, topic: &str, req: &Value) -> Result<Value> {
    let spec = table(topic)?;
    let obj = req.as_object().context("条件查询应为对象")?;
    if req["calculate"] == true {
        ensure!(
            obj.len() == 1 && spec.get("anchors").is_some(),
            "量比试算单独查询，且须提供锚点"
        );
        let comparisons = array(&spec["routes"])?
            .iter()
            .map(|r| calculate(versions, spec, r))
            .collect::<Result<Vec<_>>>()?;
        return Ok(json!({"calculations":comparisons}));
    }
    ensure!(obj.keys().all(|k| k == "facts"), "只接收观察 facts");
    let given = req.get("facts").map(array).transpose()?.unwrap_or_default();
    let (seen, trace) = closure(spec, given)?;
    if seen.iter().any(|s| seen.contains(flip(s).as_str())) {
        return Ok(json!({"status":"相抵","routes":[]}));
    }
    let mut out = spec.clone();
    let mut derived = vec![];
    for edge in &trace {
        derived.push(&edge[1]);
    }
    out["facts"] = json!(given);
    out["derived"] = json!(derived);
    out["trace"] = Value::Array(trace);
    let mut ids = BTreeSet::new();
    for section in ["routes", "side"] {
        let mut rows = vec![];
        for r in array(&spec[section])? {
            ensure!(ids.insert(text(&r["id"])?), "支号重复，{}", r["id"]);
            for source in array(&r["sources"])? {
                ensure!(
                    spec["sources"].get(text(source)?).is_some(),
                    "缺出处 {source}"
                );
            }
            let mut row = status(r, &seen)?;
            if section == "routes" {
                enrich(versions, spec, &mut row)?;
            }
            rows.push(row);
        }
        out[section] = Value::Array(rows);
    }
    Ok(out)
}

pub fn verify(versions: &Versions, topic: &str, req: &Value, out: &Value) -> Result<()> {
    ensure!(
        query(versions, topic, req)? == *out,
        "核对失败，条件或制本有别"
    );
    if req["calculate"] == true {
        return Ok(());
    }
    // 核对端逐轮扫描所有对应，检查每支的正反条件与禁例分组。
    let spec = table(topic)?;
    let mut known = req
        .get("facts")
        .map(array)
        .transpose()?
        .unwrap_or_default()
        .iter()
        .map(literal)
        .collect::<Result<BTreeSet<_>>>()?;
    loop {
        let n = known.len();
        for edge in array(&spec["links"])? {
            if known.contains(literal(&edge[0])?) {
                known.insert(literal(&edge[1])?);
            }
        }
        if known.len() == n {
            break;
        }
    }
    if known.iter().any(|k| known.contains(flip(k).as_str())) {
        ensure!(
            out["status"] == "相抵" && array(&out["routes"])?.is_empty(),
            "相抵时不能取方"
        );
        return Ok(());
    }
    let truth = |s: &str| {
        if known.contains(s) {
            1
        } else if known.contains(flip(s).as_str()) {
            -1
        } else {
            0
        }
    };
    for key in ["routes", "side"] {
        let originals = array(&spec[key])?;
        let answers = array(&out[key])?;
        ensure!(originals.len() == answers.len(), "漏支");
        for (r, a) in originals.iter().zip(answers) {
            for (field, value) in [("missing", 0), ("opposed", -1)] {
                let expected = array(&r["needs"])?
                    .iter()
                    .filter(|s| truth(s.as_str().unwrap_or_default()) == value);
                ensure!(expected.eq(array(&a[field])?.iter()), "未满足项不符");
            }
            for (field, value) in [("blocked", 1), ("uncertain_blocks", 0)] {
                let mut groups = vec![];
                for block in r.get("blocks").map(array).transpose()?.unwrap_or_default() {
                    let values = array(block)?
                        .iter()
                        .map(|s| truth(s.as_str().unwrap_or_default()));
                    if values.min().unwrap_or(1) == value {
                        groups.push(block);
                    }
                }
                ensure!(
                    groups.into_iter().eq(array(&a[field])?.iter()),
                    "禁例分组不符"
                );
            }
            if let Some(candidate) = a.get("version") {
                let source = version(versions, r)?;
                ensure!(
                    source["slots"] == candidate["slots"]
                        && array(&source["post"])?.iter().map(|p| &p["id"]).eq(array(
                            &candidate["post"]
                        )?
                        .iter()
                        .map(|p| &p["id"])),
                    "药位或方后错接"
                );
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn joint_conditions_and_conflicts() -> Result<()> {
        let vs = Versions::load(crate::config::root())?;
        for topic in ["variants", "paired", "concurrent"] {
            let spec = table(topic)?;
            for (i, r) in array(&spec["routes"])?.iter().enumerate() {
                let req = json!({"facts":r["needs"]});
                let result = query(&vs, topic, &req)?;
                verify(&vs, topic, &req, &result)?;
                ensure!(result["routes"][i]["matched"] == true, "完整给证未触发");
                ensure!(
                    result["routes"][i].get("version").is_some() != r["line"].is_null(),
                    "未定制本被填入"
                );
            }
            let link = &spec["links"][0];
            ensure!(
                query(
                    &vs,
                    topic,
                    &json!({"facts":[link[0],flip(text(&link[1])?)]})
                )?["status"]
                    == "相抵"
            );
        }
        Ok(())
    }
    #[test]
    fn doses_and_materials() -> Result<()> {
        let vs = Versions::load(crate::config::root())?;
        let req = json!({"facts":["太阳病","下后","脉促","胸满","微寒"]});
        let mut out = query(&vs, "variants", &req)?;
        let row = out["routes"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|r| r["line"] == 227)
            .unwrap();
        ensure!(row["comparisons"]["base"]["slots"][4]["changed"] == json!(["added"]));
        row["version"]["slots"][0]["quantity"] = Value::Null;
        ensure!(verify(&vs, "variants", &req, &out).is_err());
        let nums = query(&vs, "paired", &json!({"calculate":true}))?;
        ensure!(
            nums["calculations"][0]["capacity"] == "3"
                && nums["calculations"][1]["by_volume"] == json!(["20/3", "10/3"])
        );
        Ok(())
    }
}
