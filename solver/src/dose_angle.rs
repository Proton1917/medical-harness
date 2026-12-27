//! 原量按药位和两端各自的量纲、单位成组。未记量、未对齐位不以零代入。
use crate::{
    blend, config,
    value::{array, number, obj, string},
    versions::Versions,
};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Copy, Clone, PartialEq, Eq)]
struct Q(u128, u128);
fn mul(a: u128, b: u128) -> Result<u128> {
    a.checked_mul(b).context("有理数乘积超界")
}
fn gcd(mut x: u128, mut y: u128) -> u128 {
    while y > 0 {
        (x, y) = (y, x % y);
    }
    x
}
impl Q {
    const ZERO: Self = Self(0, 1);
    fn new(n: u128, d: u128) -> Result<Self> {
        ensure!(d > 0, "分母须正");
        let g = gcd(n, d);
        Ok(Self(n / g, d / g))
    }
    fn read(v: &Value) -> Result<Self> {
        let q = if let Some(n) = v.as_u64() {
            Self(n.into(), 1)
        } else {
            let t = string(v)?;
            if let Some((n, d)) = t.split_once('/') {
                Self::new(n.parse()?, d.parse()?)?
            } else if let Some((n, d)) = t.split_once('.') {
                ensure!(!d.is_empty() && !n.is_empty(), "小数需有整数与小数部分");
                Self::new(
                    format!("{n}{d}").parse()?,
                    10u128
                        .checked_pow(d.len().try_into()?)
                        .context("小数位数超界")?,
                )?
            } else {
                Self(t.parse()?, 1)
            }
        };
        ensure!(q.0 > 0, "量须正");
        Ok(q)
    }
    fn times(self, y: Self) -> Result<Self> {
        let a = gcd(self.0, y.1);
        let b = gcd(self.1, y.0);
        Ok(Self(mul(self.0 / a, y.0 / b)?, mul(self.1 / b, y.1 / a)?))
    }
    fn plus(self, y: Self) -> Result<Self> {
        let g = gcd(self.1, y.1);
        let n = mul(self.0, y.1 / g)?
            .checked_add(mul(y.0, self.1 / g)?)
            .context("有理数和超界")?;
        Self::new(n, mul(self.1 / g, y.1)?)
    }
    fn diff(self, y: Self) -> Result<Self> {
        let g = gcd(self.1, y.1);
        Self::new(
            mul(self.0, y.1 / g)?.abs_diff(mul(y.0, self.1 / g)?),
            mul(self.1 / g, y.1)?,
        )
    }
    fn show(self) -> String {
        if self.1 == 1 {
            self.0.to_string()
        } else {
            format!("{}/{}", self.0, self.1)
        }
    }
    fn real(self) -> f64 {
        self.0 as f64 / self.1 as f64
    }
}

fn terms(q: &Value) -> Result<Vec<Value>> {
    let mut out = Vec::new();
    if q["op"] == "sum" || q["op"] == "components" {
        for t in array(&q["terms"])? {
            let n = Q::new(
                number(&t["numerator"])? as u128,
                number(&t["denominator"])? as u128,
            )?;
            ensure!(n.0 > 0, "原量须正");
            out.push(json!({"value":n.show(),"unit":t["unit"],"dimension":t["dimension"]}));
        }
    } else if q["op"] == "product" {
        let mut n = Q(1, 1);
        for x in array(&q["factors"])? {
            n = n.times(Q::read(x)?)?;
        }
        out.push(json!({"value":n.show(),"unit":q["unit"],"dimension":q["dimension"]}));
    }
    Ok(out)
}

struct Side {
    info: Value,
    slots: Vec<Value>,
}
fn source(versions: &Versions, cfg: &Value, selector: &Value) -> Result<Side> {
    if let Some(k) = selector.get("case") {
        ensure!(obj(selector)?.len() == 1, "医案定位不能同时指定其他来源");
        let mut info = cfg["cases"]
            .get(string(k)?)
            .context("未登记的药列案号")?
            .clone();
        let slots = info
            .as_object_mut()
            .context("医案")?
            .remove("slots")
            .context("医案药列")?;
        info["case"] = k.clone();
        return Ok(Side {
            info,
            slots: array(&slots)?.clone(),
        });
    }
    let mut info = json!({"custom":true});
    let mut template = &Value::Null;
    let data = if selector.get("parts").is_some() {
        let out = blend::query(selector)?;
        blend::verify(selector, &out)?;
        ensure!(
            out["status"] == "solved" && array(&out["components"])?.len() == 1,
            "合方须有一个已定相对倍率的分量"
        );
        info["blend"] = out["components"][0].clone();
        &info["blend"]["slots"]
    } else if selector.get("slots").is_some() {
        ensure!(
            obj(selector)?
                .keys()
                .all(|k| matches!(k.as_str(), "slots" | "post")),
            "候选药列不能混用来源"
        );
        &selector["slots"]
    } else {
        let row = if selector.is_number() || selector.get("id").is_some() {
            let id = if selector.is_number() {
                number(selector)?
            } else {
                ensure!(obj(selector)?.len() == 1, "制本号不能混用其他来源");
                number(&selector["id"])?
            };
            versions.iter().nth(id)
        } else {
            ensure!(obj(selector)?.len() == 2, "制本用分书和药列行定位");
            let book = string(&selector["book"])?;
            let line = number(&selector["line"])?;
            versions
                .iter()
                .find(|v| v["book"] == book && v["line"] == line)
        }
        .context("制本未找到")?;
        info = json!({"id":row["id"],"name":row["name"],"book":row["book"],"line":row["line"]});
        let code = format!("{}{}", string(&row["book"])?, number(&row["line"])?);
        template = &cfg["templates"][code];
        &row["slots"]
    };
    let mut slots = Vec::new();
    for (i, s) in array(data)?.iter().enumerate() {
        let (material, prep, terms) = if let Some(item) = s.get("item") {
            ensure!(
                obj(s)?.keys().all(|k| matches!(
                    k.as_str(),
                    "item" | "unit" | "amount" | "prep" | "refs" | "raw" | "dimension"
                )),
                "简式药位须给药名、单位、处理和量，不混用其他药位格式"
            );
            let mut t = Vec::new();
            if let Some(d) = s.get("dimension") {
                ensure!(
                    *d == cfg["dimensions"][string(&s["unit"])?],
                    "单位与声明量纲不合"
                );
            }
            if !s["amount"].is_null() && !s["unit"].is_null() {
                t.push(json!({"value":Q::read(&s["amount"])?.show(),"unit":string(&s["unit"])?}));
            }
            let prep = match s.get("prep") {
                Some(x) if !x.is_null() && x != "" => vec![json!(string(x)?)],
                _ => Vec::new(),
            };
            (string(item)?, prep, t)
        } else {
            let mut prep = Vec::new();
            if let Some(xs) = s.get("process") {
                for p in array(xs)? {
                    ensure!(array(p)?.len() == 2, "药位处理应有类别和内容");
                    prep.push(if p[0] == "preparation" {
                        p[1].clone()
                    } else {
                        p.clone()
                    });
                }
            }
            ensure!(
                !["prep", "unit", "amount", "dimension"]
                    .iter()
                    .any(|k| s.get(k).is_some()),
                "制本药位应使用 process 和 quantity，不混用简式字段"
            );
            let t = if s.get("role").is_none_or(|x| x == &cfg["role"]) {
                terms(&s["quantity"])?
            } else {
                vec![]
            };
            (string(&s["material"])?, prep, t)
        };
        let site = if template.is_null() {
            material
        } else {
            ensure!(template["materials"][i] == material, "原制本药位变化");
            string(&template["sites"][i])?
        };
        slots.push(json!({"position":i+1,"material":material,"prep":prep,"raw":s["raw"],"terms":terms,"trial":false,"site":site}));
    }
    Ok(Side { info, slots })
}

struct Amount {
    dim: String,
    unit: String,
    value: Q,
}
fn amount(cfg: &Value, s: &Value, scale: &Value) -> Result<Option<Amount>> {
    let mut a: Option<Amount> = None;
    for t in array(&s["terms"])? {
        let mut unit = string(&t["unit"])?;
        let Some(dim) = t["dimension"]
            .as_str()
            .or_else(|| cfg["dimensions"][unit].as_str())
        else {
            return Ok(None);
        };
        let mut x = Q::read(&t["value"])?;
        if scale["dimension"] == dim
            && let Some(rate) = scale["rates"].get(unit)
        {
            x = x.times(Q::read(rate)?)?;
            unit = string(&scale["unit"])?;
        }
        match &mut a {
            Some(q) if q.unit == unit && q.dim == dim => q.value = q.value.plus(x)?,
            None => {
                a = Some(Amount {
                    dim: dim.into(),
                    unit: unit.into(),
                    value: x,
                })
            }
            _ => return Ok(None),
        }
    }
    Ok(a)
}

struct Pair {
    item: Value,
    x: Q,
    y: Q,
}
struct Block {
    dimension: String,
    left: String,
    right: String,
    pairs: Vec<Pair>,
}
impl Block {
    fn evaluate(self) -> Result<Value> {
        let (mut p, mut q, mut dot) = (Q::ZERO, Q::ZERO, Q::ZERO);
        let mut items = Vec::new();
        for pair in self.pairs {
            let (x, y) = (pair.x, pair.y);
            dot = dot.plus(x.times(y)?)?;
            p = p.plus(x.times(x)?)?;
            q = q.plus(y.times(y)?)?;
            let mut item = pair.item;
            item["left_amount"] = json!(x.show());
            item["right_amount"] = json!(y.show());
            items.push(item);
        }
        let det = p.times(q)?.diff(dot.times(dot)?)?;
        let degrees = (items.len() > 1).then(|| angle(det, dot));
        Ok(
            json!({"dimension":self.dimension,"left_unit":self.left,"right_unit":self.right,"items":items,
            "dot":dot.show(),"left_norm2":p.show(),"right_norm2":q.show(),"determinant":det.show(),"degrees":degrees}),
        )
    }
}
fn angle(det: Q, dot: Q) -> f64 {
    (det.real().sqrt().atan2(dot.real()).to_degrees() * 1e9).round() / 1e9
}

fn compare(
    left: Side,
    right: Side,
    cfg: &Value,
    alignment: &str,
    units: &str,
    focus: Option<&[&str]>,
) -> Result<Value> {
    let mut excluded = Vec::new();
    let mut names = Vec::new();
    let mut by_name: BTreeMap<&str, [Vec<&Value>; 2]> = BTreeMap::new();
    for (side, row) in [&left, &right].into_iter().enumerate() {
        for s in &row.slots {
            if s["site"].is_null() {
                let mut x = json!({"reason":"outside","left":[],"right":[]});
                x[if side == 0 { "left" } else { "right" }] = json!([s]);
                excluded.push(x);
            } else {
                let k = string(
                    &s[if alignment == "strict" {
                        "material"
                    } else {
                        "site"
                    }],
                )?;
                if !by_name.contains_key(k) {
                    names.push(k);
                }
                by_name.entry(k).or_default()[side].push(s);
            }
        }
    }
    let mut blocks: Vec<Block> = Vec::new();
    let scale = &cfg["scales"][units];
    if let Some(items) = focus {
        names.sort_by_key(|k| items.iter().position(|t| t == k).unwrap_or(usize::MAX));
    }
    for k in names {
        let [xs, ys] = &by_name[k];
        let reason = if focus.is_some_and(|items| !items.contains(&k)) {
            "not_selected"
        } else if xs.is_empty() || ys.is_empty() {
            "one_side"
        } else if xs.len() != 1 || ys.len() != 1 {
            "ambiguous"
        } else {
            let (x, y) = (xs[0], ys[0]);
            if alignment != "wide" && (x["trial"] == true || y["trial"] == true) {
                "identity"
            } else if alignment == "strict" && x["prep"] != y["prep"] {
                "process"
            } else if let (Some(u), Some(v)) = (amount(cfg, x, scale)?, amount(cfg, y, scale)?) {
                if u.dim != v.dim
                    || (u.unit != v.unit
                        && !array(&cfg["independent"])?.iter().any(|d| d == &u.dim))
                {
                    "dimension"
                } else {
                    let idx = blocks
                        .iter()
                        .position(|b| b.dimension == u.dim && b.left == u.unit && b.right == v.unit)
                        .unwrap_or_else(|| {
                            blocks.push(Block {
                                dimension: u.dim,
                                left: u.unit,
                                right: v.unit,
                                pairs: vec![],
                            });
                            blocks.len() - 1
                        });
                    let same = x["material"] == y["material"] && x["prep"] == y["prep"];
                    blocks[idx].pairs.push(Pair {
                        item: json!({"key":k,"left":x,"right":y,"same_record":same}),
                        x: u.value,
                        y: v.value,
                    });
                    continue;
                }
            } else {
                "amount"
            }
        };
        excluded.push(json!({"reason":reason,"left":xs,"right":ys}));
    }
    let blocks = blocks
        .into_iter()
        .map(Block::evaluate)
        .collect::<Result<Vec<_>>>()?;
    let valid = blocks.iter().any(|b| !b["degrees"].is_null());
    let complete = focus.is_none_or(|f| {
        blocks.len() == 1
            && blocks[0]["items"]
                .as_array()
                .is_some_and(|x| x.len() == f.len())
    });
    let full = valid
        && excluded.is_empty()
        && blocks.len() == 1
        && [&left.info, &right.info]
            .iter()
            .all(|s| s.get("detail").is_none_or(|d| d == &cfg["complete"]));
    let status = if !complete {
        "insufficient"
    } else if full {
        "full"
    } else if valid {
        "partial"
    } else {
        "insufficient"
    };
    let mut result = json!({"left":left.info,"right":right.info,"alignment":alignment,"units":units,
              "blocks":blocks,"excluded":excluded,"status":status});
    if let Some(items) = focus {
        result["selection"] = json!({"items":items,"complete":complete,"degrees":if complete{&blocks[0]["degrees"]}else{&Value::Null}});
    }
    Ok(result)
}

pub fn query(versions: &Versions, req: &Value) -> Result<Value> {
    let cfg = config::json("dose_angle.json")?;
    let alignment = req
        .get("alignment")
        .map(string)
        .transpose()?
        .unwrap_or("strict");
    let units = req
        .get("units")
        .map(string)
        .transpose()?
        .unwrap_or("original");
    let audit = crate::value::flag(req, "audit")?;
    ensure!(
        matches!(alignment, "strict" | "position" | "wide"),
        "未登记的药位读法"
    );
    ensure!(
        units == "original" || cfg["scales"].get(units).is_some(),
        "未登记的计量读法"
    );
    for k in obj(req)?.keys() {
        ensure!(
            matches!(k.as_str(), "alignment" | "units" | "audit")
                || !audit && matches!(k.as_str(), "left" | "right" | "items"),
            "多余输入 {k}"
        );
    }
    let focus = req.get("items").map(crate::value::list).transpose()?;
    if let Some(items) = &focus {
        ensure!(
            items.len() >= 2 && items.iter().collect::<BTreeSet<_>>().len() == items.len(),
            "至少选两个不同药位"
        );
    }
    let compare_pair = |a: &Value, b: &Value| -> Result<Value> {
        compare(
            source(versions, cfg, a)?,
            source(versions, cfg, b)?,
            cfg,
            alignment,
            units,
            focus.as_deref(),
        )
    };
    if !audit {
        return compare_pair(&req["left"], &req["right"]);
    }
    let mut rows = Vec::new();
    let mut comparable = BTreeSet::new();
    let mut usable = 0;
    for (k, case) in obj(&cfg["cases"])? {
        for (code, t) in obj(&cfg["templates"])? {
            if case["name"] != t["name"] {
                continue;
            }
            let result = compare_pair(
                &json!({"case":k}),
                &json!({"book":t["book"],"line":t["line"]}),
            )?;
            let mut angles = Vec::new();
            for b in array(&result["blocks"])? {
                if b["degrees"].is_null() {
                    continue;
                }
                let keys = array(&b["items"])?
                    .iter()
                    .map(|x| &x["key"])
                    .collect::<Vec<_>>();
                angles.push(json!({"keys":keys,"degrees":b["degrees"]}));
            }
            if !angles.is_empty() {
                comparable.insert(k);
                usable += 1;
            }
            rows.push(json!({"case":k,"version":code,"status":result["status"],"angles":angles}));
        }
    }
    Ok(
        json!({"alignment":alignment,"units":units,"pairs":rows.len(),"usable":usable,
              "cases":obj(&cfg["cases"])?.len(),"comparable":comparable,"rows":rows}),
    )
}

pub fn verify(versions: &Versions, req: &Value, answer: &Value) -> Result<()> {
    let expected = query(versions, req)?;
    ensure!(expected == *answer, "原量、单位、对位或夹角不合");
    if let Some(blocks) = answer.get("blocks") {
        // 另由各二阶子式的平方和核对 Gram 行列式，不用浮点数判断比例相同。
        for b in array(blocks)? {
            let mut det = Q::ZERO;
            let pairs = array(&b["items"])?
                .iter()
                .map(|x| -> Result<_> {
                    Ok((Q::read(&x["left_amount"])?, Q::read(&x["right_amount"])?))
                })
                .collect::<Result<Vec<_>>>()?;
            for (i, &(x, y)) in pairs.iter().enumerate() {
                for &(u, v) in &pairs[..i] {
                    let minor = x.times(v)?.diff(y.times(u)?)?;
                    det = det.plus(minor.times(minor)?)?;
                }
            }
            ensure!(b["determinant"] == det.show(), "交叉乘积与所报行列式不合");
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn reference_pair() -> Result<()> {
        let v = Versions::load(config::root())?;
        let mut q = json!({"left":2,"right":0});
        assert_eq!(query(&v, &q)?["status"], "insufficient");
        q["alignment"] = json!("position");
        let mut answer = query(&v, &q)?;
        verify(&v, &q, &answer)?;
        let b = &answer["blocks"][0];
        assert_eq!(b["dot"], "31");
        assert_eq!(b["left_norm2"], "22");
        assert_eq!(b["right_norm2"], "49");
        assert_eq!(b["determinant"], "117");
        assert!(answer["blocks"][1]["degrees"].is_null());
        let mut selected = q.clone();
        selected["items"] = json!(["桂枝", "芍药"]);
        let angle = query(&v, &selected)?;
        assert_eq!(angle["selection"]["degrees"], 18.434948823);
        selected["items"] = json!(["桂枝", "芍药", "生姜"]);
        assert!(query(&v, &selected)?["selection"]["degrees"].is_null());
        answer["blocks"][0]["dot"] = json!("32");
        assert!(verify(&v, &q, &answer).is_err());
        Ok(())
    }

    #[test]
    fn mixture() -> Result<()> {
        let v = Versions::load(config::root())?;
        let slot = |k: &str, n: u64| json!({"item":k,"prep":"p","unit":"两","amount":n});
        let mut q = json!({"left":{"parts":[{"id":"a","slots":[slot("x",3),slot("y",2)]},
                            {"id":"b","slots":[slot("y",4),slot("z",2)]}]},
                         "right":{"slots":[slot("z",2),slot("x",6),slot("y",4)]}});
        let a = query(&v, &q)?;
        verify(&v, &q, &a)?;
        assert_eq!(a["status"], "full");
        assert_eq!(a["blocks"][0]["determinant"], "0");
        q["left"]["parts"][1]["slots"][0]["item"] = json!("other");
        assert!(query(&v, &q).is_err());
        Ok(())
    }
    #[test]
    fn partial_and_incompatible_units() -> Result<()> {
        let v = Versions::load(config::root())?;
        let mut q = json!({"left":{"case":"D14"},"right":2,"alignment":"wide","units":"h2","items":["桂枝","芍药","甘草"]});
        assert_eq!(query(&v, &q)?["selection"]["degrees"], 0.0);
        q["items"] = json!(["桂枝", "芍药", "甘草", "生姜"]);
        let h = query(&v, &q)?;
        verify(&v, &q, &h)?;
        assert_eq!(h["selection"]["degrees"], 14.868736628);
        q["units"] = json!("original");
        assert!(query(&v, &q)?["selection"]["degrees"].is_null());
        q["left"] = json!({"slots":[{"item":"桂枝","unit":"两","dimension":"count","amount":3}]});
        assert!(query(&v, &q).is_err());
        Ok(())
    }

    #[test]
    fn coverage() -> Result<()> {
        let v = Versions::load(config::root())?;
        let q = json!({"audit":true,"alignment":"wide","units":"h2"});
        let a = query(&v, &q)?;
        verify(&v, &q, &a)?;
        assert_eq!(a["cases"], 15);
        assert_eq!(a["pairs"], 35);
        assert_eq!(a["usable"], 28);
        Ok(())
    }
}
