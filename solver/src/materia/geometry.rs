//! 文献药位和已核分项的稀疏向量。只在给定坐标系内取角，方内依赖可另投到作用表。
use super::Materia;
use crate::{config, diagram::cover::Problem, value::*, versions::Versions};
use anyhow::{Context, Result, ensure};
use serde::Deserialize;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

type Vector = BTreeMap<String, u64>;
#[derive(Default)]
struct Axis {
    values: Vector,
    missing: Vector,
    observed: usize,
}

fn dot(x: &Vector, y: &Vector) -> u128 {
    x.iter()
        .map(|(k, &a)| u128::from(a) * u128::from(*y.get(k).unwrap_or(&0)))
        .sum()
}

#[derive(Clone, Copy)]
struct Gram {
    aa: u128,
    bb: u128,
    ab: u128,
}
impl Gram {
    fn measure(x: &Vector, y: &Vector) -> Self {
        Self {
            aa: dot(x, x),
            bb: dot(y, y),
            ab: dot(x, y),
        }
    }
    fn extend(mut self, x: &Vector, y: &Vector) -> Self {
        self.aa += dot(x, x);
        self.bb += dot(y, y);
        self.ab += dot(x, y);
        self
    }
    fn cosine(&self) -> Option<f64> {
        if self.aa == 0 || self.bb == 0 {
            return None;
        }
        let denom = (self.aa as f64 * self.bb as f64).sqrt();
        Some((self.ab as f64 / denom).clamp(0., 1.))
    }
    fn info(&self) -> Result<Value> {
        let (u, v) = (
            self.ab.checked_mul(self.ab).context("内积平方溢出")?,
            self.aa.checked_mul(self.bb).context("两方范数积溢出")?,
        );
        ensure!(u <= v, "坐标不一致");
        let g = gcd(u, v);
        let value = self.cosine();
        let degrees = if v == 0 {
            None
        } else {
            Some(((v - u) as f64).sqrt().atan2(self.ab as f64).to_degrees())
        };
        Ok(
            json!({"left_norm2":self.aa.to_string(),"right_norm2":self.bb.to_string(),
            "dot":self.ab.to_string(),"gap":(v-u).to_string(),
            "cos2":(v>0).then(||[ (u/g).to_string(), (v/g).to_string() ]),
            "cosine":value,"degrees":degrees}),
        )
    }
}
fn gcd(mut n: u128, mut d: u128) -> u128 {
    while d != 0 {
        (n, d) = (d, n % d);
    }
    n.max(1)
}

struct Shape {
    label: String,
    weight: f64,
    raw: bool,
    coordinates: BTreeMap<String, Vec<String>>,
}
struct Prescription {
    members: Vec<String>,
    axes: Vec<Axis>,
    links: Value,
}
pub struct Geometry {
    columns: Vec<Shape>,
    links: &'static Value,
    alignment: &'static str,
    missing: &'static Value,
    role: &'static str,
}

fn coords(
    data: &BTreeMap<String, Value>,
    refs: &[String],
    cfg: &Value,
    mode: &Value,
) -> Result<Vec<String>> {
    let mut entries = BTreeSet::new();
    let mut by_field = BTreeMap::<&str, BTreeSet<&str>>::new();
    for k in refs {
        let item = &data[k];
        if !array(&item["conditions"])?.is_empty()
            || !array(&item["unless"])?.is_empty()
            || item["time"] != ""
            || item["mode"] != *mode
        {
            continue;
        }
        let f = &item["formal"];
        let p = string(&f["predicate"])?;
        if cfg["kind"] == "term" && cfg["predicate"] == p {
            let mut parts: Vec<_> = list(&cfg["details"])?
                .iter()
                .map(|&key| &f["args"][key])
                .collect();
            parts.push(&f["object"][1]);
            entries.insert(serde_json::to_string(&parts)?);
        }
        if cfg["kind"] == "product" && list(&cfg["fields"])?.contains(&p) {
            by_field
                .entry(p)
                .or_default()
                .insert(string(&f["object"][1])?);
        }
    }
    if cfg["kind"] == "product" {
        let mut terms = vec![vec![]];
        let fields = list(&cfg["fields"])?;
        ensure!(!fields.is_empty(), "空的性质组");
        for f in fields {
            let Some(values) = by_field.get(f) else {
                return Ok(vec![]);
            };
            let mut next = vec![];
            for row in &terms {
                for &x in values {
                    let mut r = row.clone();
                    r.push(x);
                    next.push(r);
                }
            }
            terms = next;
        }
        for row in terms {
            entries.insert(serde_json::to_string(&row)?);
        }
    }
    Ok(entries.into_iter().collect())
}

impl Geometry {
    pub fn load(m: &Materia) -> Result<Self> {
        let cfg = config::json("geometry.json")?;
        let links = &config::json("vector_terms.json")?["links"];
        for (label, v) in obj(links)? {
            let key = super::Subject::deserialize(&v["key"])?;
            ensure!(
                m.same(&key.2).iter().any(|x| x.key == key) && m.same(label).is_empty(),
                "对应所指错误或覆盖同名 {label}"
            );
        }
        let mut columns = vec![];
        for (label, shape) in obj(&cfg["columns"])? {
            let weight = cfg["weight"][label].as_f64().context("坐标权重未给")?;
            ensure!(weight.is_finite() && weight >= 0., "权重须非负");
            ensure!(
                matches!(string(&shape["kind"])?, "identity" | "product" | "term"),
                "未知投影"
            );
            let raw = shape["kind"] == "identity";
            let mut coordinates = BTreeMap::new();
            if !raw {
                for s in &m.data.subjects {
                    let row = coords(&m.facts, &s.refs, shape, &cfg["mode"])?;
                    ensure!(
                        coordinates.insert(s.key.2.clone(), row).is_none(),
                        "主体号冲突"
                    );
                }
            }
            columns.push(Shape {
                label: label.clone(),
                weight,
                raw,
                coordinates,
            });
        }
        ensure!(
            columns.iter().any(|c| c.weight > 0.)
                && columns.iter().map(|c| c.weight).sum::<f64>().is_finite(),
            "坐标总权错误"
        );
        Ok(Self {
            columns,
            links,
            alignment: string(&cfg["alignment"])?,
            missing: &cfg["missing"],
            role: string(&cfg["role"])?,
        })
    }
    fn descriptors(&self) -> Value {
        let mut out = json!({});
        for axis in &self.columns {
            let seen = axis.coordinates.values().flatten().collect::<BTreeSet<_>>();
            out[&axis.label] =
                json!({"weight":axis.weight,"fixed_dimensions":(!axis.raw).then_some(seen.len())});
        }
        out
    }
    fn row(&self, table: &Versions, q: &Value, linked: bool) -> Result<Prescription> {
        let mut members = vec![];
        if q.is_array() {
            members = Vec::<String>::deserialize(q)?;
        } else {
            let mut req = q.clone();
            if q.is_u64() {
                req = json!({"id":q});
            }
            ensure!(
                obj(&req)?
                    .keys()
                    .all(|k| matches!(k.as_str(), "book" | "line" | "id")),
                "须给药列、制本编号或位置"
            );
            ensure!(
                req.get("id").is_some() || req.get("line").is_some(),
                "未给制本位置"
            );
            req["op"] = "get".into();
            let v = table.query(&req)?;
            for s in array(&v["slots"])? {
                if s["role"] == self.role {
                    members.push(string(&s["material"])?.to_owned());
                }
            }
        }
        ensure!(
            members.iter().all(|k| !k.trim().is_empty()),
            "空药位须另行标记"
        );
        let mut links = json!({});
        let mut axes = vec![];
        for axis in &self.columns {
            let mut part = Axis::default();
            for name in &members {
                let key = if linked && let Some(row) = self.links.get(name) {
                    links[name] = row.clone();
                    string(&row["key"][2])?
                } else {
                    name.as_str()
                };
                if axis.raw {
                    *part.values.entry(name.clone()).or_default() += 1;
                } else if let Some(attrs) = axis.coordinates.get(key).filter(|v| !v.is_empty()) {
                    for a in attrs {
                        *part.values.entry(a.clone()).or_default() += 1;
                    }
                } else {
                    *part.missing.entry(name.clone()).or_default() += 1;
                    continue;
                }
                part.observed += 1;
            }
            axes.push(part);
        }
        Ok(Prescription {
            members,
            axes,
            links,
        })
    }

    fn compare(
        &self,
        l: &Prescription,
        r: &Prescription,
        detail: bool,
        short: bool,
    ) -> Result<Value> {
        let mut fields = Object::new();
        let (mut avg, mut weight) = (0., 0.);
        for ((a, b), s) in l.axes.iter().zip(&r.axes).zip(&self.columns) {
            let data = Gram::measure(&a.values, &b.values);
            let augmented = data.extend(&a.missing, &b.missing);
            if let Some(c) = augmented.cosine() {
                avg += c * s.weight;
                weight += s.weight;
            }
            if short {
                fields.insert(s.label.clone(), json!(data.cosine()));
                continue;
            }
            let mut report = json!({"mapped":data.info()?,"with_names":augmented.info()?,
                "positions":[a.observed,b.observed],"unmapped":[a.missing,b.missing]});
            if detail {
                report["coordinates"] = json!([a.values, b.values]);
            }
            fields.insert(s.label.clone(), report);
        }
        let cosine = (weight > 0.).then(|| (avg / weight).clamp(0., 1.));
        if short {
            fields.insert("joint".into(), json!(cosine));
            return Ok(fields.into());
        }
        Ok(
            json!({"left":l.members,"right":r.members,"links":[l.links,r.links],"axes":fields,
            "joint":{"cosine":cosine,"degrees":cosine.map(|c|c.acos().to_degrees())}}),
        )
    }

    pub fn query(&self, versions: &Versions, q: &Value) -> Result<Value> {
        ensure!(
            obj(q)?.keys().all(|k| matches!(
                k.as_str(),
                "left" | "right" | "alignment" | "detail" | "activity" | "matrix" | "catalog"
            )),
            "夹角查询字段越界"
        );
        let align = q
            .get("alignment")
            .map(string)
            .transpose()?
            .unwrap_or(self.alignment);
        ensure!(matches!(align, "exact" | "linked"), "请选择同名或有据对应");
        let row = |r: &Value| self.row(versions, r, align == "linked");
        if flag(q, "matrix")? {
            let left = array(&q["left"])?
                .iter()
                .map(row)
                .collect::<Result<Vec<_>>>()?;
            let right = array(&q["right"])?
                .iter()
                .map(row)
                .collect::<Result<Vec<_>>>()?;
            let mut answers = vec![];
            for x in &left {
                answers.push(
                    right
                        .iter()
                        .map(|r| self.compare(x, r, false, true))
                        .collect::<Result<Vec<_>>>()?,
                );
            }
            return Ok(json!(answers));
        }
        let left = row(&q["left"])?;
        if flag(q, "catalog")? {
            ensure!(
                q.get("right").is_none() && q.get("activity").is_none(),
                "全库反查只给左列"
            );
            let mut result = vec![];
            for v in versions.iter() {
                let r = row(&v["id"])?;
                result.push(
                    json!({"book":v["book"],"line":v["line"],"id":v["id"],"name":v["name"],
                    "cosines":self.compare(&left,&r,false,true)?}),
                );
            }
            return Ok(json!(result));
        }
        let right = row(&q["right"])?;
        let mut answer = self.compare(&left, &right, flag(q, "detail")?, false)?;
        answer["dimensions"] = self.descriptors();
        answer["alignment"] = align.into();
        answer["unmapped_rule"] = self.missing.clone();
        if let Some(w) = q.get("activity") {
            answer["activity"] = activities(w, &left.members, &right.members)?;
        }
        Ok(answer)
    }
}

fn activities(q: &Value, left: &[String], right: &[String]) -> Result<Value> {
    let p = Problem::deserialize(q)?;
    ensure!(!p.worlds.is_empty(), "作用比较须有解释");
    let trace = |names: &[String]| -> Result<(Vector, Value)> {
        let x = p.explain(&names.iter().cloned().collect());
        let mut labels = Vector::new();
        for (id, r) in obj(&x)? {
            for (k, terms) in obj(&r["uses"])? {
                if !array(terms)?.is_empty() {
                    labels.insert(serde_json::to_string(&(id, k))?, 1);
                }
            }
        }
        Ok((labels, x))
    };
    let (a, t) = trace(left)?;
    let (b, u) = trace(right)?;
    let equal = a == b;
    Ok(json!({"left":t,"right":u,"same_goals":equal,"angle":Gram::measure(&a,&b).info()?}))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn angle_and_action_are_independent() -> Result<()> {
        let r = json!({"worlds":[{"id":"a","needs":{"one":[["x","y"],["z"]]}}]});
        let v = activities(&r, &["x".into(), "y".into()], &["z".into()])?;
        assert_eq!(v["angle"]["degrees"], 0.0);
        assert_eq!(v["same_goals"], true);
        assert_eq!(
            activities(&r, &["x".into()], &[])?["angle"]["degrees"],
            Value::Null
        );
        Ok(())
    }
}
