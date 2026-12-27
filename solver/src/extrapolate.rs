//! 让同一病例在一批有据的先例中取得药名方向。外推的方可不曾在先例中出现。
//! 先构造本诊解释与整方约束，任何角度都不能使被排除的组重新入选。
use crate::{
    Solver, config,
    diagram::{
        cover::{self, Problem, World},
        optimum,
    },
    materia::{self, synthesis},
    value::*,
};
use anyhow::{Context, Result, ensure};
use serde::Deserialize;
use serde_json::{Value, json};
use std::collections::BTreeMap;

struct Record {
    id: String,
    source: String,
    group: String,
    book: Option<String>,
    signs: Set,
    members: Vec<String>,
    alternate: Option<Vec<String>>,
}

pub struct Atlas {
    rows: Vec<Record>,
}
fn id(v: &Value) -> Result<String> {
    if let Some(n) = v.as_u64() {
        Ok(n.to_string())
    } else {
        Ok(string(v)?.to_owned())
    }
}
impl Atlas {
    pub fn load() -> Result<Self> {
        let cfg = config::json("extrapolation.json")?;
        let mut rows = vec![];
        let mut keys = std::collections::BTreeSet::new();
        for (source, t) in obj(&cfg["sources"])? {
            let text = |field: &str| -> Result<Value> {
                let path = string(&cfg["sources"][source][field])?;
                Ok(serde_json::from_str(config::text(path)?)?)
            };
            let exposed = text("from")?;
            let answers = if t.get("answers").is_some() {
                Some(text("answers")?)
            } else {
                None
            };
            let refs: BTreeMap<_, _> = answers
                .as_ref()
                .map(array)
                .transpose()?
                .into_iter()
                .flatten()
                .map(|r| Ok((id(&r["id"])?, r)))
                .collect::<Result<_>>()?;
            let data = if let Some(path) = t.get("rows") {
                array(&exposed[string(path)?])?
            } else {
                array(&exposed)?
            };
            for present in data {
                let key = id(&present["id"])?;
                ensure!(keys.insert((source, key.clone())), "先例号重复");
                let profile = if answers.is_some() {
                    *refs.get(&key).context("缺少同号参照")?
                } else {
                    present
                };
                let words = |field: &str| -> Result<Vec<String>> {
                    let names = Vec::<String>::deserialize(&profile[string(&t[field])?])?;
                    Ok(names.into_iter().filter(|t| !t.trim().is_empty()).collect())
                };
                rows.push(Record {
                    source: source.clone(),
                    id: key.clone(),
                    group: present.get("group").map(id).transpose()?.unwrap_or(key),
                    book: present.get("book").map(id).transpose()?,
                    signs: strings(&present[string(&t["terms"])?])?,
                    members: words("members")?,
                    alternate: if t.get("alternate").is_some() {
                        Some(words("alternate")?)
                    } else {
                        None
                    },
                });
            }
        }
        Ok(Self { rows })
    }
}

#[derive(Deserialize, Default)]
#[serde(default, deny_unknown_fields)]
struct Options {
    sources: Option<Set>,
    omit: Vec<Value>,
    books: Set,
    alternate: bool,
    prior: bool,
    inspect: Option<Value>,
}
type Weights = BTreeMap<String, u64>;
fn close<'a>(rows: &[(&'a Record, &'a [String])], weights: &Weights) -> Result<Vec<String>> {
    let mut best: (u128, u128) = (0, 1);
    let mut out = vec![];
    for (r, items) in rows {
        let mut amounts: BTreeMap<&String, u128> = BTreeMap::new();
        for name in *items {
            *amounts.entry(name).or_default() += 1;
        }
        let dot: u128 = amounts
            .iter()
            .map(|(k, v)| u128::from(weights.get(*k).copied().unwrap_or(0)) * v)
            .sum();
        let n: u128 = amounts.values().map(|x| x * x).sum();
        let sq = dot.checked_mul(dot).context("投影内积超出范围")?;
        let a = sq.checked_mul(best.1).context("投影乘积越界")?;
        let b = best.0.checked_mul(n).context("比较乘积越界")?;
        if a > b {
            out.clear();
            best = (sq, n);
        }
        if a >= b {
            out.push(format!("{}/{}", r.source, r.id));
        }
    }
    Ok(out)
}

impl Atlas {
    fn direction(&self, facts: &Set, options: &Options) -> Result<(Weights, Value)> {
        let cfg = config::json("extrapolation.json")?;
        let sources = match &options.sources {
            Some(s) => s.clone(),
            None => strings(&cfg["default"])?,
        };
        ensure!(
            !sources.is_empty() && sources.iter().all(|k| cfg["sources"].get(k).is_some()),
            "来源表错误"
        );
        let scale = u64::deserialize(&cfg["precision"])?;
        let power = u32::deserialize(&cfg["power"])?;
        ensure!(scale != 0 && power > 0, "精度和指数须为正数");
        let skip = options.omit.iter().map(id).collect::<Result<Set>>()?;
        let mut veto = Set::new();
        for r in &self.rows {
            if sources.contains(&r.source)
                && (skip.contains(&r.id)
                    || skip.contains(&r.group)
                    || r.signs == *facts
                    || r.book.as_ref().is_some_and(|b| options.books.contains(b)))
            {
                veto.insert(format!("{}/{}", r.source, r.group));
            }
        }
        let mut weights = Weights::new();
        let mut terms = vec![];
        let mut actual = vec![];
        let mut opposed = vec![];
        for r in &self.rows {
            if !sources.contains(&r.source) || veto.contains(&format!("{}/{}", r.source, r.group)) {
                continue;
            }
            let names = if options.alternate {
                r.alternate.as_ref().unwrap_or(&r.members)
            } else {
                &r.members
            };
            if names.is_empty() {
                continue;
            }
            let n = facts.intersection(&r.signs).count();
            let d = facts.len() + r.signs.len() - n;
            let weight = if options.prior {
                scale / (names.len() as u64)
            } else {
                if n == 0 {
                    continue;
                }
                let clash: Set = r
                    .signs
                    .iter()
                    .filter(|t| facts.contains(&opposite(t)))
                    .cloned()
                    .collect();
                if !clash.is_empty() {
                    opposed.push(json!({"id":r.id,"source":r.source,"terms":clash}));
                    continue;
                }
                let a = (n as u128)
                    .checked_pow(power)
                    .and_then(|x| x.checked_mul(scale.into()))
                    .context("相似度分子超出范围")?;
                let b = (d as u128)
                    .checked_pow(power)
                    .and_then(|x| x.checked_mul(names.len() as u128))
                    .context("相似度分母超出范围")?;
                u64::try_from(a / b)?
            };
            if weight == 0 {
                continue;
            }
            actual.push((r, names.as_slice()));
            for name in names {
                let score = weights.entry(name.clone()).or_default();
                *score = score.checked_add(weight).context("方向权重越界")?;
            }
            terms.push(json!({"id":r.id,"source":r.source,"overlap":[n,d],"matched":facts.intersection(&r.signs).collect::<Vec<_>>(),
                "weight":weight,"members":names}));
        }
        let nearest = close(&actual, &weights)?;
        Ok((
            weights,
            json!({"terms":terms,"nearest":nearest,"sources":sources,"opposed":opposed,"omitted":veto,"power":power,"scale":scale,
          "prior":options.prior,"alternate":options.alternate,"assumption":cfg["hypothesis"],"basis":cfg["detail"]}),
        ))
    }
}

fn solve(s: &Solver, q: &Value, existing: Option<&Value>, old: Option<&Value>) -> Result<Value> {
    let facts = strings(&q["facts"])?;
    ensure!(
        facts.iter().all(|t| !facts.contains(&opposite(t))
            && !atom(t).is_empty()
            && !atom(t).starts_with(['!', '@'])),
        "给证相抵或越界"
    );
    let opts = q
        .get("options")
        .map(Options::deserialize)
        .transpose()?
        .unwrap_or_default();
    let (weights, direction) = s.atlas()?.direction(&facts, &opts)?;
    let mut request = obj(q)?.clone();
    request.shift_remove("options");
    let generated;
    let inv = if let Some(k) = existing {
        k
    } else {
        generated = synthesis::query(s.materia()?, &request.into())?;
        &generated
    };
    let mut out = json!({"weights":weights,"direction":direction,"facts":facts,"requirements":inv["admissible"]});
    if weights.is_empty() || inv["status"] == "相抵" {
        out["status"] = if weights.is_empty() {
            "无可用方向"
        } else {
            "条件相抵"
        }
        .into();
        return Ok(out);
    }
    let cfg = config::json("extrapolation.json")?;
    let mut needs = BTreeMap::new();
    let mut items: Set = weights.keys().cloned().collect();
    for (g, support) in obj(&inv["admissible"])? {
        let members: Vec<_> = obj(support)?
            .keys()
            .map(|name| vec![name.clone()])
            .collect();
        items.extend(members.iter().flatten().cloned());
        needs.insert(g.clone(), members);
    }
    let anchor = string(&cfg["must_use"])?;
    ensure!(!needs.contains_key(anchor), "诊察要求与方向约束重名");
    needs.insert(
        anchor.into(),
        weights.keys().map(|t| vec![t.clone()]).collect(),
    );
    let audit = synthesis::restrictions(s.materia()?, q, &items)?;
    let names: Vec<_> = items.iter().cloned().collect();
    let pairs = materia::screening(&names)?;
    let mut blocks: Vec<_> = obj(&audit["excluded"])?
        .keys()
        .map(|k| vec![k.clone()])
        .collect();
    if config::json("synthesis.json")?["hold_screened_pairs"] == true {
        for r in array(&pairs)? {
            blocks.push(vec![
                string(&r["left"])?.into(),
                string(&r["right"])?.into(),
            ]);
        }
    }
    if let Some(extra) = q.get("blocks") {
        for b in array(extra)? {
            let forbidden = strings(b)?;
            ensure!(!forbidden.is_empty(), "排除组为空");
            if forbidden.is_subset(&items) {
                blocks.push(forbidden.into_iter().collect());
            }
        }
    }
    let p = Problem {
        items: vec![],
        blocks,
        worlds: vec![World {
            id: "本诊".into(),
            needs,
            blocks: vec![],
        }],
        limit: Some(0),
        nth: None,
    };
    let legal = cover::solve(&p, old.map(|r| &r["legal"]))?;
    if let Some(probe) = opts.inspect {
        out["inspection"] = cover::selection(&p, &legal, &probe)?;
    }
    out["review"] = json!({"positions":audit,"pairs":pairs});
    out["constraints"] = json!(p);
    if legal["common"]["root"] != 0 {
        let search = json!({"weights":weights,"family":{"order":legal["order"],"nodes":legal["certificate"]["nodes"],"root":legal["common"]["root"]}});
        let best = optimum::query(&search)?;
        if let Some(expected) = old {
            optimum::verify(&search, &expected["optimum"])?;
        }
        let selected = strings(&best["best"]["witness"])?;
        out["roles"] = p.explain(&selected);
        out["status"] = "有方向相容解".into();
        out["optimum"] = best;
    } else {
        out["status"] = "本诊约束无共同解".into();
    }
    out["legal"] = legal;
    Ok(out)
}
pub fn query(s: &Solver, q: &Value) -> Result<Value> {
    solve(s, q, None, None)
}
pub(crate) fn patient(s: &Solver, q: &Value, requirements: &Value) -> Result<Value> {
    solve(s, q, Some(requirements), None)
}
pub fn verify(s: &Solver, q: &Value, out: &Value) -> Result<()> {
    ensure!(solve(s, q, None, Some(out))? == *out, "方向证书不符");
    Ok(())
}
