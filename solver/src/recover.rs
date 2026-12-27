//! 同诊表上的局部映射。先按实见重合取包含极大组，再对每一列分别检查
//! 整组答案能否读回。只由明见项给出的支持要经遮挡后全表的反例检验。

use crate::config;
use anyhow::{Context, Result, ensure};
use serde::Deserialize;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

type Terms = BTreeSet<String>;
type Answers = BTreeMap<String, Terms>;
type Choice = BTreeSet<usize>;

#[derive(Deserialize, PartialEq, Eq, PartialOrd, Ord, Clone, serde::Serialize)]
#[serde(untagged)]
enum Id {
    Number(u64),
    Text(String),
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    facts: Vec<String>,
    #[serde(default)]
    omit: Vec<Id>,
    table: Option<Vec<Row>>,
}

#[derive(Deserialize, serde::Serialize)]
#[serde(deny_unknown_fields)]
struct Row {
    id: Id,
    signs: Terms,
    answers: Answers,
}

fn textbook() -> Result<(Vec<Row>, Value, Value)> {
    let cfg = config::json("recover.json")?;
    let source = config::text(cfg["path"].as_str().context("同诊表路径缺失")?)?;
    let book: Value = serde_json::from_str(source)?;
    let columns = cfg["columns"].as_object().context("缺少后件配置")?;
    let mut rows = Vec::new();
    for r in book["rows"].as_array().context("缺少同诊记录")? {
        let mut answers = Answers::new();
        for (key, c) in columns {
            let field = c["field"].as_str().context("缺少列名")?;
            let mut values = Terms::new();
            if let Some(sep) = c.get("split") {
                let sep = sep.as_str().context("分隔符须为文字")?;
                let text = r[field].as_str().context("待拆列须为文字")?;
                values.extend(text.split(|ch: char| sep.contains(ch)).map(str::to_owned));
            } else if let Some(s) = r[field].as_str() {
                values.insert(s.into());
            } else {
                values = Terms::deserialize(&r[field])?;
            }
            values.retain(|s| !s.trim().is_empty());
            answers.insert(key.clone(), values);
        }
        rows.push(Row {
            id: Id::deserialize(&r["id"])?,
            signs: Terms::deserialize(&r["signs"])?,
            answers,
        });
    }
    Ok((rows, book["source"].clone(), book["license"].clone()))
}

fn valid_literal(s: &str) -> bool {
    let name = s.strip_prefix('!').unwrap_or(s);
    !name.trim().is_empty() && !name.starts_with('!')
}

fn opposition(signs: &Terms, positive: &Terms, negative: &Terms) -> bool {
    signs.iter().any(|s| match s.strip_prefix('!') {
        Some(t) => positive.contains(t),
        None => negative.contains(s),
    })
}

fn validate(rows: &[Row], omit: &[Id]) -> Result<()> {
    let mut ids = BTreeSet::new();
    for row in rows {
        ensure!(
            !matches!(&row.id,Id::Text(t) if t.trim().is_empty()) && ids.insert(&row.id),
            "题号空缺或重复"
        );
        ensure!(
            !row.answers.is_empty() && row.answers.keys().eq(rows[0].answers.keys()),
            "后件列不一致"
        );
        ensure!(
            row.answers
                .iter()
                .all(|(k, v)| !k.trim().is_empty() && v.iter().all(|s| !s.trim().is_empty())),
            "后件含空名"
        );
        ensure!(
            row.signs
                .iter()
                .all(|s| valid_literal(s) && !row.signs.contains(&format!("!{s}"))),
            "同诊表含无效或相反记录"
        );
    }
    ensure!(
        omit.iter().collect::<BTreeSet<_>>().len() == omit.len()
            && omit.iter().all(|x| ids.contains(x)),
        "遮挡题号重复或不存在"
    );
    Ok(())
}

/// 同一读数下仍须看整列的取值集合。首行与不同答的一行足以作反例。
fn summary(group: &[&Row]) -> Value {
    let mut out = json!({});
    let Some(first) = group.first() else {
        return out;
    };
    for (field, start) in &first.answers {
        let mut common = start.clone();
        let mut possible = start.clone();
        let mut pair = Value::Null;
        for r in &group[1..] {
            let values = &r.answers[field];
            common.retain(|v| values.contains(v));
            possible.extend(values.iter().cloned());
            if values != start && pair.is_null() {
                pair = json!([first.id, r.id]);
            }
        }
        let mut split = json!({});
        for v in possible.difference(&common) {
            let yes = group
                .iter()
                .find(|r| r.answers[field].contains(v))
                .map(|r| &r.id);
            let no = group
                .iter()
                .find(|r| !r.answers[field].contains(v))
                .map(|r| &r.id);
            split[v] = json!([yes, no]);
        }
        out[field] = json!({"common":common,"possible":possible,"fixed":pair.is_null(),"obstruction":pair,"split":split});
    }
    out
}

fn minima(mut sets: Vec<Choice>) -> Vec<Choice> {
    sets.sort_unstable_by(|a, b| a.len().cmp(&b.len()).then_with(|| a.cmp(b)));
    let mut out: Vec<Choice> = vec![];
    for s in sets {
        if !out.iter().any(|old| old.is_subset(&s)) {
            out.push(s)
        }
    }
    out
}

/// 每一反例须至少被一项实见排除。逐加反例，真超集随时消去。
fn transverse(edges: &[Choice]) -> Vec<Choice> {
    let mut current = vec![Choice::new()];
    for edge in edges {
        let mut next = vec![];
        for s in current {
            if s.is_disjoint(edge) {
                for &i in edge {
                    let mut candidate = s.clone();
                    candidate.insert(i);
                    next.push(candidate);
                }
            } else {
                next.push(s);
            }
        }
        current = minima(next);
    }
    current
}

/// 独立回读时，从尚未击中的一个反例分支。每个极小解都有一条只选其成员的路径。
fn search(edges: &[Choice]) -> Vec<Choice> {
    let mut done = BTreeSet::new();
    let mut todo = vec![Choice::new()];
    let mut hits: Vec<Choice> = vec![];
    while let Some(s) = todo.pop() {
        if hits.iter().any(|h| h.is_subset(&s)) {
            continue;
        }
        if let Some(edge) = edges.iter().find(|e| s.is_disjoint(e)) {
            for &i in edge {
                let mut next = s.clone();
                next.insert(i);
                if done.insert(next.clone()) {
                    todo.push(next)
                }
            }
        } else if s.iter().all(|i| {
            edges
                .iter()
                .any(|e| e.contains(i) && e.intersection(&s).count() == 1)
        }) {
            hits.push(s);
        }
    }
    hits.sort_unstable_by(|a, b| a.len().cmp(&b.len()).then_with(|| a.cmp(b)));
    hits
}

/// 固定一个非空分支，分支内各行都含全部候选前件。明反只用于选分支，
/// 不可隐作正向支持的附加条件，所以反例取自撤去指定题号后的整表。
fn supports(pool: &[Row], matched: &Terms, group: &[&Row], readback: bool) -> Result<Value> {
    let terms: Vec<_> = matched.iter().collect();
    let missing: Vec<Choice> = pool
        .iter()
        .map(|r| {
            terms
                .iter()
                .enumerate()
                .filter_map(|(i, t)| (!r.signs.contains(*t)).then_some(i))
                .collect()
        })
        .collect();
    let mut out = json!({});
    let first = group[0];
    for (field, values) in &first.answers {
        let mut col = json!({});
        for v in values {
            if !group.iter().all(|r| r.answers[field].contains(v)) {
                continue;
            }
            let contrary: Vec<_> = pool
                .iter()
                .enumerate()
                .filter_map(|(i, r)| (!r.answers[field].contains(v)).then_some(i))
                .collect();
            let blocked = contrary
                .iter()
                .find(|&&i| missing[i].is_empty())
                .map(|&i| &pool[i].id);
            let mut edges: Vec<_> = contrary.iter().map(|&i| missing[i].clone()).collect();
            let basis = if readback {
                edges.sort_by_key(Choice::len);
                search(&edges)
            } else {
                transverse(&minima(edges))
            };
            let mut certs = vec![];
            for s in basis {
                let needs: Vec<_> = s.iter().map(|&i| terms[i]).collect();
                let mut drops = json!({});
                for &i in &s {
                    let j = *contrary
                        .iter()
                        .find(|&&j| {
                            missing[j].contains(&i) && s.intersection(&missing[j]).count() == 1
                        })
                        .context("撤项缺反例")?;
                    drops[terms[i]] = json!(pool[j].id);
                }
                certs.push(json!({"needs":needs, "withdraw":drops}));
            }
            col[v] = json!({"positive":first.id,"blocked":blocked,"minimal":certs});
        }
        out[field] = col;
    }
    Ok(out)
}

fn solve(req: &Value, readback: bool) -> Result<Value> {
    ensure!(
        req.get("table").is_none_or(Value::is_array),
        "自带表须为行数组"
    );
    let Request { facts, omit, table } = Request::deserialize(req)?;
    ensure!(
        facts.iter().all(|s| valid_literal(s))
            && facts.iter().collect::<BTreeSet<_>>().len() == facts.len(),
        "给证有空名、重复或多重否定"
    );
    let mut positive = Terms::new();
    let mut negative = Terms::new();
    for t in facts {
        if let Some(x) = t.strip_prefix('!') {
            negative.insert(x.into());
        } else {
            positive.insert(t);
        }
    }
    let (mut pool, source, license) = match table {
        Some(rows) => (rows, Value::Null, Value::Null),
        None => textbook()?,
    };
    validate(&pool, &omit)?;
    pool.retain(|row| !omit.contains(&row.id));
    let contradictions: Vec<_> = positive.intersection(&negative).collect();
    let mut opposed = vec![];
    let mut by_match: BTreeMap<Terms, Vec<&Row>> = BTreeMap::new();
    if contradictions.is_empty() {
        for row in &pool {
            if opposition(&row.signs, &positive, &negative) {
                opposed.push(&row.id);
                continue;
            }
            let shared: Terms = positive.intersection(&row.signs).cloned().collect();
            if !shared.is_empty() {
                by_match.entry(shared).or_default().push(row)
            }
        }
    }
    let mut branches = vec![];
    let mut visible = vec![];
    let mut recovery = json!({});
    for (m, group) in &by_match {
        if by_match.keys().any(|s| s.len() > m.len() && m.is_subset(s)) {
            continue;
        }
        let answers = summary(group);
        for field in group[0].answers.keys() {
            if recovery[field].is_null() {
                recovery[field] = json!({"determined":true,"obstruction":null});
            }
            if recovery[field]["obstruction"].is_null() && !answers[field]["obstruction"].is_null()
            {
                recovery[field] =
                    json!({"determined":false,"obstruction":answers[field]["obstruction"]});
            }
        }
        let proof = supports(&pool, m, group, readback)?;
        let unmatched: Vec<_> = positive.difference(m).collect();
        branches.push(json!({"matched":m,"unmatched":unmatched,
            "ids":group.iter().map(|r|&r.id).collect::<Vec<_>>(),
            "rows":group,"answers":answers,"supports":proof}));
        visible.extend_from_slice(group);
    }
    let status = if !contradictions.is_empty() {
        "相抵"
    } else if visible.is_empty() {
        "无同证"
    } else {
        "有同证"
    };
    Ok(json!({"status":status,"source":source,"license":license,
        "positive":positive,"negative":negative,"contradictions":contradictions,
        "omit":omit,"pool":pool.len(),"opposed":opposed,
        "branches":branches,"answers":summary(&visible),"recovery":recovery}))
}

pub fn query(req: &Value) -> Result<Value> {
    solve(req, false)
}

pub fn verify(req: &Value, out: &Value) -> Result<()> {
    ensure!(
        solve(req, true)? == *out,
        "实表分支、恢复判断或极小支持证书不符"
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn case() -> Value {
        json!({"facts":["a","b","c"],"table":[
            {"id":0,"signs":["a","b"],"answers":{"p":["X"],"q":["1","2"]}},
            {"id":1,"signs":["a","b"],"answers":{"p":["Y"],"q":["1"]}},
            {"id":2,"signs":["c"],"answers":{"p":["Z"],"q":["1"]}},
            {"id":3,"signs":["a"],"answers":{"p":["X"],"q":[]}},
            {"id":4,"signs":["b"],"answers":{"p":["Y"],"q":[]}}
        ]})
    }

    #[test]
    fn preserve_incomparable_and_tied_rows() -> Result<()> {
        let req = case();
        let mut out = query(&req)?;
        let b = &out["branches"];
        assert_eq!(b[0]["ids"], json!([0, 1]));
        assert_eq!(b[1]["ids"], json!([2]));
        assert_eq!(out["answers"]["q"]["common"], json!(["1"]));
        assert_eq!(out["recovery"]["p"]["obstruction"], json!([0, 1]));
        assert_eq!(
            b[0]["supports"]["q"]["1"]["minimal"],
            json!([{"needs":["a","b"],"withdraw":{"a":4,"b":3}}])
        );
        verify(&req, &out)?;
        out["branches"][0]["supports"]["q"]["1"]["minimal"] = json!([]);
        assert!(verify(&req, &out).is_err());
        Ok(())
    }

    #[test]
    fn omit_one_or_its_entire_group() -> Result<()> {
        let mut req = case();
        req["omit"] = json!([0]);
        let out = query(&req)?;
        assert_eq!(out["recovery"]["p"]["determined"], true);
        assert_eq!(out["answers"]["p"]["fixed"], false);
        req["omit"] = json!([0, 1]);
        let out = query(&req)?;
        assert_eq!(out["branches"].as_array().unwrap().len(), 3);
        assert_eq!(out["answers"]["q"]["common"], json!([]));
        Ok(())
    }

    #[test]
    fn negative_filter_is_not_positive_support() -> Result<()> {
        let mut req = json!({"facts":["a","!b"],"table":[
            {"id":"u","signs":["a"],"answers":{"p":["x"]}},
            {"id":"v","signs":["a","b"],"answers":{"p":[]}}
        ]});
        let out = query(&req)?;
        assert_eq!(out["branches"][0]["supports"]["p"]["x"]["blocked"], "v");
        assert_eq!(
            out["branches"][0]["supports"]["p"]["x"]["minimal"],
            json!([])
        );
        req["omit"] = json!(["v"]);
        assert_eq!(
            query(&req)?["branches"][0]["supports"]["p"]["x"]["minimal"][0]["needs"],
            json!([])
        );
        req["facts"] = json!(["a", "!a"]);
        assert_eq!(query(&req)?["status"], "相抵");
        req["facts"] = json!(["z"]);
        assert_eq!(query(&req)?["answers"], json!({}));
        Ok(())
    }
}
