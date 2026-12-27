//! 按教材题面的表现集合取整案和并列近案。按整组表现留一时，方名比对也使用同一剩余题库。
use crate::config;
use anyhow::{Context, Result, ensure};
use serde::Deserialize;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

type Terms = BTreeSet<String>;

#[derive(Deserialize)]
struct Settings {
    minimum_shared: usize,
    alternative: String,
    combined: String,
    single_names: Terms,
}

#[derive(Deserialize)]
struct Row {
    id: usize,
    signs: Terms,
    method: String,
    formula: String,
    members: Vec<String>,
}

#[derive(Deserialize)]
struct Book {
    source: String,
    license: String,
    rows: Vec<Row>,
}

#[derive(Deserialize)]
#[serde(tag = "op", rename_all = "snake_case", deny_unknown_fields)]
enum Input {
    Query {
        facts: Terms,
        #[serde(default)]
        omit: BTreeSet<usize>,
    },
    Holdout {
        id: usize,
    },
    Evaluate,
}

type Counts<'a> = BTreeMap<&'a str, usize>;

fn counts(members: &[String]) -> Counts<'_> {
    let mut out = Counts::new();
    for x in members.iter().filter(|s| !s.trim().is_empty()) {
        *out.entry(x).or_default() += 1;
    }
    out
}

fn empty_positions(members: &[String]) -> Vec<usize> {
    members
        .iter()
        .enumerate()
        .filter(|(_, s)| s.trim().is_empty())
        .map(|(i, _)| i + 1)
        .collect()
}

fn delta<'a>(a: &Counts<'a>, b: &Counts) -> Counts<'a> {
    a.iter()
        .filter_map(|(&k, &n)| {
            let m = b.get(k).copied().unwrap_or(0);
            (n > m).then(|| (k, n - m))
        })
        .collect()
}

fn parse_name<'a>(name: &'a str, cfg: &Settings) -> Result<(&'static str, Vec<&'a str>)> {
    if !cfg.single_names.contains(name) {
        for (kind, word) in [
            ("alternative", &cfg.alternative),
            ("combined", &cfg.combined),
        ] {
            if name.contains(word) {
                let parts: Vec<_> = name.split(word).collect();
                ensure!(
                    parts.len() == 2 && parts.iter().all(|s| !s.is_empty()),
                    "复合方名须能按来源分清两项"
                );
                return Ok((kind, parts));
            }
        }
    }
    Ok(("single", vec![name]))
}

fn compare_parts(row: &Row, parts: &[&str], pool: &[&Row], out: &mut Value) {
    let find = |name: &str| {
        pool.iter()
            .copied()
            .filter(|r| r.formula == name)
            .collect::<Vec<_>>()
    };
    let left = find(parts[0]);
    let right = find(parts[1]);
    let actual = counts(&row.members);
    let mut comparisons = vec![];
    for a in &left {
        for b in &right {
            let joined = [a.members.as_slice(), b.members.as_slice()].concat();
            let listed = counts(&joined);
            comparisons.push(json!({"ids":[a.id,b.id],"extra":delta(&actual,&listed),
                "absent":delta(&listed,&actual),"ordered":row.members==joined,
                "joined_empty_positions":empty_positions(&joined)}));
        }
    }
    out["part_references"] = json!([ids(&left), ids(&right)]);
    out["comparisons"] = json!(comparisons);
}

fn candidate(row: &Row, pool: &[&Row], yes: &Terms, no: &Terms, cfg: &Settings) -> Result<Value> {
    let (kind, parts) = parse_name(&row.formula, cfg)?;
    let signs = &row.signs;
    let matched: Vec<_> = signs.intersection(yes).collect();
    let missing: Vec<_> = signs.difference(yes).filter(|s| !no.contains(*s)).collect();
    let mut out = json!({"id":row.id,"matched":matched,"missing":missing,
        "opposed":signs.intersection(no).collect::<Vec<_>>(),
        "extra":yes.difference(signs).collect::<Vec<_>>(),
        "score":[matched.len(),signs.union(yes).count()],"treatment":row.method,
        "formula":row.formula,"kind":kind,"parts":parts,"members":row.members,
        "counts":counts(&row.members),"empty_positions":empty_positions(&row.members)});
    if kind == "combined" {
        compare_parts(row, &parts, pool, &mut out);
    }
    Ok(out)
}

#[derive(Default)]
struct Ranked<'a> {
    full: Vec<&'a Row>,
    near: Vec<&'a Row>,
    opposed: Vec<&'a Row>,
    conflicts: BTreeMap<usize, Terms>,
}

// 分子、分母分别是交集和并集大小。交叉相乘，不因浮点取整拆开并列。
fn consider<'a>(
    group: &mut Vec<&'a Row>,
    best: &mut (usize, usize),
    row: &'a Row,
    n: usize,
    d: usize,
) {
    let x = n as u128 * best.1 as u128;
    let y = d as u128 * best.0 as u128;
    if x > y {
        group.clear();
        *best = (n, d);
    }
    if x >= y {
        group.push(row);
    }
}

fn rank<'a>(pool: &[&'a Row], yes: &Terms, no: &Terms, cfg: &Settings) -> Ranked<'a> {
    let mut found = Ranked::default();
    let (mut best, mut against) = ((0, 1), (0, 1));
    for &row in pool {
        let overlap = yes.intersection(&row.signs).count();
        let union = yes.len() + row.signs.len() - overlap;
        if !no.is_disjoint(&row.signs) {
            found
                .conflicts
                .insert(row.id, no.intersection(&row.signs).cloned().collect());
            consider(&mut found.opposed, &mut against, row, overlap, union);
        } else if overlap == row.signs.len() {
            found.full.push(row);
        } else if overlap >= cfg.minimum_shared {
            consider(&mut found.near, &mut best, row, overlap, union);
        }
    }
    found
}

fn ids(rows: &[&Row]) -> Vec<usize> {
    rows.iter().map(|r| r.id).collect()
}

fn retrieve(out: &mut Value, pool: &[&Row], yes: &Terms, no: &Terms, cfg: &Settings) -> Result<()> {
    if !yes.is_disjoint(no) {
        out["status"] = json!("相抵");
        out["contradictions"] = json!(yes.intersection(no).collect::<Vec<_>>());
        for k in ["full", "near", "opposed"] {
            out[k] = json!([]);
        }
        return Ok(());
    }
    let groups = rank(pool, yes, no, cfg);
    out["status"] = json!("已核");
    out["positive"] = json!(yes);
    out["negative"] = json!(no);
    out["conflicts"] = json!(groups.conflicts);
    for (name, group) in [
        ("full", groups.full),
        ("near", groups.near),
        ("opposed", groups.opposed),
    ] {
        let rows = group
            .into_iter()
            .map(|x| candidate(x, pool, yes, no, cfg))
            .collect::<Result<Vec<_>>>()?;
        out[name] = json!(rows);
    }
    Ok(())
}

const METRICS: [&str; 6] = [
    "treatment",
    "formula",
    "members",
    "multiset",
    "distinct",
    "joint",
];

fn agreement(x: &Row, y: &Row) -> [bool; 6] {
    let t = x.method == y.method;
    let f = x.formula == y.formula;
    let m = x.members == y.members;
    let a = counts(&x.members);
    let b = counts(&y.members);
    [t, f, m, a == b, a.keys().eq(b.keys()), t && f && m]
}

fn without<'a>(book: &'a Book, held: &Row) -> Vec<&'a Row> {
    book.rows.iter().filter(|r| r.signs != held.signs).collect()
}

fn evaluate(out: &mut Value, book: &Book, cfg: &Settings) {
    let mut folds = vec![];
    let mut totals = [[0usize; 2]; 6];
    let (mut answered, mut full, mut ties) = (0, 0, 0);
    for target in &book.rows {
        let pool = without(book, target);
        let g = rank(&pool, &target.signs, &Terms::new(), cfg);
        let chosen = if g.full.is_empty() {
            &g.near
        } else {
            full += 1;
            &g.full
        };
        let mut fold = json!({"id":target.id,"excluded":book.rows.len()-pool.len(),
            "full":ids(&g.full),"near":ids(&g.near),"any":[],"all":[]});
        if !chosen.is_empty() {
            answered += 1;
            if chosen.len() > 1 {
                ties += 1;
            }
            let checks: Vec<_> = chosen.iter().map(|r| agreement(target, r)).collect();
            for (j, label) in ["any", "all"].iter().enumerate() {
                let mut hits = vec![];
                for (k, name) in METRICS.iter().enumerate() {
                    let mut values = checks.iter().map(|c| c[k]);
                    let correct = if j == 0 {
                        values.any(|v| v)
                    } else {
                        values.all(|v| v)
                    };
                    if correct {
                        totals[k][j] += 1;
                        hits.push(*name);
                    }
                }
                fold[*label] = json!(hits);
            }
        }
        folds.push(fold);
    }
    for (name, [a, b]) in METRICS.iter().zip(totals) {
        out["metrics"][*name] = json!({"any":a,"all":b});
    }
    out["answered"] = json!(answered);
    out["full"] = json!(full);
    out["ties"] = json!(ties);
    out["total"] = json!(book.rows.len());
    out["folds"] = json!(folds);
}

pub fn query(req: &Value) -> Result<Value> {
    let mut input = req.clone();
    if input.get("op").is_none() {
        input
            .as_object_mut()
            .context("输入应为对象")?
            .insert("op".into(), json!("query"));
    }
    let op: Input = serde_json::from_value(input)?;
    let table = config::json("textbook.json")?;
    let settings: Settings = serde_json::from_value(table.clone())?;
    ensure!(
        settings.minimum_shared > 0
            && !settings.combined.is_empty()
            && !settings.alternative.is_empty()
            && settings.combined != settings.alternative,
        "须有共同表现和不同的方名连接词"
    );
    let book: Book =
        serde_json::from_str(config::text(table["path"].as_str().context("缺教材路径")?)?)?;
    let mut ids = BTreeSet::new();
    for x in &book.rows {
        ensure!(
            ids.insert(x.id)
                && !x.signs.is_empty()
                && x.signs
                    .iter()
                    .all(|s| !s.trim().is_empty() && !s.starts_with('!')),
            "教材题号重复或表现栏不合"
        );
    }
    let mut out = json!({"source":book.source,"license":book.license,"minimum_shared":settings.minimum_shared});
    match op {
        Input::Query { facts, omit } => {
            ensure!(omit.is_subset(&ids), "排除项不在教材表");
            if !omit.is_empty() {
                out["omit"] = json!(omit);
            }
            let mut yes = Terms::new();
            let mut no = Terms::new();
            for fact in facts {
                let k = fact.strip_prefix('!').unwrap_or(&fact);
                ensure!(
                    !k.trim().is_empty() && !k.starts_with('!'),
                    "给证应为整词或其明否"
                );
                if k == fact {
                    yes.insert(fact);
                } else {
                    no.insert(k.to_owned());
                }
            }
            retrieve(
                &mut out,
                &book
                    .rows
                    .iter()
                    .filter(|r| !omit.contains(&r.id))
                    .collect::<Vec<_>>(),
                &yes,
                &no,
                &settings,
            )?;
        }
        Input::Holdout { id } => {
            let held = book
                .rows
                .iter()
                .find(|x| x.id == id)
                .context("未找到题号")?;
            let pool = without(&book, held);
            out["held_out"] = json!(id);
            out["excluded"] = json!(book.rows.len() - pool.len());
            retrieve(&mut out, &pool, &held.signs, &Terms::new(), &settings)?;
        }
        Input::Evaluate => evaluate(&mut out, &book, &settings),
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn tied_opposed_and_hidden() -> Result<()> {
        let book: Book = serde_json::from_value(json!({"source":"","license":"","rows":[
            {"id":1,"signs":["甲","乙"],"method":"A","formula":"a","members":["一"]},
            {"id":2,"signs":["乙","甲"],"method":"B","formula":"b","members":["一","一"]},
            {"id":3,"signs":["甲","丙"],"method":"A","formula":"c","members":["三"]}
        ]}))?;
        let cfg: Settings = serde_json::from_value(config::json("textbook.json")?.clone())?;
        let pool = book.rows.iter().collect::<Vec<_>>();
        let yes = Terms::from(["甲".to_owned()]);
        assert_eq!(rank(&pool, &yes, &Terms::new(), &cfg).near.len(), 3);
        let r = rank(&pool, &yes, &Terms::from(["乙".to_owned()]), &cfg);
        assert_eq!(ids(&r.opposed), vec![1, 2]);
        assert_eq!(ids(&r.near), vec![3]);
        assert_eq!(ids(&without(&book, &book.rows[0])), vec![3]);
        assert_ne!(counts(&book.rows[0].members), counts(&book.rows[1].members));
        Ok(())
    }

    #[test]
    fn empty_member_and_duplicate_counts() {
        let m = ["甲", "甲", "乙", ""].map(String::from);
        assert_eq!(counts(&m), BTreeMap::from([("甲", 2), ("乙", 1)]));
        assert_eq!(empty_positions(&m), vec![4]);
    }

    #[test]
    fn three_kinds() -> Result<()> {
        let cfg: Settings = serde_json::from_value(config::json("textbook.json")?.clone())?;
        assert_eq!(parse_name("甲或乙", &cfg)?.0, "alternative");
        assert_eq!(parse_name("甲合乙", &cfg)?.0, "combined");
        assert_eq!(parse_name("马齿苋合剂", &cfg)?.0, "single");
        let x = query(&json!({"facts":["甲","!甲"]}))?;
        assert!(x["full"].as_array().unwrap().is_empty());
        assert_eq!(x["status"], "相抵");
        Ok(())
    }
}
