//! 在原列固定时，把每个位的选入变量换成该位与原列的差异。
//! 任意制约均在最终列判断，极小性只比较真正增删的位。
use crate::{
    diagram::cover::{self, Problem},
    value::*,
};
use anyhow::{Context, Result, ensure};
use serde::Deserialize;
use serde_json::{Value, json};

fn change(literal: &mut String, base: &Set) {
    if base.contains(atom(literal)) {
        *literal = opposite(literal);
    }
}

fn transform(mut input: Problem, base: &Set) -> Problem {
    let mut labels: Set = input.items.iter().cloned().collect();
    for k in base {
        if labels.insert(k.clone()) {
            input.items.push(k.clone());
        }
    }
    for w in &mut input.worlds {
        for t in w
            .needs
            .values_mut()
            .flatten()
            .flatten()
            .chain(w.blocks.iter_mut().flatten())
        {
            change(t, base);
        }
    }
    for t in input.blocks.iter_mut().flatten() {
        change(t, base);
    }
    input
}

fn details(original: &[String], base: &Set, problem: &Problem, step: &Value) -> Result<Value> {
    let changed = strings(step)?;
    let end: Set = base.symmetric_difference(&changed).cloned().collect();
    let extra = changed.difference(base).collect::<Vec<_>>();
    let omitted = base.intersection(&changed).collect::<Vec<_>>();
    let mut recipe = original
        .iter()
        .filter(|s| !changed.contains(*s))
        .collect::<Vec<_>>();
    recipe.extend(extra.iter().copied());
    let mut needed = json!({});
    for item in &changed {
        let mut undo = changed.clone();
        undo.remove(item);
        let alternative = base.symmetric_difference(&undo).cloned().collect();
        let lost = problem
            .worlds
            .iter()
            .filter(|w| !problem.accepts(w, &alternative))
            .map(|w| &w.id)
            .collect::<Vec<_>>();
        ensure!(!lost.is_empty(), "撤项后仍满足全部条件");
        needed[item] = json!(lost);
    }
    let reasons = problem.explain(&end);
    ensure!(
        obj(&reasons)?.values().all(|r| r["meets"] == true),
        "最终药列不合原题要求"
    );
    Ok(
        json!({"changed":step,"added":extra,"removed":omitted,"members":recipe,
        "coverage":reasons,"lost_on_undo":needed}),
    )
}

fn run(input: &Value, old: Option<&Value>) -> Result<Value> {
    ensure!(
        obj(input)?
            .keys()
            .all(|k| matches!(k.as_str(), "base" | "problem")),
        "改方须给原列和整方条件"
    );
    let names = Vec::<String>::deserialize(&input["base"])?;
    let base = names.iter().cloned().collect::<Set>();
    ensure!(
        base.iter()
            .all(|x| !x.trim().is_empty() && !x.starts_with(['!', '@'])),
        "参考药名不合"
    );
    let problem = Problem::deserialize(&input["problem"])?;
    let inverse = transform(Problem::deserialize(&input["problem"])?, &base);
    let family = cover::solve(&inverse, old.map(|x| &x["changes"]))?;
    let choice = &family["common"];
    let mut result =
        json!({"base":names,"inverse":inverse,"minimum":choice["size"],"count":choice["count"]});
    if choice["root"] != 0 {
        let step = if inverse.nth.is_some() {
            choice.get("at").context("极小改方序号越界")?
        } else {
            &choice["one"]
        };
        result["one"] = details(&names, &base, &problem, step)?;
        if let Some(rows) = choice["minimal"].as_array() {
            let mut list = vec![];
            for d in rows {
                list.push(details(&names, &base, &problem, d)?);
            }
            result["candidates"] = list.into();
        }
    }
    result["changes"] = family;
    Ok(result)
}
pub fn query(input: &Value) -> Result<Value> {
    run(input, None)
}
pub fn verify(q: &Value, result: &Value) -> Result<()> {
    ensure!(run(q, Some(result))? == *result, "改方与终值要求不符");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn preserve_unrelated_and_swap() -> Result<()> {
        let q = json!({"base":["x","x","y"],"problem":{"worlds":[
            {"id":"a","needs":{"g":[["x"],["z"]]}}
        ],"blocks":[["x"]]}});
        let answer = query(&q)?;
        assert_eq!(answer["one"]["members"], json!(["y", "z"]));
        assert_eq!(answer["minimum"], 2);
        verify(&q, &answer)
    }
    #[test]
    fn keep_is_smaller_than_any_change() -> Result<()> {
        let q = json!({"base":["x","y"],"problem":{"worlds":[
            {"id":"a","needs":{"g":[["x"],["z"]]}}
        ]}});
        let r = query(&q)?;
        assert_eq!(r["one"]["changed"], json!([]));
        assert_eq!(r["one"]["members"], json!(["x", "y"]));
        Ok(())
    }
}
