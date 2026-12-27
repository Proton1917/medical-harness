//! 在同一份可达报告上作决定。多项同采的读数保留为一个 JSON 值。
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::collections::{BTreeSet, HashMap, HashSet};

type Set = BTreeSet<usize>;
type Actions = BTreeSet<String>;
type State = Vec<usize>;

struct World<'a> {
    row: usize,
    values: Vec<&'a Value>,
}

struct Problem<'a> {
    rows: &'a [Value],
    actions: Vec<Actions>,
    names: Vec<String>,
    worlds: Vec<World<'a>>,
    by_row: Vec<State>,
}

impl<'a> Problem<'a> {
    fn parse(input: &'a Value) -> Result<Self> {
        let rows = input["rows"].as_array().context("须给出解释号数组")?;
        let mut keys = BTreeSet::new();
        let mut table = Self {
            rows,
            actions: vec![],
            names: vec![],
            worlds: vec![],
            by_row: vec![],
        };
        let fixed = input.get("questions").is_some();
        ensure!(
            fixed != input.get("reports").is_some(),
            "须在确定读数与整份报告中选择一种输入"
        );
        let data = input[if fixed { "questions" } else { "reports" }]
            .as_object()
            .context("采集表须为对象")?;
        if fixed {
            table.names.extend(data.keys().cloned());
        }
        for (i, id) in rows.iter().enumerate() {
            ensure!(
                id.is_string() || id.is_i64() || id.is_u64(),
                "解释号须为字符串或整数"
            );
            let key = id
                .as_str()
                .map(str::to_owned)
                .unwrap_or_else(|| id.to_string());
            ensure!(keys.insert(key.clone()), "解释号重复");
            let mut actions = Actions::new();
            for a in input["actions"][&key]
                .as_array()
                .context("每行须有方案数组")?
            {
                let name = a
                    .as_str()
                    .filter(|s| !s.trim().is_empty())
                    .context("方案标识须为非空字符串")?;
                actions.insert(name.to_owned());
            }
            table.actions.push(actions);
            let start = table.worlds.len();
            if fixed {
                let values = data
                    .values()
                    .map(|col| col.get(&key).context("操作缺少本行读数"))
                    .collect::<Result<_>>()?;
                table.worlds.push(World { row: i, values });
            } else {
                let reports = data
                    .get(&key)
                    .and_then(Value::as_array)
                    .context("缺少整份报告数组")?;
                ensure!(!reports.is_empty(), "解释 {key} 没有可达报告");
                for report in reports {
                    let map = report.as_object().context("报告须为对象")?;
                    if table.worlds.is_empty() {
                        table.names.extend(map.keys().cloned());
                    }
                    ensure!(
                        map.len() == table.names.len(),
                        "须逐份列出完整的同一套采集操作"
                    );
                    let values = table
                        .names
                        .iter()
                        .map(|q| map.get(q).context("缺少采集操作"))
                        .collect::<Result<_>>()?;
                    table.worlds.push(World { row: i, values });
                }
            }
            table.by_row.push((start..table.worlds.len()).collect());
        }
        Ok(table)
    }

    fn group(&self, s: &[usize]) -> Set {
        s.iter().map(|&i| self.worlds[i].row).collect()
    }

    fn shared(&self, rows: &Set) -> Actions {
        let mut it = rows.iter();
        let Some(&first) = it.next() else {
            return Actions::new();
        };
        let mut shared = self.actions[first].clone();
        for &i in it {
            shared.retain(|a| self.actions[i].contains(a));
        }
        shared
    }

    fn partition(&self, s: &[usize], fields: &Set) -> Vec<State> {
        let mut groups: Vec<State> = vec![];
        for &i in s {
            let existing = groups.iter_mut().find(|g| {
                fields
                    .iter()
                    .all(|&q| self.worlds[i].values[q] == self.worlds[g[0]].values[q])
            });
            if let Some(g) = existing {
                g.push(i);
            } else {
                groups.push(vec![i]);
            }
        }
        groups
    }

    fn ids(&self, set: &Set) -> Vec<&Value> {
        set.iter().map(|&i| &self.rows[i]).collect()
    }

    fn labels(&self, set: &Set) -> Vec<&str> {
        set.iter().map(|&i| self.names[i].as_str()).collect()
    }

    // 固定首行报告，逐行加入与之不同的采集操作。差异的超集对击中条件没有新约束。
    fn differences(&self, block: &Set) -> Vec<Set> {
        let first = *block.first().unwrap();
        let mut out = vec![];
        for &a in &self.by_row[first] {
            let mut edges = vec![Set::new()];
            for &r in block.iter().skip(1) {
                let mut next = vec![];
                for &b in &self.by_row[r] {
                    let diff: Set = (0..self.names.len())
                        .filter(|&q| self.worlds[a].values[q] != self.worlds[b].values[q])
                        .collect();
                    next.extend(edges.iter().map(|e| e.union(&diff).copied().collect()));
                }
                edges = minimal(next);
            }
            if edges[0].is_empty() {
                return edges;
            }
            out.extend(edges);
        }
        minimal(out)
    }

    fn optimum(
        &self,
        s: State,
        memo: &mut HashMap<State, (usize, Value, Set)>,
    ) -> (usize, Value, Set) {
        if let Some(found) = memo.get(&s) {
            return found.clone();
        }
        let rows = self.group(&s);
        let common = self.shared(&rows);
        if !common.is_empty() {
            return (
                0,
                json!({"common":common,"rows":self.ids(&rows)}),
                Set::new(),
            );
        }
        let mut best = (self.names.len() + 1, Value::Null, Set::new());
        for (q, name) in self.names.iter().enumerate() {
            let groups = self.partition(&s, &Set::from([q]));
            if groups.len() < 2 {
                continue;
            }
            let mut worst = 0;
            let mut branches = vec![];
            for part in groups {
                let reading = self.worlds[part[0]].values[q];
                let (d, child, _) = self.optimum(part, memo);
                worst = worst.max(d + 1);
                if worst > best.0 {
                    break;
                }
                branches.push(json!({"index":branches.len(),"reading":reading,"next":child}));
            }
            if worst < best.0 {
                best = (
                    worst,
                    json!({"question":name,"branches":branches}),
                    Set::new(),
                );
            }
            if worst == best.0 {
                best.2.insert(q);
            }
        }
        memo.insert(s, best.clone());
        best
    }
}

fn minimal(mut sets: Vec<Set>) -> Vec<Set> {
    sets.sort_by(|a, b| a.len().cmp(&b.len()).then(a.cmp(b)));
    let mut keep: Vec<Set> = vec![];
    for s in sets {
        if !keep.iter().any(|t| t.is_subset(&s)) {
            keep.push(s);
        }
    }
    keep
}

fn hits(edges: Vec<Set>) -> Vec<Set> {
    let mut out = vec![Set::new()];
    for edge in minimal(edges) {
        let mut next = vec![];
        for s in out {
            if s.is_disjoint(&edge) {
                for &i in &edge {
                    let mut t = s.clone();
                    t.insert(i);
                    next.push(t);
                }
            } else {
                next.push(s);
            }
        }
        out = minimal(next);
    }
    out
}

fn base(p: &Problem) -> Value {
    let possible: Actions = p.actions.iter().flatten().cloned().collect();
    let rows = (0..p.rows.len()).collect();
    let unsupported: Set = (0..p.rows.len())
        .filter(|&i| p.actions[i].is_empty())
        .collect();
    json!({"status":"empty_domain","possible":possible,"common":p.shared(&rows),"obstructions":[],
           "unsupported":p.ids(&unsupported),"unresolved":[],"minimal_sets":[],"static_sets":[],
           "static_cost":null,"adaptive_cost":null,"tree":null,"adaptive_roots":[]})
}

fn describe(p: &Problem, result: &mut Value, blocks: &[Set], unresolved: &[Set]) {
    result["obstructions"] = json!(blocks.iter().map(|g| p.ids(g)).collect::<Vec<_>>());
    result["unresolved"] = json!(unresolved.iter().map(|g| p.ids(g)).collect::<Vec<_>>());
    result["status"] = json!(if p.actions.iter().any(Actions::is_empty) {
        "unsupported"
    } else if !unresolved.is_empty() {
        "inseparable"
    } else {
        "solved"
    });
}

fn describe_static(p: &Problem, out: &mut Value, sets: &[Set]) {
    let cost = sets[0].len();
    out["static_cost"] = json!(cost);
    out["minimal_sets"] = json!(sets.iter().map(|g| p.labels(g)).collect::<Vec<_>>());
    out["static_sets"] = json!(
        sets.iter()
            .take_while(|g| g.len() == cost)
            .map(|g| p.labels(g))
            .collect::<Vec<_>>()
    );
}

pub fn query(request: &Value) -> Result<Value> {
    let p = Problem::parse(request)?;
    let mut result = base(&p);
    if p.rows.is_empty() {
        return Ok(result);
    }
    let mut excluded = vec![(0..p.rows.len()).collect()];
    for a in result["possible"].as_array().unwrap() {
        excluded.push(
            (0..p.rows.len())
                .filter(|&r| !p.actions[r].contains(a.as_str().unwrap()))
                .collect(),
        );
    }
    let blocks = hits(excluded);
    let mut unresolved = vec![];
    let mut edges = vec![];
    for b in &blocks {
        let differences = p.differences(b);
        if differences[0].is_empty() {
            unresolved.push(b.clone());
        } else {
            edges.extend(differences);
        }
    }
    describe(&p, &mut result, &blocks, &unresolved);
    if !unresolved.is_empty() {
        return Ok(result);
    }
    let sets = hits(edges);
    describe_static(&p, &mut result, &sets);
    let (depth, tree, roots) = p.optimum((0..p.worlds.len()).collect(), &mut HashMap::new());
    ensure!(!tree.is_null(), "可分性与逐次采集结果相抵");
    result["adaptive_cost"] = json!(depth);
    result["tree"] = tree;
    result["adaptive_roots"] = json!(p.labels(&roots));
    Ok(result)
}

// 由失败组反向找补项。若还有共同方案，任何无共同方案的扩充至少排除其中一种。
// 同理，若一个报告组尚无共同方案，充分的扩充至少须把该组分开。
fn enumerate(
    frontier: Set,
    branches: &impl Fn(&Set) -> Option<Set>,
    seen: &mut HashSet<Set>,
    found: &mut Vec<Set>,
) {
    if !seen.insert(frontier.clone()) || found.iter().any(|s| s.is_subset(&frontier)) {
        return;
    }
    if let Some(choices) = branches(&frontier) {
        for q in choices {
            let mut next = frontier.clone();
            next.insert(q);
            enumerate(next, branches, seen, found);
        }
    } else {
        found.push(frontier);
    }
}

fn search(branches: impl Fn(&Set) -> Option<Set>) -> Vec<Set> {
    let mut out = vec![];
    enumerate(Set::new(), &branches, &mut HashSet::new(), &mut out);
    minimal(out)
}

// 给定预算后只作可行性判断，逐层核实首问和每条分支，独立于最优化递归。
type Budgets = HashMap<(State, usize), bool>;
fn feasible(p: &Problem, s: &State, n: usize, memo: &mut Budgets) -> bool {
    if let Some(&ok) = memo.get(&(s.clone(), n)) {
        return ok;
    }
    let ok = !p.shared(&p.group(s)).is_empty()
        || n > 0
            && (0..p.names.len()).any(|q| {
                let groups = p.partition(s, &Set::from([q]));
                groups.len() > 1 && groups.iter().all(|g| feasible(p, g, n - 1, memo))
            });
    memo.insert((s.clone(), n), ok);
    ok
}

fn certify_tree(p: &Problem, s: &State, node: &Value, memo: &mut Budgets) -> Result<(usize, Set)> {
    let rows = p.group(s);
    let common = p.shared(&rows);
    if !common.is_empty() {
        ensure!(
            *node == json!({"common":common,"rows":p.ids(&rows)}),
            "叶证据有误"
        );
        return Ok((0, Set::new()));
    }
    let depth = (1..=p.names.len())
        .find(|&n| feasible(p, s, n, memo))
        .context("无法分开")?;
    let roots: Set = (0..p.names.len())
        .filter(|&q| {
            let groups = p.partition(s, &Set::from([q]));
            groups.len() > 1 && groups.iter().all(|g| feasible(p, g, depth - 1, memo))
        })
        .collect();
    let q = *roots.first().context("缺少最优首问")?;
    let groups = p.partition(s, &Set::from([q]));
    let branches = node["branches"].as_array().context("缺少分支")?;
    ensure!(
        node.as_object().is_some_and(|m| m.len() == 2)
            && node["question"] == p.names[q]
            && branches.len() == groups.len(),
        "首问或分支数有误"
    );
    for (i, g) in groups.iter().enumerate() {
        let b = &branches[i];
        ensure!(
            b.as_object().is_some_and(|m| m.len() == 3)
                && b["index"] == i
                && b.get("reading") == Some(p.worlds[g[0]].values[q]),
            "分支读数有误"
        );
        let (cost, _) = certify_tree(p, g, &b["next"], memo)?;
        ensure!(cost < depth, "子树超出预算");
    }
    Ok((depth, roots))
}

pub fn verify(request: &Value, result: &Value) -> Result<()> {
    let p = Problem::parse(request)?;
    let mut expected = base(&p);
    if !p.rows.is_empty() {
        let initial: State = (0..p.worlds.len()).collect();
        let blocks = search(|s| {
            if s.is_empty() {
                return Some((0..p.rows.len()).collect());
            }
            let common = p.shared(s);
            let a = common.first()?;
            Some(
                (0..p.rows.len())
                    .filter(|&i| !p.actions[i].contains(a))
                    .collect(),
            )
        });
        let groups = p.partition(&initial, &(0..p.names.len()).collect());
        let unresolved: Vec<_> = blocks
            .iter()
            .filter(|b| groups.iter().any(|g| b.is_subset(&p.group(g))))
            .cloned()
            .collect();
        describe(&p, &mut expected, &blocks, &unresolved);
        if unresolved.is_empty() {
            let sets = search(|s| {
                let group = p
                    .partition(&initial, s)
                    .into_iter()
                    .find(|g| p.shared(&p.group(g)).is_empty())?;
                Some(
                    (0..p.names.len())
                        .filter(|&q| p.partition(&group, &Set::from([q])).len() > 1)
                        .collect(),
                )
            });
            ensure!(!sets.is_empty(), "未能核实可分性");
            describe_static(&p, &mut expected, &sets);
            let (d, roots) = certify_tree(&p, &initial, &result["tree"], &mut HashMap::new())?;
            expected["adaptive_cost"] = json!(d);
            expected["adaptive_roots"] = json!(p.labels(&roots));
            expected["tree"] = result["tree"].clone();
        }
    }
    ensure!(&expected == result, "补证证书与解释或报告不符");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn adaptive_branch_and_null_reading() {
        let r = json!({"rows":["甲","乙","丙","丁"],"actions":{"甲":["A"],"乙":["B"],"丙":["C"],"丁":["D"]},
            "questions":{"分别":{"甲":null,"乙":null,"丙":1,"丁":1},
            "先查":{"甲":0,"乙":1,"丙":0,"丁":0},"后查":{"甲":0,"乙":0,"丙":0,"丁":1}}});
        let mut answer = query(&r).unwrap();
        assert_eq!(answer["static_cost"], 3);
        assert_eq!(answer["adaptive_cost"], 2);
        assert_eq!(answer["adaptive_roots"], json!(["分别"]));
        verify(&r, &answer).unwrap();
        let branch = answer["tree"]["branches"][0].as_object_mut().unwrap();
        branch.remove("reading");
        branch.insert("extra".into(), Value::Null);
        assert!(verify(&r, &answer).is_err());
    }

    #[test]
    fn correlated() {
        let mut r = json!({"rows":["甲","乙"],"actions":{"甲":["A"],"乙":["B"]},
            "reports":{"甲":[{"一":0,"二":0},{"一":1,"二":1}],"乙":[{"一":0,"二":1},{"一":1,"二":0}]}});
        let mut answer = query(&r).unwrap();
        verify(&r, &answer).unwrap();
        assert_eq!(answer["adaptive_cost"], 2);
        answer["tree"]["branches"][0]["reading"] = json!(1);
        assert!(verify(&r, &answer).is_err());
        r["reports"]["甲"][0]["一"] = json!(1);
        let no = query(&r).unwrap();
        assert_eq!(no["status"], "inseparable");
        verify(&r, &no).unwrap();
    }
    #[test]
    fn one_collection() {
        let mut r = json!({"rows":[1,2,3],"actions":{"1":["甲","乙"],"2":["乙","丙"],"3":["甲","丙"]},
            "questions":{"同采":{"1":[0,1],"2":[1,1],"3":[0,0]}}});
        let answer = query(&r).unwrap();
        assert_eq!(answer["obstructions"], json!([[1, 2, 3]]));
        assert_eq!(answer["static_cost"], 1);
        verify(&r, &answer).unwrap();
        r["actions"]["3"] = json!([]);
        let answer = query(&r).unwrap();
        assert_eq!(answer["status"], "unsupported");
        verify(&r, &answer).unwrap();
    }
}
