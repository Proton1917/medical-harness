//! 处置的先后、同一剂次的复察和只读当时可见报告的策略。
use anyhow::{Context, Result, ensure};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

type Names = BTreeSet<String>;
type Facts = BTreeMap<String, bool>;
type Edges = BTreeMap<String, BTreeMap<String, Names>>;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Order {
    nodes: Vec<String>,
    before: Vec<[String; 2]>,
    slots: Option<usize>,
}

impl Order {
    fn schedule(&self, audit: bool) -> Result<Value> {
        let n = self.nodes.len();
        ensure!(
            n < usize::BITS as usize
                && (n as u64)
                    <= crate::config::json("course.json")?["max_nodes"]
                        .as_u64()
                        .context("缺少事件数范围")?
                && self.nodes.iter().collect::<BTreeSet<_>>().len() == n,
            "事件重复或超出可列举范围"
        );
        let mut pred = vec![0usize; n];
        let idx = |s: &String| {
            self.nodes
                .iter()
                .position(|x| x == s)
                .context("先后约束含未知事件")
        };
        for [x, y] in &self.before {
            pred[idx(y)?] |= 1 << idx(x)?;
        }
        let mut paths = vec![vec![]];
        if audit {
            // 独立插入每个事件生成全排列，再按原始约束过滤。
            for i in 0..n {
                paths = paths
                    .into_iter()
                    .flat_map(|p| {
                        (0..=i).map(move |j| {
                            let mut v = p.clone();
                            v.insert(j, i);
                            v
                        })
                    })
                    .collect();
            }
            paths.retain(|p| {
                self.before.iter().all(|[x, y]| {
                    let pos = |s: &String| p.iter().position(|&i| &self.nodes[i] == s);
                    pos(x) < pos(y)
                })
            });
            paths.sort();
        } else {
            // 只扩充前驱均已出现的事件。
            for _ in 0..n {
                let mut next = vec![];
                for path in paths {
                    let used = path.iter().fold(0usize, |s, &i| s | (1 << i));
                    for (i, &mask) in pred.iter().enumerate() {
                        if used & (1 << i) == 0 && mask & !used == 0 {
                            let mut p = path.clone();
                            p.push(i);
                            next.push(p);
                        }
                    }
                }
                paths = next;
            }
        }
        if paths.is_empty() {
            return Ok(json!({"failure":"严格先后成环"}));
        }
        if self.slots.is_some_and(|s| s < n) {
            return Ok(json!({"failure":"槽位不足"}));
        }
        let mut forced = vec![];
        for i in 0..n {
            for j in 0..n {
                if i != j
                    && paths
                        .iter()
                        .all(|p| p.iter().position(|&k| k == i) < p.iter().position(|&k| k == j))
                {
                    forced.push([&self.nodes[i], &self.nodes[j]]);
                }
            }
        }
        let orders: Vec<_> = paths
            .iter()
            .map(|p| p.iter().map(|&i| &self.nodes[i]).collect::<Vec<_>>())
            .collect();
        Ok(json!({"orders":orders,"forced":forced}))
    }
}

#[derive(Deserialize, Default)]
#[serde(deny_unknown_fields)]
struct Policy {
    depth: usize,
    states: Names,
    terminal: Names,
    edges: Edges,
    read: BTreeMap<String, String>,
    #[serde(default)]
    required: Edges,
}

impl Policy {
    fn solve(&self, audit: bool) -> Result<Value> {
        for (x, actions) in &self.edges {
            for (a, targets) in actions {
                ensure!(a != "终点", "终点标记不能作行动名");
                ensure!(
                    targets.iter().all(|t| self.read.contains_key(t)),
                    "{x} 经 {a} 到达的状态缺读数"
                );
            }
        }
        Ok(self.plan(self.depth, &self.states, audit))
    }

    fn plan(&self, n: usize, states: &Names, audit: bool) -> Value {
        if states.is_empty() {
            return json!({});
        }
        if states.is_subset(&self.terminal) {
            return json!({"终点":true});
        }
        if n == 0 || !states.is_disjoint(&self.terminal) {
            return json!({});
        }
        let mut out = json!({});
        let possible: BTreeSet<_> = states
            .iter()
            .filter_map(|x| self.edges.get(x))
            .flat_map(|m| m.keys())
            .collect();
        'action: for a in possible {
            let mut groups = BTreeMap::<&String, Names>::new();
            for x in states {
                let Some(ys) = self.edges.get(x).and_then(|m| m.get(a)) else {
                    continue 'action;
                };
                if ys.is_empty() {
                    continue 'action;
                }
                if let Some(need) = self.required.get(x).and_then(|m| m.get(a))
                    && !need.iter().all(|o| ys.iter().any(|y| &self.read[y] == o))
                {
                    continue 'action;
                }
                if !audit {
                    for y in ys {
                        groups.entry(&self.read[y]).or_default().insert(y.clone());
                    }
                }
            }
            if audit {
                // 反查每个读数的全部前驱，不能取单个代表接续。
                for (y, o) in &self.read {
                    if states.iter().any(|x| self.edges[x][a].contains(y)) {
                        groups.entry(o).or_default().insert(y.clone());
                    }
                }
            }
            let mut branches = json!({});
            for (o, ys) in groups {
                let next = self.plan(n - 1, &ys, audit);
                if next == json!({}) {
                    continue 'action;
                }
                branches[o] = next;
            }
            out[a] = branches;
        }
        out
    }
}

#[derive(Deserialize)]
struct Request {
    case: String,
    #[serde(default)]
    facts: Facts,
    events: Option<BTreeMap<String, Event>>,
    separate: Option<bool>,
    #[serde(flatten)]
    options: Facts,
}

#[derive(Serialize, Deserialize, PartialEq, Eq)]
struct Event(String, String, String, String, i64, i64);

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Link {
    field: String,
    chain: Vec<String>,
    same: Vec<[String; 2]>,
}
impl Link {
    fn identify(&self, events: &BTreeMap<String, Event>) -> Result<bool> {
        let keys: BTreeSet<_> = self
            .chain
            .iter()
            .chain(self.same.iter().flatten())
            .collect();
        ensure!(
            events.keys().collect::<BTreeSet<_>>() == keys,
            "须列出事件 {keys:?}"
        );
        let mut seen = BTreeMap::new();
        for e in events.values() {
            let key = [&e.0, &e.1, &e.2, &e.3];
            ensure!(key.iter().all(|k| !k.is_empty()), "事件身份不完整");
            let time = (e.4, e.5);
            ensure!(
                seen.insert(key, time).is_none_or(|t| t == time),
                "同一事件出现相抵时间"
            );
        }
        Ok(self.same.iter().all(|[a, b]| events[a] == events[b])
            && self.chain.windows(2).all(|pair| {
                let (a, b) = (&events[&pair[0]], &events[&pair[1]]);
                a.0 == b.0 && a.1 == b.1 && a.2 == b.2 && (a.4, a.5) < (b.4, b.5)
            }))
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Clause {
    name: String,
    line: usize,
    yes: Vec<String>,
    no: Vec<String>,
    #[serde(default)]
    options: Facts,
}

impl Clause {
    fn fires(&self, x: &Facts) -> bool {
        self.yes.iter().all(|k| x.get(k) == Some(&true))
            && self.no.iter().all(|k| x.get(k) == Some(&false))
    }
}

#[derive(Deserialize, Default)]
#[serde(default, deny_unknown_fields)]
struct Effect {
    hit: Vec<String>,
    any_hit: Vec<String>,
    facts: Facts,
    options: Facts,
    answers: Names,
    steps: Vec<String>,
    issue: Option<String>,
}

fn matches(given: &Facts, required: &Facts) -> bool {
    required.iter().all(|(k, &v)| given.get(k) == Some(&v))
}

impl Effect {
    fn applies(&self, hit: &[String], x: &Facts, options: &Facts) -> bool {
        matches(options, &self.options)
            && matches(x, &self.facts)
            && self.hit.iter().all(|k| hit.contains(k))
            && (self.any_hit.is_empty() || self.any_hit.iter().any(|k| hit.contains(k)))
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Topic {
    lines: Vec<usize>,
    #[serde(default)]
    extra: Names,
    switches: Names,
    rules: Vec<Clause>,
    effects: Vec<Effect>,
    #[serde(default)]
    exclude: Vec<Effect>,
    events: Option<Link>,
    review: Option<Review>,
    #[serde(default)]
    latest: bool,
    #[serde(default)]
    expose_hits: bool,
}

impl Topic {
    fn assess(&self, hit: Vec<String>, x: &Facts, options: &Facts) -> Option<Group> {
        if self.exclude.iter().any(|g| g.applies(&hit, x, options)) {
            return None;
        }
        let mut answers = Names::new();
        if self.expose_hits {
            answers.extend(hit.iter().cloned());
        }
        let mut issues = vec![];
        let mut seq = vec![];
        for rule in self.effects.iter().filter(|g| g.applies(&hit, x, options)) {
            answers.extend(rule.answers.iter().cloned());
            issues.extend(rule.issue.iter().cloned());
            seq.extend(rule.steps.iter().cloned());
        }
        let response = self.review.as_ref().map(|r| x[&r.field]);
        Some(Group {
            hit,
            answers,
            issues,
            seq,
            response,
        })
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Review {
    field: String,
    hidden: String,
    revealed: String,
    yes: String,
    no: String,
    unknown: String,
    observe: String,
    done: String,
}

#[derive(PartialEq, Eq)]
struct Group {
    hit: Vec<String>,
    answers: Names,
    issues: Vec<String>,
    seq: Vec<String>,
    response: Option<bool>,
}

struct Bucket {
    key: Group,
    witness: Facts,
    count: usize,
}

impl Bucket {
    fn value(&self, latest: bool, audit: bool) -> Result<Value> {
        let g = &self.key;
        let mut out = json!({"hit":g.hit,"answers":g.answers,"issues":g.issues,"witness":self.witness,"count":self.count});
        if !g.seq.is_empty() {
            let nodes: Vec<_> = g.seq.iter().map(|s| s.to_string()).collect();
            let before = nodes
                .windows(2)
                .map(|p| [p[0].clone(), p[1].clone()])
                .collect();
            out["schedule"] = Order {
                nodes,
                before,
                slots: None,
            }
            .schedule(audit)?;
            if latest {
                out["latest_indication"] = json!(g.seq.last());
            }
        }
        Ok(out)
    }
}

fn common<'a>(mut sets: impl Iterator<Item = &'a Names>) -> Option<Names> {
    let mut out = sets.next()?.clone();
    for next in sets {
        out.retain(|a| next.contains(a));
    }
    Some(out)
}

fn observation(r: &Review, groups: &[Bucket], reveal: bool, audit: bool) -> Result<Value> {
    let mut p = Policy {
        depth: 2,
        states: Names::from(["start".into()]),
        terminal: Names::from(["end".into()]),
        ..Policy::default()
    };
    p.read.insert("end".into(), r.done.clone());
    let mut reports = BTreeMap::<&str, Vec<&Names>>::new();
    for (i, b) in groups.iter().enumerate() {
        let o = if !reveal {
            &r.unknown
        } else if b.witness[&r.field] {
            &r.yes
        } else {
            &r.no
        };
        if audit {
            reports.entry(o).or_default().push(&b.key.answers);
        } else {
            let x = i.to_string();
            p.edges
                .entry("start".into())
                .or_default()
                .entry(r.observe.clone())
                .or_default()
                .insert(x.clone());
            p.read.insert(x.clone(), o.into());
            for a in &b.key.answers {
                p.edges
                    .entry(x.clone())
                    .or_default()
                    .insert(a.clone(), p.terminal.clone());
            }
        }
    }
    if !audit {
        return p.solve(false);
    }
    let mut out = json!({});
    for (o, sets) in reports {
        let choices = common(sets.into_iter()).unwrap();
        if choices.is_empty() {
            return Ok(json!({}));
        }
        for a in choices {
            out[&r.observe][o][a][&r.done] = json!({"终点":true});
        }
    }
    Ok(out)
}

impl Request {
    fn solve(mut self, audit: bool) -> Result<Value> {
        let data = crate::config::json("course.json")?;
        let topic: Topic =
            serde_json::from_value(data["topics"].get(&self.case).context("未知条号")?.clone())?;
        let mut options: Facts = serde_json::from_value(data["defaults"].clone())?;
        if let Some(v) = self.separate {
            ensure!(
                self.options
                    .insert("aligned".into(), !v)
                    .is_none_or(|x| x != v),
                "行动同指选项相抵"
            );
        }
        for (name, v) in self.options {
            let old = options.get_mut(&name).context("未知读法选项")?;
            ensure!(
                *old == v || name == "aligned" || topic.switches.contains(&name),
                "本条不适用该选项"
            );
            *old = v;
        }
        if let Some(events) = &self.events {
            let link = topic.events.as_ref().context("本题不接受事件对应")?;
            let v = link.identify(events)?;
            ensure!(
                self.facts
                    .insert(link.field.clone(), v)
                    .is_none_or(|old| old == v),
                "给证与事件身份相抵"
            );
        }
        let rules: Vec<_> = topic
            .rules
            .iter()
            .filter(|rule| matches(&options, &rule.options))
            .collect();
        let mut keys = topic.extra.clone();
        for r in &rules {
            keys.extend(r.yes.iter().chain(&r.no).cloned());
            ensure!(topic.lines.contains(&r.line), "条文来源未登记");
        }
        ensure!(
            self.facts.keys().all(|k| keys.contains(k)),
            "给证超出本条范围 {keys:?}"
        );
        ensure!(
            topic
                .review
                .as_ref()
                .is_none_or(|r| keys.contains(&r.field)),
            "复察字段未登记"
        );
        let missing: Vec<_> = keys
            .into_iter()
            .filter(|k| !self.facts.contains_key(k))
            .collect();
        ensure!(missing.len() < usize::BITS as usize, "补全数量超出计数范围");
        let mut groups: Vec<Bucket> = vec![];
        let mut facts = self.facts.clone();
        let mut accept = |x: &Facts| {
            let hit = rules
                .iter()
                .filter(|r| r.fires(x))
                .map(|r| r.name.clone())
                .collect();
            let Some(key) = topic.assess(hit, x, &options) else {
                return;
            };
            if let Some(b) = groups.iter_mut().find(|b| b.key == key) {
                b.count += 1;
            } else {
                groups.push(Bucket {
                    key,
                    witness: x.clone(),
                    count: 1,
                });
            }
        };
        if audit {
            // 按每一项给证递归扩展，分别回代原前件，核对见证及每组的全部计数。
            fn extend(rest: &[String], x: &mut Facts, accept: &mut impl FnMut(&Facts)) {
                if let Some((k, tail)) = rest.split_first() {
                    for v in [false, true] {
                        x.insert(k.clone(), v);
                        extend(tail, x, accept);
                    }
                    x.remove(k);
                } else {
                    accept(x);
                }
            }
            extend(&missing, &mut facts, &mut accept);
        } else {
            for bits in 0..(1usize << missing.len()) {
                for (i, k) in missing.iter().rev().enumerate() {
                    facts.insert(k.clone(), bits & (1 << i) != 0);
                }
                accept(&facts);
            }
        }
        let lines = &topic.lines;
        let text = crate::config::text(data["corpus"].as_str().context("缺少底本路径")?)?;
        let mut sources = json!({});
        for (i, s) in text
            .lines()
            .take(*lines.iter().max().context("缺少条号")?)
            .enumerate()
        {
            if lines.contains(&(i + 1)) {
                sources[(i + 1).to_string()] = json!(s);
            }
        }
        ensure!(
            sources.as_object().unwrap().len() == lines.len(),
            "原文行号缺失"
        );
        let mut rule_data = json!({});
        for r in &rules {
            ensure!(rule_data.get(&r.name).is_none(), "本次读法的分支重名");
            rule_data[&r.name] = json!([r.line, r.yes, r.no]);
        }
        let results = groups
            .iter()
            .map(|b| b.value(topic.latest, audit))
            .collect::<Result<Vec<_>>>()?;
        let mut out = json!({"case":self.case,"facts":self.facts,"sources":sources,"rules":rule_data,
            "missing":missing,"groups":results});
        for (k, v) in options {
            out[k] = json!(v);
        }
        if let Some(events) = &self.events {
            out["events"] = json!(events);
        }
        if groups.is_empty() {
            out["status"] = json!("给证相抵");
            return Ok(out);
        }
        let possible: Names = groups
            .iter()
            .flat_map(|b| b.key.answers.iter().cloned())
            .collect();
        let unblocked = common(
            groups
                .iter()
                .filter(|b| b.key.issues.is_empty())
                .map(|b| &b.key.answers),
        );
        out["grounded"] = json!(
            rules
                .iter()
                .filter(|r| r.fires(&self.facts))
                .map(|r| &r.name)
                .collect::<Vec<_>>()
        );
        out["possible"] = json!(possible);
        out["common"] = json!(common(groups.iter().map(|b| &b.key.answers)));
        out["status"] = json!(if unblocked.is_some() {
            "有补全"
        } else {
            "各补全均受阻"
        });
        out["common_unblocked"] = json!(unblocked);
        out["all_have_answers"] = json!(groups.iter().all(|b| !b.key.answers.is_empty()));
        out["blocked"] = json!(
            groups
                .iter()
                .filter(|b| !b.key.issues.is_empty())
                .map(|b| b.count)
                .sum::<usize>()
        );
        if let Some(r) = &topic.review {
            out["policies"][&r.hidden] = observation(r, &groups, false, audit)?;
            out["policies"][&r.revealed] = observation(r, &groups, true, audit)?;
        }
        Ok(out)
    }
}

fn dispatch(request: &Value, audit: bool) -> Result<Value> {
    if request.get("nodes").is_some() {
        return serde_json::from_value::<Order>(request.clone())?.schedule(audit);
    }
    if request.get("depth").is_some() {
        return serde_json::from_value::<Policy>(request.clone())?.solve(audit);
    }
    serde_json::from_value::<Request>(request.clone())?.solve(audit)
}

pub fn query(request: &Value) -> Result<Value> {
    dispatch(request, false)
}

pub fn verify(request: &Value, result: &Value) -> Result<()> {
    ensure!(
        &dispatch(request, true)? == result,
        "病程证书与原证、次序或复察条件不符"
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn order_and_timing() {
        let mut r = json!({"nodes":["甲","乙","丙"],"before":[["甲","丙"]]});
        let answer = query(&r).unwrap();
        assert_eq!(answer["orders"].as_array().unwrap().len(), 3);
        assert_eq!(answer["forced"], r["before"]);
        verify(&r, &answer).unwrap();
        r["slots"] = json!(2);
        assert_eq!(query(&r).unwrap()["failure"], "槽位不足");
        r["before"] = json!([["甲", "丙"], ["丙", "甲"]]);
        assert_eq!(query(&r).unwrap()["failure"], "严格先后成环");
    }
    #[test]
    fn time_and_identity() {
        let mut r = json!({"case":"100","facts":{"前支已服":true,"不差":true},"events":{
            "服药":["甲","一","初","a",0,0],"所指给药":["甲","一","初","a",0,0],"复察":["甲","一","初","b",0,1]}});
        let answer = query(&r).unwrap();
        verify(&r, &answer).unwrap();
        assert_eq!(answer["grounded"], json!(["492·小柴胡汤"]));
        r["events"]["所指给药"][3] = json!("另一剂");
        assert_eq!(query(&r).unwrap()["grounded"], json!([]));
        assert!(verify(&r, &answer).is_err());
    }
    #[test]
    fn review_observation() {
        let mut r = json!({"case":"152","aligned":false,"facts":{"伤寒适用":true,"金匮适用":true,
            "伤寒已服":true,"金匮已服":true,"病未除":true}});
        let mut a = query(&r).unwrap();
        verify(&r, &a).unwrap();
        assert_eq!(a["policies"]["原报告"], json!({}));
        assert_ne!(a["policies"]["加问下否"], json!({}));
        a["groups"][0]["count"] = json!(999);
        assert!(verify(&r, &a).is_err());
        r["narrow"] = json!(true);
        assert_eq!(query(&r).unwrap()["policies"]["加问下否"], json!({}));
    }
    #[test]
    fn required_reports() {
        let mut r = json!({"depth":1,"states":["a","b"],"terminal":["t"],
            "edges":{"a":{"复察":["t"]},"b":{"复察":["t"]}},"read":{"t":"好转"}});
        let a = query(&r).unwrap();
        assert_eq!(a, json!({"复察":{"好转":{"终点":true}}}));
        verify(&r, &a).unwrap();
        r["required"] = json!({"b":{"复察":["好转","未好"]}});
        assert_eq!(query(&r).unwrap(), json!({}));
    }
}
