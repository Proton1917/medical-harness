//! 在同一份资料上分别作有据推导与开放补全。对应只在指定题内启用。
//! 每个投影向量都有满足赋值或穷尽两支的反证，核对时不调用搜索。
use anyhow::{Context, Result, bail, ensure};
use serde::{Deserialize, Serialize};
use serde_json::{Map, Value, json};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Rule {
    id: String,
    school: String,
    refs: Vec<String>,
    needs: Vec<String>,
    gives: Vec<String>,
    #[serde(default)]
    bridge: String,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Source {
    location: String,
    text: String,
}

type Sources = BTreeMap<String, Source>;
type Formulas = BTreeMap<String, Vec<String>>;

#[derive(Deserialize)]
struct Book {
    default_case: String,
    max_ask: usize,
    topics: BTreeMap<String, Vec<Rule>>,
    formulas: Formulas,
    sources: Sources,
}

fn words(v: Option<&Value>) -> Result<Vec<String>> {
    match v {
        None => Ok(vec![]),
        Some(Value::String(s)) => Ok(s.split_whitespace().map(String::from).collect()),
        Some(a @ Value::Array(_)) => Ok(serde_json::from_value(a.clone())?),
        _ => bail!("条件须为文字数组或空格分隔的文字"),
    }
}

fn name(s: &str) -> &str {
    s.strip_prefix('-').unwrap_or(s)
}
fn token(s: &str) -> bool {
    !s.is_empty() && !s.contains([',', '/']) && !s.chars().any(char::is_whitespace)
}

struct Study {
    topic: String,
    case: String,
    rows: Vec<Rule>,
    given: Vec<String>,
    ask: Vec<String>,
    bridges: Vec<String>,
    sources: Sources,
    formulas: Formulas,
    custom: bool,
}

impl Study {
    fn parse(request: &Value, mut book: Book) -> Result<Self> {
        let request = request.as_object().context("应给出题目及条件")?;
        for key in request.keys() {
            ensure!(
                matches!(
                    key.as_str(),
                    "topic"
                        | "case"
                        | "given"
                        | "ask"
                        | "bridges"
                        | "bridge"
                        | "rules"
                        | "sources"
                        | "formulas"
                ),
                "未知字段 {key}"
            );
        }
        let topic = request
            .get("topic")
            .and_then(Value::as_str)
            .context("缺题名")?;
        ensure!(!topic.trim().is_empty(), "题名不能为空");
        let case = match request.get("case") {
            Some(s) => s.as_str().context("记录标识须为文字")?,
            None => book.default_case.as_str(),
        };
        ensure!(!case.trim().is_empty(), "记录标识为空");
        let custom = request.contains_key("rules");
        let rows = if let Some(r) = request.get("rules") {
            if let Some(v) = request.get("sources") {
                let supplied: Sources = serde_json::from_value(v.clone())?;
                for (id, src) in supplied {
                    ensure!(
                        !book.sources.contains_key(&id),
                        "不能覆盖原文位置 {id}，另给引文标识"
                    );
                    book.sources.insert(id, src);
                }
            }
            book.formulas = match request.get("formulas") {
                Some(v) => serde_json::from_value(v.clone())?,
                None => BTreeMap::new(),
            };
            serde_json::from_value(r.clone())?
        } else {
            ensure!(
                !request.contains_key("sources") && !request.contains_key("formulas"),
                "另给来源或方文须同时给出规则"
            );
            book.topics.remove(topic).context("题目不在所录范围")?
        };
        ensure!(!rows.is_empty(), "规则表为空");
        let mut ids = BTreeSet::new();
        let mut refs = BTreeSet::new();
        for row in &rows {
            ensure!(
                ids.insert(&row.id) && !row.id.trim().is_empty(),
                "规则标识为空或重复"
            );
            ensure!(
                token(&row.school) && (row.bridge.is_empty() || token(&row.bridge)),
                "学派或对应名不合格式"
            );
            ensure!(
                !row.refs.is_empty() && !row.gives.is_empty(),
                "{} 缺少书证或后件",
                row.id
            );
            for s in row.needs.iter().chain(&row.gives) {
                ensure!(
                    token(name(s)) && !name(s).starts_with('-'),
                    "有号文字不合格式 {s}"
                );
            }
            refs.extend(row.refs.iter());
            for out in &row.gives {
                if let Some(lines) = book.formulas.get(out) {
                    refs.extend(lines);
                }
            }
        }
        for key in &refs {
            let src = book
                .sources
                .get(*key)
                .with_context(|| format!("缺少引文 {key}"))?;
            ensure!(
                !key.trim().is_empty()
                    && !src.text.trim().is_empty()
                    && !src.location.trim().is_empty(),
                "缺少原文或出处 {key}"
            );
        }
        book.sources.retain(|k, _| refs.contains(k));
        let given = words(request.get("given"))?;
        let ask = words(request.get("ask"))?;
        ensure!(
            !(request.contains_key("bridge") && request.contains_key("bridges")),
            "重复给出对应"
        );
        let bridges = words(request.get("bridges").or(request.get("bridge")))?;
        let terms = Self::terms(&rows);
        ensure!(
            given.iter().all(|s| terms.contains(name(s))),
            "输入不在本题"
        );
        if request.contains_key("ask") {
            ensure!(
                (1..=book.max_ask).contains(&ask.len())
                    && ask.len() < usize::BITS as usize
                    && ask.iter().all(|s| terms.contains(s.as_str()))
                    && ask.iter().collect::<BTreeSet<_>>().len() == ask.len(),
                "须问不同的本题坐标，数量须在本表范围内"
            );
        }
        ensure!(
            bridges
                .iter()
                .all(|x| !x.is_empty() && rows.iter().any(|r| r.bridge == *x))
                && bridges.iter().collect::<BTreeSet<_>>().len() == bridges.len(),
            "未知或重复的对应"
        );
        Ok(Self {
            topic: topic.into(),
            case: case.into(),
            rows,
            given,
            ask,
            bridges,
            sources: book.sources,
            formulas: book.formulas,
            custom,
        })
    }

    fn terms(rows: &[Rule]) -> BTreeSet<&str> {
        rows.iter()
            .flat_map(|r| r.needs.iter().chain(&r.gives))
            .map(|s| name(s))
            .collect()
    }

    fn catalog(&self) -> Value {
        let options: BTreeSet<_> = self
            .rows
            .iter()
            .map(|r| &r.bridge)
            .filter(|x| !x.is_empty())
            .collect();
        json!({"topic":self.topic,"rules":self.rows,"sources":self.sources,
            "questions":Self::terms(&self.rows),"bridges":options,"custom":self.custom})
    }

    fn active(&self, school: Option<&str>, links: &[&str]) -> Vec<&Rule> {
        self.rows
            .iter()
            .filter(|r| {
                school.is_none_or(|s| r.school == s)
                    && (r.bridge.is_empty() || links.contains(&r.bridge.as_str()))
            })
            .collect()
    }

    fn forward(&self, rows: &[&Rule]) -> Value {
        let mut known: BTreeSet<_> = self.given.iter().collect();
        let mut fired = Map::new();
        loop {
            let size = known.len();
            for row in rows {
                if row.needs.iter().all(|v| known.contains(v)) {
                    known.extend(&row.gives);
                    fired.insert(row.id.clone(), json!(row.gives));
                }
            }
            if known.len() == size {
                break;
            }
        }
        let lines: BTreeMap<_, _> = self
            .formulas
            .iter()
            .filter(|(k, _)| known.contains(k))
            .collect();
        json!({"known":known,"fired":fired,"formula_lines":lines})
    }
}

type Lit = (usize, bool);

struct Problem<'a> {
    names: Vec<&'a str>,
    clauses: Vec<Vec<Lit>>,
}

struct Refutation {
    tree: Value,
    used: BTreeSet<usize>,
}

fn split(key: &str, lo: Value, hi: Value) -> Value {
    Value::Array(vec![Value::String(key.into()), lo, hi])
}

impl<'a> Problem<'a> {
    fn new(rows: &[&'a Rule], given: &'a [String]) -> Self {
        let names: Vec<_> = rows
            .iter()
            .flat_map(|r| r.needs.iter().chain(&r.gives))
            .chain(given)
            .map(|s| name(s))
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        let lit = |x: &str, negate: bool| {
            (
                names.binary_search(&name(x)).unwrap(),
                x.starts_with('-') == negate,
            )
        };
        let mut clauses = vec![];
        for r in rows {
            for out in &r.gives {
                let mut clause = vec![];
                for l in r
                    .needs
                    .iter()
                    .map(|s| lit(s, true))
                    .chain([lit(out, false)])
                {
                    if !clause.contains(&l) {
                        clause.push(l);
                    }
                }
                clauses.push(clause);
            }
        }
        clauses.extend(given.iter().map(|s| vec![lit(s, false)]));
        Self { names, clauses }
    }

    // 先传播单文字子句，若仍有选择，则在最短剩余子句上分支。
    // 只把与冲突有关的传播写进反证树，叶号总指向未删减的子句表。
    fn solve(&self, mut model: Vec<Option<bool>>) -> Result<Vec<Option<bool>>, Refutation> {
        let mut reasons = vec![];
        let mut proof = 'search: loop {
            let before = reasons.len();
            let mut best = (usize::MAX, 0);
            'clause: for (i, clause) in self.clauses.iter().enumerate() {
                let mut n = 0;
                let mut first = (0, false);
                for &(k, s) in clause {
                    match model[k] {
                        Some(b) if b == s => continue 'clause,
                        Some(_) => {}
                        None => {
                            if n == 0 {
                                first = (k, s);
                            }
                            n += 1;
                        }
                    }
                }
                let (k, s) = first;
                match n {
                    0 => {
                        break 'search Refutation {
                            tree: json!([i]),
                            used: clause.iter().map(|l| l.0).collect(),
                        };
                    }
                    1 => {
                        model[k] = Some(s);
                        reasons.push((k, s, i));
                    }
                    _ if n < best.0 => best = (n, k),
                    _ => {}
                }
            }
            if best.0 == usize::MAX {
                return Ok(model);
            }
            if before != reasons.len() {
                continue;
            }
            let k = best.1;
            model[k] = Some(false);
            let lo = match self.solve(model.clone()) {
                Ok(m) => return Ok(m),
                Err(p) => p,
            };
            if !lo.used.contains(&k) {
                break lo;
            }
            model[k] = Some(true);
            let hi = match self.solve(model) {
                Ok(m) => return Ok(m),
                Err(p) => p,
            };
            if !hi.used.contains(&k) {
                break hi;
            }
            let mut used = lo.used;
            used.extend(hi.used);
            used.remove(&k);
            break Refutation {
                tree: split(self.names[k], lo.tree, hi.tree),
                used,
            };
        };
        for (k, s, i) in reasons.into_iter().rev() {
            if proof.used.contains(&k) {
                proof.used.extend(self.clauses[i].iter().map(|l| l.0));
                proof.used.remove(&k);
                proof.tree = if s {
                    split(self.names[k], json!([i]), proof.tree)
                } else {
                    split(self.names[k], proof.tree, json!([i]))
                };
            }
        }
        Err(proof)
    }

    fn certify(&self, given: &[String]) -> Value {
        let mut cert = json!({"enabled":[],"assumptions":given,"status":"unsat",
            "model":null,"proof":null,"checked":[]});
        match self.solve(vec![None; self.names.len()]) {
            Ok(values) => {
                let model: BTreeMap<_, _> = self
                    .names
                    .iter()
                    .zip(values)
                    .map(|(k, b)| (*k, b.unwrap_or(false)))
                    .collect();
                cert["model"] = json!(model);
                cert["status"] = json!("sat");
                cert["checked"] = json!(vec![true; self.clauses.len()]);
            }
            Err(p) => cert["proof"] = p.tree,
        }
        cert
    }

    fn replay(&self, tree: &Value, stock: &mut [Option<bool>]) -> Result<()> {
        match tree.as_array().context("反证必须是分支树")?.as_slice() {
            [leaf] => {
                let clause = leaf
                    .as_u64()
                    .and_then(|n| self.clauses.get(n as usize))
                    .context("反证叶无对应子句")?;
                ensure!(
                    clause.iter().all(|&(k, s)| stock[k] == Some(!s)),
                    "反证叶未排除整条子句"
                );
            }
            [key, lo, hi] => {
                let k = self
                    .names
                    .binary_search(&key.as_str().context("分支名格式错误")?)
                    .ok()
                    .context("分支名不在题内")?;
                ensure!(stock[k].is_none(), "同一路径重复分支");
                for (value, node) in [(false, lo), (true, hi)] {
                    stock[k] = Some(value);
                    self.replay(node, stock)?;
                }
                stock[k] = None;
            }
            _ => bail!("反证树缺支或多支"),
        }
        Ok(())
    }

    fn check(&self, cert: &Value, given: &[String]) -> Result<bool> {
        ensure!(
            cert.as_object().is_some_and(|m| m.len() == 6
                && m.contains_key("model")
                && m.contains_key("proof"))
                && cert["enabled"] == json!([])
                && cert["assumptions"] == json!(given),
            "证书或前提不符"
        );
        let checks = cert["checked"].as_array().context("缺少回代记录")?;
        match cert["status"].as_str() {
            Some("sat") => {
                let model = cert["model"].as_object().context("缺少赋值")?;
                ensure!(
                    cert["proof"].is_null()
                        && model.len() == self.names.len()
                        && checks.len() == self.clauses.len()
                        && checks.iter().all(|v| v == true),
                    "见证不完整"
                );
                let values = self
                    .names
                    .iter()
                    .map(|x| model.get(*x).and_then(Value::as_bool).context("非布尔赋值"))
                    .collect::<Result<Vec<_>>>()?;
                ensure!(
                    self.clauses
                        .iter()
                        .all(|c| c.iter().any(|&(k, s)| values[k] == s)),
                    "赋值未满足全部子句"
                );
                Ok(true)
            }
            Some("unsat") => {
                ensure!(
                    cert["model"].is_null() && checks.is_empty(),
                    "无解证书含赋值"
                );
                self.replay(&cert["proof"], &mut vec![None; self.names.len()])?;
                Ok(false)
            }
            _ => bail!("证书状态错误"),
        }
    }
}

struct Ledger<'a> {
    replay: Option<&'a Value>,
    tests: Map<String, Value>,
}

impl Ledger<'_> {
    fn test(&mut self, label: String, rows: &[&Rule], given: &[String]) -> Result<bool> {
        let problem = Problem::new(rows, given);
        let cert = match self.replay {
            Some(result) => result["certificates"]
                .get(&label)
                .with_context(|| format!("缺少证书 {label}"))?
                .clone(),
            None => problem.certify(given),
        };
        let yes = problem
            .check(&cert, given)
            .with_context(|| format!("证书不符 {label}"))?;
        ensure!(self.tests.insert(label, cert).is_none(), "证书键重复");
        Ok(yes)
    }

    fn panel(&mut self, s: &Study, label: &str, rows: &[&Rule]) -> Result<Value> {
        let mut answers = vec![];
        for mask in 0..(1usize << s.ask.len()) {
            let v: Vec<_> = s
                .ask
                .iter()
                .enumerate()
                .map(|(i, x)| {
                    if (mask >> (s.ask.len() - i - 1)) & 1 == 1 {
                        x.clone()
                    } else {
                        format!("-{x}")
                    }
                })
                .collect();
            let mut facts = s.given.clone();
            facts.extend_from_slice(&v);
            if self.test(format!("{label}/{}", v.join(",")), rows, &facts)? {
                answers.push(v);
            }
        }
        if let Some(first) = answers.first() {
            let forced: BTreeSet<_> = first
                .iter()
                .filter(|k| answers.iter().all(|v| v.contains(k)))
                .collect();
            Ok(
                json!({"answers":answers,"conflict":false,"forced":forced,"derived":s.forward(rows)}),
            )
        } else {
            Ok(json!({"answers":[],"conflict":true}))
        }
    }

    // 删除后仍无解的输入可以舍去。由约束单调性，末尾每项均有撤项见证。
    fn core(&mut self, s: &Study, rows: &[&Rule]) -> Result<Value> {
        let mut seen = BTreeSet::new();
        let mut core: Vec<_> = s
            .given
            .iter()
            .filter(|x| seen.insert(*x))
            .cloned()
            .collect();
        for (i, x) in core.clone().into_iter().enumerate() {
            let rest: Vec<_> = core.iter().filter(|&y| *y != x).cloned().collect();
            if !self.test(format!("试撤/{i}"), rows, &rest)? {
                core = rest;
            }
        }
        ensure!(!self.test("冲突核".into(), rows, &core)?, "冲突核仍可满足");
        for x in &core {
            let rest: Vec<_> = core.iter().filter(|&y| y != x).cloned().collect();
            ensure!(
                self.test(format!("撤去/{x}"), rows, &rest)?,
                "未得极小冲突核"
            );
        }
        Ok(json!(core))
    }
}

// 从小到大枚举输入所选对应的所有子集。同样大小时沿用请求顺序。
fn subsets(bridges: &[String]) -> Vec<Vec<&str>> {
    let mut sets = vec![vec![]];
    for b in bridges.iter().rev() {
        let additions: Vec<Vec<_>> = sets
            .iter()
            .map(|v| {
                std::iter::once(b.as_str())
                    .chain(v.iter().copied())
                    .collect()
            })
            .collect();
        sets.splice(..0, additions);
    }
    sets.sort_by_key(Vec::len);
    sets
}

fn evaluate(request: &Value, replay: Option<&Value>) -> Result<Value> {
    let book: Book = serde_json::from_value(crate::config::json("schools.json")?.clone())?;
    if request.as_object().is_some_and(|obj| obj.is_empty()) {
        return Ok(json!({"topics":book.topics.keys().collect::<Vec<_>>()}));
    }
    let s = Study::parse(request, book)?;
    if s.ask.is_empty() {
        return Ok(s.catalog());
    }
    let mut ledger = Ledger {
        replay,
        tests: Map::new(),
    };
    let mut local = Map::new();
    for school in s
        .rows
        .iter()
        .filter(|r| r.bridge.is_empty())
        .map(|r| &r.school)
        .collect::<BTreeSet<_>>()
    {
        local.insert(
            school.clone(),
            ledger.panel(&s, school, &s.active(Some(school), &[]))?,
        );
    }
    let sets = subsets(&s.bridges);
    let mut panels = Map::new();
    for bs in &sets {
        let label = bs.join(",");
        let panel = ledger.panel(&s, &format!("合读/{label}"), &s.active(None, bs))?;
        panels.insert(label, panel);
    }
    let joint = &panels[&s.bridges.join(",")];
    let mut lost = vec![];
    for answer in panels[""]["answers"].as_array().unwrap() {
        if !joint["answers"].as_array().unwrap().contains(answer) {
            let mut minimal: Vec<&Vec<&str>> = vec![];
            for bs in &sets {
                if !minimal.iter().any(|sub| sub.iter().all(|b| bs.contains(b)))
                    && !panels[&bs.join(",")]["answers"]
                        .as_array()
                        .unwrap()
                        .contains(answer)
                {
                    minimal.push(bs);
                }
            }
            lost.push(json!({"answer":answer,"minimal":minimal}));
        }
    }
    let core = if joint["conflict"] == true {
        ledger.core(&s, &s.active(None, sets.last().unwrap()))?
    } else {
        Value::Null
    };
    let mut out = json!({"case":s.case,"topic":s.topic,"given":s.given,"ask":s.ask,"bridges":s.bridges,
        "rules":s.rows,"sources":s.sources,"local":local,"panels":panels,"joint":joint,
        "lost":lost,"input_core":core});
    if s.custom {
        out["custom"] = json!(true);
    }
    out["certificates"] = Value::Object(ledger.tests);
    Ok(out)
}

/// 空请求列题名，省略 ask 列本题判据、出处与可问项。rules 给出整张替换表。
pub fn query(request: &Value) -> Result<Value> {
    evaluate(request, None)
}

/// 按原始请求和证书重建全部投影。允许同一可行向量采用另一份有效见证。
pub fn verify(request: &Value, result: &Value) -> Result<()> {
    ensure!(
        &evaluate(request, Some(result))? == result,
        "分家答案、出处或证书集合与原题不符"
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn checked(request: Value) -> Value {
        let result = query(&request).unwrap();
        verify(&request, &result).unwrap();
        result
    }

    #[test]
    fn catalog_and_direction() {
        let topics = checked(json!({}));
        let mut count = 0;
        for topic in topics["topics"].as_array().unwrap() {
            let menu = checked(json!({"topic":topic}));
            let rules = menu["rules"].as_array().unwrap();
            count += rules.len();
            for rule in rules {
                let output = rule["gives"][0].as_str().unwrap();
                let r = checked(
                    json!({"topic":topic,"given":rule["needs"],"ask":[name(output)],
                    "bridges":if rule["bridge"]=="" {vec![]}else{vec![&rule["bridge"]]}}),
                );
                assert_eq!(r["joint"]["forced"], json!([output]), "{}", rule["id"]);
            }
        }
        assert_eq!(count, 116);
        let both = checked(json!({"topic":"病机","given":"痉 项强 暴强直","ask":"属风 属湿"}));
        assert_eq!(both["joint"]["answers"], json!([["属风", "属湿"]]));
        let rev = checked(json!({"topic":"病机","given":"属风","ask":"暴强直"}));
        assert_eq!(rev["joint"]["forced"], json!([]));
    }

    #[test]
    fn obstruction_and_history() {
        let result = checked(
            json!({"topic":"分层","given":"叶文适用 烦渴 烦热 舌心干 四边红 中心黄或白 太阴伏暑 口渴 -有汗",
            "ask":"叶血分 吴血分","bridge":"同诊血分 边红作舌赤"}),
        );
        assert!(result["joint"]["conflict"] == true);
        assert_eq!(result["input_core"].as_array().unwrap().len(), 9);
        for extra in ["同次发作", "-同次发作"] {
            let r = checked(
                json!({"topic":"传变","given":["前诊太阳病","前诊早于本诊","发汗",extra],"ask":"转属阳明"}),
            );
            assert_eq!(
                r["joint"]["answers"].as_array().unwrap().len(),
                if extra.starts_with('-') { 2 } else { 1 }
            );
        }
        let r = checked(
            json!({"topic":"饮病","given":"咳逆倚息 短气 不得卧 形如肿 不得息","ask":"吴支饮 吴葶苈大枣泻肺汤","bridges":["同诊支饮"]}),
        );
        assert_eq!(r["lost"].as_array().unwrap().len(), 2);
        assert_eq!(r["lost"][0]["minimal"], json!([["同诊支饮"]]));
    }

    #[test]
    fn two_literal_clauses_agree_with_exhaustion() {
        // 独立枚举二元子句的每种组合及每份赋值，也包含完全无解、没有单文字可传播的情形。
        for subset in 0..16 {
            let mut rules = Vec::new();
            for pair in 0..4 {
                if subset & (1 << pair) != 0 {
                    // 禁止这一对赋值，写成甲取所给值时乙须取反面。
                    rules.push(Rule {
                        id: pair.to_string(),
                        school: "试设".into(),
                        refs: vec!["二元关系".into()],
                        needs: vec![if pair & 1 != 0 { "甲" } else { "-甲" }.into()],
                        gives: vec![if pair & 2 != 0 { "-乙" } else { "乙" }.into()],
                        bridge: String::new(),
                    });
                }
            }
            let p = Problem::new(&rules.iter().collect::<Vec<_>>(), &[]);
            let possible = (0..4).any(|v| subset & (1 << v) == 0);
            assert_eq!(p.check(&p.certify(&[]), &[]).unwrap(), possible);
        }
    }

    #[test]
    fn replace_and_replay() {
        let req = json!({"topic":"病机","ask":"属湿","given":"痉",
            "rules":[{"id":"单项假设","school":"试设","refs":["素1960"],"needs":["痉"],"gives":["属湿"]}]});
        let r = checked(req.clone());
        assert_eq!(r["joint"]["forced"], json!(["属湿"]));
        let mut m = r.clone();
        m["certificates"]["合读//属湿"]["model"]["属湿"] = json!(false);
        assert!(verify(&req, &m).is_err());
        let mut p = r.clone();
        p["certificates"]["合读//-属湿"]["proof"] = json!([1000]);
        assert!(verify(&req, &p).is_err());
        assert!(verify(&req, &Value::Null).is_err());
        assert!(
            query(&json!({"topic":"病机","given":"痉","ask":"属湿","bridges":["同诊入营"]}))
                .is_err()
        );
    }
}
