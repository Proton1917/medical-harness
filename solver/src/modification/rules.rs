//! 数据表提供观察词、逻辑表达式、释读选项、原药列与方后条件。
//! 每个组合都是同一份记录。未给的观察不能用作否定证据。
use super::*;
use serde_json::Map;

pub(super) type Facts = Vec<Option<bool>>;
pub(super) type Data = Map<String, Value>;
type Named = Vec<(String, Expr)>;

#[derive(Deserialize)]
pub(super) struct Choice {
    pub name: String,
    when: Value,
    pub edits: Vec<Edit>,
}
#[derive(Deserialize)]
pub(super) struct Group {
    keys: Vec<String>,
    see: Option<Vec<Value>>,
}
#[derive(Deserialize)]
pub(super) struct Spec {
    pub fields: Vec<String>,
    pub late: Vec<String>,
    aliases: BTreeMap<String, (String, bool)>,
    pub options: Data,
    option_aliases: BTreeMap<String, String>,
    definitions: Data,
    pub groups: Vec<Group>,
    pub replay: Vec<Group>,
    guards: Vec<Value>,
    unify: Vec<(String, String, String)>,
    impossible: String,
    readings: Data,
    action_column: String,
    post: Data,
    exclusions: Vec<(Value, String)>,
    pub method: String,
    units: BTreeMap<String, (u64, String)>,
    pub base: Vec<Slot>,
    original: String,
    pub branches: Vec<Choice>,
    pub check: Audit,
}

#[derive(Deserialize)]
pub(super) struct Audit {
    pub vary: String,
    pub target: Value,
    pub fields: Vec<String>,
    pub fixed: Vec<String>,
    pub label: String,
    pub single_fields: Vec<String>,
    pub signs: Data,
    pub targets: Vec<Value>,
}

pub(super) enum Expr {
    Atom(usize, bool),
    Flag(bool),
    All(Vec<Expr>),
    Any(Vec<Expr>),
    One(Vec<Expr>),
    Not(Box<Expr>),
}
impl Expr {
    pub fn holds(&self, x: &Facts) -> bool {
        match self {
            Self::Atom(i, b) => x[*i] == Some(*b),
            Self::Flag(v) => *v,
            Self::All(v) => v.iter().all(|a| a.holds(x)),
            Self::Any(v) => v.iter().any(|a| a.holds(x)),
            Self::One(v) => v.iter().filter(|a| a.holds(x)).take(2).count() == 1,
            Self::Not(a) => !a.holds(x),
        }
    }
    fn known(&self, x: &Facts) -> bool {
        match self {
            Self::Atom(i, _) => x[*i].is_some(),
            Self::Flag(_) => true,
            Self::All(v) | Self::Any(v) | Self::One(v) => v.iter().all(|a| a.known(x)),
            Self::Not(a) => a.known(x),
        }
    }
}

fn index(keys: &[String], k: &str) -> Result<usize> {
    keys.iter()
        .position(|s| s == k)
        .with_context(|| format!("未收录的输入，{k}"))
}

pub(super) fn enumerate(keys: &[String], fields: &[String], given: &Facts) -> Result<Vec<Facts>> {
    let mut xs = vec![given.clone()];
    for k in keys {
        let i = index(fields, k)?;
        if given[i].is_none() {
            xs = xs
                .into_iter()
                .flat_map(|mut x| {
                    x[i] = Some(false);
                    let mut y = x.clone();
                    y[i] = Some(true);
                    [x, y]
                })
                .collect();
        }
    }
    Ok(xs)
}

pub(super) fn positives<'a>(fields: &'a [String], x: &Facts) -> Vec<&'a str> {
    fields
        .iter()
        .zip(x)
        .filter_map(|(name, v)| (*v == Some(true)).then_some(name.as_str()))
        .collect()
}

impl Spec {
    pub fn load() -> Result<Self> {
        let s: Self = serde_json::from_value(crate::config::json("modification.json")?.clone())?;
        let mut keys = BTreeSet::new();
        ensure!(
            s.fields
                .iter()
                .chain(&s.late)
                .all(|k| !k.is_empty() && keys.insert(k)),
            "观察重名"
        );
        let mut ids = BTreeSet::new();
        ensure!(
            s.branches
                .iter()
                .all(|b| b.name.chars().count() == 1 && ids.insert(&b.name) && !b.edits.is_empty()),
            "分支代号须单字且不重复"
        );
        ensure!(
            s.options
                .values()
                .all(|v| v.as_array().is_some_and(|a| !a.is_empty())),
            "读法选项为空"
        );
        Ok(s)
    }
    pub fn options(&self, req: &Value) -> Result<Data> {
        let mut opts: Data = self
            .options
            .iter()
            .map(|(k, v)| (k.clone(), v[0].clone()))
            .collect();
        let mut seen = BTreeSet::new();
        for (k, v) in req.as_object().context("查询应为对象")? {
            if k == "yes" || k == "no" {
                continue;
            }
            let name = self.option_aliases.get(k).unwrap_or(k);
            ensure!(
                self.options
                    .get(name)
                    .and_then(Value::as_array)
                    .is_some_and(|a| a.contains(v))
                    && seen.insert(name),
                "未知或重复读法，{k}"
            );
            opts.insert(name.clone(), v.clone());
        }
        Ok(opts)
    }
    fn parse(
        &self,
        raw: &Value,
        fields: &[String],
        opts: &Data,
        stack: &mut BTreeSet<String>,
    ) -> Result<Expr> {
        if let Some(s) = raw.as_str() {
            if let Some(k) = s.strip_prefix('@') {
                ensure!(stack.insert(k.into()), "条件循环，{k}");
                let v = self.parse(
                    self.definitions
                        .get(k)
                        .with_context(|| format!("未知条件，{k}"))?,
                    fields,
                    opts,
                    stack,
                )?;
                stack.remove(k);
                return Ok(v);
            }
            return Ok(Expr::Atom(
                index(fields, s.strip_prefix('!').unwrap_or(s))?,
                !s.starts_with('!'),
            ));
        }
        let (op, args) = raw
            .as_array()
            .and_then(|a| a.split_first())
            .context("空条件")?;
        let mut child = |a: &Value| self.parse(a, fields, opts, stack);
        let token = || {
            args.first()
                .and_then(Value::as_str)
                .and_then(|s| opts.get(s))
                .context("未知选项")
        };
        Ok(match op.as_str().context("操作名须为文字")? {
            "flag" if args.len() == 1 => Expr::Flag(token()?.as_bool().context("选项须为布尔值")?),
            "select" if args.len() == 1 => child(&json!(format!(
                "@{}",
                token()?.as_str().context("选项须为文字")?
            )))?,
            "not" if args.len() == 1 => Expr::Not(Box::new(child(&args[0])?)),
            "all" => Expr::All(args.iter().map(child).collect::<Result<_>>()?),
            "any" => Expr::Any(args.iter().map(child).collect::<Result<_>>()?),
            "one" => Expr::One(args.iter().map(child).collect::<Result<_>>()?),
            other => anyhow::bail!("未识别的条件表达式，{other}"),
        })
    }
    pub fn compile(&self, raw: &Value, opts: &Data) -> Result<Expr> {
        self.parse(raw, &self.fields, opts, &mut BTreeSet::new())
    }
    fn named(&self, raw: &Data, keys: &[String], opts: &Data) -> Result<Named> {
        raw.iter()
            .map(|(k, v)| Ok((k.clone(), self.parse(v, keys, opts, &mut BTreeSet::new())?)))
            .collect()
    }
    pub fn input(&self, req: &Value, opts: &Data) -> Result<(Data, Facts, Facts)> {
        let mut map = Map::new();
        let mut early = vec![None; self.fields.len()];
        let mut late = vec![None; self.late.len()];
        for (tag, value) in [("yes", true), ("no", false)] {
            let Some(v) = req.get(tag) else {
                continue;
            };
            for item in v.as_array().context("观察须为列表")? {
                let name = item.as_str().context("观察名须为文字")?;
                let (k, val) = self
                    .aliases
                    .get(name)
                    .map_or((name, value), |(s, b)| (s.as_str(), value == *b));
                ensure!(
                    map.insert(k.into(), json!(val)).is_none_or(|b| b == val),
                    "同次相反记录，{k}"
                );
                if let Ok(i) = index(&self.fields, k) {
                    early[i] = Some(val);
                } else {
                    late[index(&self.late, k)?] = Some(val);
                }
            }
        }
        loop {
            let mut changed = false;
            for (flag, a, b) in &self.unify {
                if opts[flag] == true {
                    let (i, j) = (index(&self.fields, a)?, index(&self.fields, b)?);
                    if early[i].is_some() != early[j].is_some() {
                        let val = early[i].or(early[j]);
                        early[i] = val;
                        early[j] = val;
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }
        Ok((map, early, late))
    }
    // 各组先独立枚举，按会传给下游的联合读数取代表。核对端换一组分解。
    pub fn representatives(
        &self,
        groups: &[Group],
        given: &Facts,
        opts: &Data,
    ) -> Result<Vec<Facts>> {
        let mut guards = self
            .guards
            .iter()
            .map(|g| self.compile(g, opts))
            .collect::<Result<Vec<_>>>()?;
        for (flag, a, b) in &self.unify {
            if opts[flag] == true {
                guards.push(self.compile(
                    &json!([
                        "any",
                        ["all", a, b],
                        ["all", format!("!{a}"), format!("!{b}")]
                    ]),
                    opts,
                )?);
            }
        }
        let mut used = BTreeSet::new();
        let mut rows = vec![given.clone()];
        for group in groups {
            let indices = group
                .keys
                .iter()
                .map(|k| index(&self.fields, k))
                .collect::<Result<Vec<_>>>()?;
            ensure!(indices.iter().all(|i| used.insert(*i)), "观察组重叠");
            let mut pool = vec![];
            let mut seen = BTreeSet::new();
            let target = group
                .see
                .as_ref()
                .map(|exprs| {
                    exprs
                        .iter()
                        .map(|v| self.compile(v, opts))
                        .collect::<Result<Vec<_>>>()
                })
                .transpose()?;
            for x in enumerate(&group.keys, &self.fields, given)? {
                if guards.iter().any(|r| r.known(&x) && !r.holds(&x)) {
                    continue;
                }
                if let Some(t) = &target {
                    ensure!(t.iter().all(|e| e.known(&x)), "分组读数跨越了未给的观察");
                    if !seen.insert(t.iter().map(|e| e.holds(&x)).collect::<Vec<_>>()) {
                        continue;
                    }
                }
                pool.push(x);
            }
            let mut next = vec![];
            for x in rows {
                for local in &pool {
                    let mut full = x.clone();
                    for &i in &indices {
                        full[i] = local[i];
                    }
                    next.push(full);
                }
            }
            rows = next;
        }
        ensure!(used.len() == self.fields.len(), "分组遗漏观察");
        rows.retain(|x| guards.iter().all(|e| e.holds(x)));
        Ok(rows)
    }

    pub fn actions(&self, opts: &Data) -> Result<Vec<Expr>> {
        self.branches
            .iter()
            .map(|b| self.compile(&b.when, opts))
            .collect()
    }
    pub fn read(&self, opts: &Data) -> Result<Named> {
        self.named(&self.readings, &self.fields, opts)
    }
    pub fn code(&self, active: &[usize]) -> String {
        active
            .iter()
            .map(|&i| self.branches[i].name.as_str())
            .collect()
    }

    pub fn run(&self, order: &[usize], strict: bool) -> Result<Vec<Slot>> {
        let mut slots = self.base.clone();
        for &i in order {
            for e in &self.branches[i].edits {
                e.apply(&mut slots, strict)?;
            }
        }
        Ok(slots)
    }
    pub fn clashes(&self, active: &[usize], strict: bool) -> Vec<[String; 2]> {
        let mut out = vec![];
        for (p, &i) in active.iter().enumerate() {
            for &j in &active[p + 1..] {
                for edit in &self.branches[i].edits {
                    if self.branches[j]
                        .edits
                        .iter()
                        .any(|e| !edit.compatible(e, strict))
                    {
                        out.push([self.code(&[i, j]), edit.key().into()]);
                    }
                }
            }
        }
        out
    }
    fn render(&self, order: &[usize]) -> Result<Value> {
        let slots = self.run(order, false)?;
        ensure!(
            checks::review(self, order, &slots, &self.method),
            "终方未通过回代"
        );
        let mut result = Map::new();
        for s in slots {
            let (word, _) = self
                .units
                .iter()
                .find(|(_, u)| u.0 == s.amount && u.1 == s.unit)
                .context("缺原量显示")?;
            let display = if s.prep.is_empty() {
                word.clone()
            } else {
                format!("{}，{}", word, s.prep)
            };
            result.insert(s.key, json!(display));
        }
        Ok(Value::Object(result))
    }
}

pub(super) fn read(tests: &Named, x: &Facts) -> Vec<bool> {
    tests.iter().map(|(_, e)| e.holds(x)).collect()
}
pub(super) fn active(tests: &[Expr], x: &Facts) -> Vec<usize> {
    tests
        .iter()
        .enumerate()
        .filter_map(|(i, e)| e.holds(x).then_some(i))
        .collect()
}
fn witness(fields: &[String], x: &Facts) -> Value {
    let mut names = positives(fields, x);
    names.sort_unstable();
    json!(names)
}
pub(super) fn key(mut values: Vec<bool>, code: String) -> Value {
    let mut items = Vec::with_capacity(values.len() + 1);
    items.extend(values.drain(..).map(Value::Bool));
    items.push(json!(code));
    Value::Array(items)
}
pub(super) fn solve(request: &Value) -> Result<Value> {
    let s = Spec::load()?;
    let opts = s.options(request)?;
    let mode: Mode = serde_json::from_value(opts.get("mode").context("缺加减模式")?.clone())?;
    let (given, early, late) = s.input(request, &opts)?;
    let cases = s.read(&opts)?;
    let branches = s.actions(&opts)?;
    let exclusions = s
        .exclusions
        .iter()
        .map(|(test, reason)| Ok((s.compile(test, &opts)?, reason)))
        .collect::<Result<Vec<_>>>()?;
    let mut records = vec![];
    let mut plans = Map::new();
    let mut common: Option<BTreeSet<String>> = None;
    let mut forced = vec![true; cases.len()];
    let mut seen = BTreeSet::new();
    for x in s.representatives(&s.groups, &early, &opts)? {
        let values = read(&cases, &x);
        let selected = active(&branches, &x);
        if !seen.insert((values.clone(), selected.clone())) {
            continue;
        }
        for (b, &v) in forced.iter_mut().zip(&values) {
            *b &= v;
        }
        let mut names = BTreeSet::new();
        let mut reason = json!("");
        if let Some((_, why)) = exclusions.iter().find(|(e, _)| e.holds(&x)) {
            reason = json!(why);
        } else {
            let options = if mode == Mode::Split && !selected.is_empty() {
                selected
                    .iter()
                    .map(std::slice::from_ref)
                    .collect::<Vec<_>>()
            } else {
                vec![selected.as_slice()]
            };
            for order in options {
                let errors = s.clashes(order, mode == Mode::Strict);
                if !errors.is_empty() {
                    reason = json!(errors);
                    continue;
                }
                let name = if order.is_empty() {
                    s.original.clone()
                } else {
                    s.code(order)
                };
                if !plans.contains_key(&name) {
                    plans.insert(name.clone(), s.render(order)?);
                }
                names.insert(name);
            }
        }
        records.push(json!({"读数":key(values,s.code(&selected)),"方案":names,"未通过":reason,"见证中真项":witness(&s.fields,&x)}));
        if let Some(c) = &mut common {
            c.retain(|n| names.contains(n));
        } else {
            common = Some(names);
        }
    }
    if records.is_empty() {
        return Ok(json!({"无解":s.impossible,"输入":given}));
    }
    let direct = read(&cases, &early)
        .into_iter()
        .zip(&forced)
        .map(|(a, b)| a && *b)
        .collect();
    let late_tests = s.named(&s.post, &s.late, &opts)?;
    let mut post = vec![];
    let mut seen = BTreeSet::new();
    for x in enumerate(&s.late, &s.late, &late)? {
        let values = read(&late_tests, &x);
        if seen.insert(values.clone()) {
            post.push(json!({"读数":values,"见证中真项":witness(&s.late,&x)}));
        }
    }
    let mut labels = s.readings.keys().collect::<Vec<_>>();
    labels.push(&s.action_column);
    Ok(
        json!({"输入":given,"读法":opts.values().collect::<Vec<_>>(),"服前列":s.fields,"读数列":labels,
     "明给触发":key(direct,s.code(&active(&branches,&early))),"补全均触发":forced,"服前":records,
     "至少一解可取":plans,"各解共有":common,"共用方后法":s.method,"后诊列":s.late,
     "后诊读数列":s.post.keys().collect::<Vec<_>>(),"后诊明给触发":read(&late_tests,&late),"后诊":post}),
    )
}
