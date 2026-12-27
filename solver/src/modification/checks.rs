//! 由方文各支反查终值。独立展开正文观察，用完整读数表核验分组消元。
use super::rules::*;
use super::*;

pub(super) fn review(f: &Spec, order: &[usize], slots: &[Slot], method: &str) -> bool {
    if method != f.method {
        return false;
    }
    let by_key: BTreeMap<_, _> = slots.iter().map(|s| (s.key.as_str(), s)).collect();
    if slots.len() != by_key.len() {
        return false;
    }
    let mut touched = BTreeSet::new();
    let mut increments = BTreeMap::new();
    for &i in order {
        for edit in &f.branches[i].edits {
            let required = match edit {
                Edit::Set(s) => Some(s),
                Edit::Remove { .. } => None,
                Edit::Add { key, amount, unit } => {
                    let Some(target) = by_key.get(key.as_str()) else {
                        return false;
                    };
                    if target.unit != *unit {
                        return false;
                    }
                    *increments.entry(key.as_str()).or_insert(0_u128) += u128::from(*amount);
                    touched.insert(key.as_str());
                    continue;
                }
            };
            if by_key.get(edit.key()).copied() != required {
                return false;
            }
            touched.insert(edit.key());
        }
    }
    for (key, add) in increments {
        let out = by_key[key];
        let before = f.base.iter().find(|s| s.key == key);
        if before.is_some_and(|s| s.unit != out.unit)
            || before.map_or("", |s| s.prep.as_str()) != out.prep
            || u128::from(before.map_or(0, |s| s.amount)) + add != u128::from(out.amount)
        {
            return false;
        }
    }
    f.base
        .iter()
        .all(|s| touched.contains(s.key.as_str()) || by_key.get(s.key.as_str()) == Some(&s))
        && slots
            .iter()
            .all(|s| touched.contains(s.key.as_str()) || f.base.contains(s))
}

fn permutations(
    v: &mut [usize],
    p: usize,
    f: &mut impl FnMut(&[usize]) -> Result<()>,
) -> Result<()> {
    if v.len() == p {
        return f(v);
    }
    for j in p..v.len() {
        v.swap(p, j);
        permutations(v, p + 1, f)?;
        v.swap(p, j);
    }
    Ok(())
}

pub(super) fn replay(request: &Value, result: &Value) -> Result<()> {
    let s = Spec::load()?;
    let opts = s.options(request)?;
    let (_, given, _) = s.input(request, &opts)?;
    let actions = s.actions(&opts)?;
    let tests = s.read(&opts)?;
    let mut expected = BTreeSet::new();
    for x in s.representatives(&s.replay, &given, &opts)? {
        expected.insert((read(&tests, &x), active(&actions, &x)));
    }
    if result.get("无解").is_some() {
        ensure!(expected.is_empty(), "尚有可行记录");
        return Ok(());
    }
    for row in result["服前"].as_array().context("缺服前表")? {
        let names = row["见证中真项"].as_array().context("缺见证")?;
        let x: Facts = s
            .fields
            .iter()
            .map(|name| Some(names.iter().any(|v| v == name)))
            .collect();
        ensure!(
            x.iter().zip(&given).all(|(v, g)| g.is_none() || v == g),
            "见证改变了所给观察"
        );
        let values = read(&tests, &x);
        let set = active(&actions, &x);
        ensure!(
            row["读数"] == key(values.clone(), s.code(&set)) && expected.remove(&(values, set)),
            "重复或错误的读数"
        );
    }
    ensure!(expected.is_empty(), "遗漏可行解");
    Ok(())
}

fn singles(s: &Spec, opts: &Data, base: &Facts) -> Result<Value> {
    let cfg = &s.check;
    let targets = cfg
        .targets
        .iter()
        .map(|v| s.compile(v, opts))
        .collect::<Result<Vec<_>>>()?;
    ensure!(!targets.is_empty(), "缺判定目标");
    let signs = cfg
        .signs
        .values()
        .map(|v| s.compile(v, opts))
        .collect::<Result<Vec<_>>>()?;
    let mut totals = vec![vec![0usize; targets.len() + 1]; signs.len()];
    let mut examples = vec![None; signs.len()];
    for x in enumerate(&cfg.single_fields, &s.fields, base)? {
        let hits = targets.iter().map(|e| e.holds(&x)).collect::<Vec<_>>();
        for (i, sign) in signs.iter().enumerate() {
            if sign.holds(&x) {
                totals[i][0] += 1;
                for (j, y) in hits.iter().enumerate() {
                    totals[i][j + 1] += usize::from(!y);
                }
                if !hits[0] && examples[i].is_none() {
                    examples[i] = Some(
                        positives(&s.fields, &x)
                            .into_iter()
                            .filter(|&k| cfg.single_fields.iter().any(|s| s == k))
                            .collect::<Vec<_>>(),
                    );
                }
            }
        }
    }
    let mut output = Data::new();
    for (i, k) in cfg.signs.keys().enumerate() {
        let mut v = totals[i].iter().map(|n| json!(n)).collect::<Vec<_>>();
        v.push(json!(examples[i]));
        output.insert(k.clone(), Value::Array(v));
    }
    Ok(Value::Object(output))
}

pub(super) fn audit() -> Result<Value> {
    let f = Spec::load()?;
    let cfg = &f.check;
    let opts = f.options(&json!({}))?;
    let (_, base, _) = f.input(&json!({"yes":cfg.fixed}), &opts)?;
    let mut subsets = BTreeSet::new();
    let mut scopes = Data::new();
    let rows = enumerate(&cfg.fields, &f.fields, &base)?;
    let actions = f.actions(&opts)?;
    for x in &rows {
        subsets.insert(active(&actions, x));
    }
    for value in f
        .options
        .get(&cfg.vary)
        .and_then(Value::as_array)
        .context("缺比较读法")?
    {
        let mut trial = opts.clone();
        trial.insert(cfg.vary.clone(), value.clone());
        let target = f.compile(&cfg.target, &trial)?;
        let count = rows.iter().filter(|x| target.holds(x)).count();
        scopes.insert(value.as_str().context("读法须具名")?.into(), json!(count));
    }
    let (mut compatible, mut strict, mut count) = (0usize, 0usize, 0usize);
    for active in &subsets {
        let valid = f.clashes(active, false).is_empty();
        let once = f.clashes(active, true).is_empty();
        let mut answers = BTreeSet::new();
        permutations(&mut active.clone(), 0, &mut |order| {
            count += 1;
            let out = f.run(order, false)?;
            let pass = review(&f, active, &out, &f.method);
            ensure!(
                pass == valid && (pass && f.run(order, true).is_ok()) == once,
                "去药或终值条件"
            );
            let canonical: BTreeMap<_, _> = out
                .into_iter()
                .map(|s| (s.key, (s.amount, s.unit, s.prep)))
                .collect();
            answers.insert(canonical);
            Ok(())
        })?;
        ensure!((answers.len() == 1) == valid, "重排不变性");
        if valid {
            compatible += 1;
            let mut slots = f.run(active, false)?;
            for i in 0..slots.len() {
                let mut changed = slots.clone();
                changed[i].amount ^= 1;
                ensure!(!review(&f, active, &changed, &f.method), "误量未检出");
                changed.remove(i);
                ensure!(!review(&f, active, &changed, &f.method), "漏味未检出");
            }
            ensure!(!review(&f, active, &slots, ""), "工序缺项");
            slots.push(Slot {
                key: "外加".into(),
                unit: String::new(),
                amount: 1,
                prep: String::new(),
            });
            ensure!(!review(&f, active, &slots, &f.method), "多味未检出");
        }
        strict += usize::from(once);
    }
    Ok(
        json!({"方后条件组":subsets.len(),"全次序":count,"终值相容":compatible,"去药须在位":strict,
        (cfg.label.clone()):scopes,"逐候":singles(&f,&opts,&base)?}),
    )
}
