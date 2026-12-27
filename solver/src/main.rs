use anyhow::{Context, Result, bail, ensure};
use medical_harness::{Solver, config, display, patient, value};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    env,
    io::{self, BufRead, Read, Write},
};

const HELP: &str = r#"medical-harness [主题] --case 'JSON' | --case -
  --example 名称     从输入示例求解
  --input 名称       显示例子的输入
  --list             列出输入和提问项
  --brief            摘要
  --text             病历、推导、候选、审查及补证的中文记录
  --why 判断号       列出推理、见证和依据
  --nth 序号         与 --why 同用，从 0 起读取一组极小补证
  --rule 律号        取指定律的前件作有号输入
  --formula 方名     有号域反查，星号查全部
  --verify -         从标准输入回读完整证书，可另给原问题
  --batch            每行一个 JSON 对象，含 topic、case，可另给 formula 与 verify
  --config 目录      用该目录下的同名文件覆盖默认条件
  --root 目录        指定原典与数据所在的仓库
  --pretty           缩进输出

主题
  patient（病历求解） application（逐诊补全） records chart library solve near schools
  course questions versions modification combination materia adjust
  variants paired concurrent blend assembly analogy textbook
  principles synthesis cover revision transfer mapping recover meaning
  transition interaction angle dose-angle directions optimum extrapolate"#;

fn decode(text: &str) -> Result<Value> {
    if text == "-" {
        let mut bytes = Vec::new();
        io::stdin().read_to_end(&mut bytes)?;
        value::parse(&bytes)
    } else {
        value::parse(text.as_bytes())
    }
}

fn write(out: &mut impl Write, answer: &Value, pretty: bool) -> Result<()> {
    if pretty {
        serde_json::to_writer_pretty(&mut *out, answer)?;
    } else {
        serde_json::to_writer(&mut *out, answer)?;
    }
    out.write_all(b"\n")?;
    out.flush()?;
    Ok(())
}

fn run() -> Result<()> {
    let mut args = env::args().skip(1).peekable();
    if args.peek().is_none() {
        println!("{HELP}");
        return Ok(());
    }
    let (mut topic, mut opts, mut flags) = (None, BTreeMap::new(), BTreeSet::new());
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--help" | "-h" => {
                println!("{HELP}");
                return Ok(());
            }
            "--batch" | "--list" | "--brief" | "--pretty" | "--text" => {
                ensure!(flags.insert(arg), "选项重复")
            }
            "--config" | "--root" | "--case" | "--example" | "--rule" | "--formula" | "--input"
            | "--why" | "--nth" | "--verify" => {
                let v = args.next().with_context(|| format!("缺少 {arg} 参数"))?;
                ensure!(opts.insert(arg, v).is_none(), "选项重复");
            }
            a if !a.starts_with('-') => ensure!(topic.replace(arg).is_none(), "主题重复"),
            x => bail!("未知参数 {x}"),
        }
    }
    config::configure(
        opts.remove("--root").map(Into::into),
        opts.remove("--config").map(Into::into),
    )?;
    let solver = Solver::default();
    let mut output = io::BufWriter::new(io::stdout().lock());
    if flags.contains("--batch") {
        ensure!(
            opts.is_empty() && flags.len() == 1 && topic.is_none(),
            "逐行输入须单独使用"
        );
        for (i, line) in io::stdin().lock().split(b'\n').enumerate() {
            let data = line?;
            if data.iter().all(u8::is_ascii_whitespace) {
                continue;
            }
            let reply = value::parse(&data)
                .and_then(|v| solver.call(&v))
                .with_context(|| format!("第 {} 个输入", i + 1))?;
            write(&mut output, &reply, false)?;
        }
        return Ok(());
    }
    let pretty = flags.remove("--pretty");
    let brief = flags.remove("--brief");
    let human = flags.remove("--text");
    let get = |k: &str| opts.get(k).map(String::as_str);
    let why = get("--why");
    let nth = get("--nth").map(str::parse::<usize>).transpose()?;
    let default = if get("--rule").is_some() {
        "library"
    } else if (get("--case").is_some() || human) && why.is_none() {
        "patient"
    } else {
        "application"
    };
    let explicit = topic.is_some();
    let topic = topic.as_deref().unwrap_or(default);
    ensure!(
        !human
            || (!brief
                && !pretty
                && why.is_none()
                && topic == "patient"
                && get("--verify").is_none()
                && !flags.contains("--list")
                && get("--input").is_none()),
        "--text 仅用于病历求解"
    );
    ensure!(nth.is_none() || why.is_some(), "--nth 需指定 --why");
    ensure!(!brief || why.is_none(), "摘要与反查分开");
    ensure!(
        why.is_none() || topic == "application",
        "逐项依据需要指定 application"
    );
    let cases = || config::json("examples.json");
    let n = ["--case", "--example", "--input", "--rule"]
        .iter()
        .filter(|k| get(k).is_some())
        .count();
    ensure!(n <= 1, "请只给一种病历输入");
    if flags.contains("--list") || get("--input").is_some() {
        ensure!(
            opts.len() == usize::from(get("--input").is_some())
                && !(flags.contains("--list") && get("--input").is_some())
                && !brief,
            "输入查询须单独使用"
        );
        if let Some(k) = get("--input") {
            return write(&mut output, cases()?.get(k).context("未知例子")?, pretty);
        }
        return write(&mut output, &display::menu()?, pretty);
    }
    ensure!(
        get("--verify") != Some("-") || get("--case") != Some("-"),
        "证书与原题不能同时从标准输入读取"
    );
    let proof = get("--verify").map(decode).transpose()?;
    let topic = match proof
        .as_ref()
        .and_then(|p| p["format"].as_str())
        .filter(|_| !explicit)
    {
        Some("medical-harness.patient/1") => "patient",
        Some("medical-harness.application/1") => "application",
        Some("application.library/1") => "library",
        _ => topic,
    };
    let case = if let Some(raw) = get("--case") {
        decode(raw)?
    } else if let Some(k) = get("--example") {
        cases()?.get(k).context("未知例子")?.clone()
    } else if let Some(k) = get("--rule") {
        ensure!(topic == "library", "律号仅用于有号单诊");
        solver.library()?.example(k.parse()?)?
    } else if let Some(data) = &proof {
        ensure!(
            matches!(topic, "application" | "library" | "patient"),
            "须同时提供原查询 --case"
        );
        data.get("case").context("缺原题")?.clone()
    } else {
        bail!("请提供病历或证书，使用 --help 查看格式")
    };
    let formula = get("--formula").or_else(|| {
        proof
            .as_ref()
            .and_then(|r| r["formula"].as_str())
            .filter(|_| topic == "library")
    });
    if let Some(proof) = &proof {
        ensure!(!brief && why.is_none(), "核证时不作摘要或反查");
        solver.verify(topic, &case, formula, proof)?;
        let answer = if topic == "application" {
            json!({"核对":"通过","有解读法":proof["feasible"],"相抵读法":proof["inconsistent"]})
        } else {
            json!({"verified":true})
        };
        return write(&mut output, &answer, pretty);
    }
    let full = solver.query(topic, &case, formula)?;
    if human {
        output.write_all(patient::text(&full)?.as_bytes())?;
        output.flush()?;
        return Ok(());
    }
    let result = if brief {
        match topic {
            "patient" => patient::brief(&full)?,
            "application" => display::brief(&full)?,
            "library" => {
                json!({"status":full["result"]["status"],"derived":full["result"]["derived"],"textual":full["result"]["textual"]})
            }
            "near" => json!({"status":full["status"],"current":full["current"],
                "forms":full["forms"].as_array().context("缺方表")?.iter().filter(|r|!r["minimum"].is_null()).map(|r|json!({"name":r["name"],"minimum":r["minimum"],"sets":r["sets"]})).collect::<Vec<_>>()}),
            _ => bail!("该主题直接给出结果，无摘要"),
        }
    } else if let Some(k) = why {
        display::trace(&full, k, nth)?
    } else {
        full
    };
    write(&mut output, &result, pretty)
}

fn main() {
    if let Err(err) = run() {
        if err.chain().any(|e| {
            e.downcast_ref::<io::Error>()
                .is_some_and(|e| e.kind() == io::ErrorKind::BrokenPipe)
        }) {
            return;
        }
        eprintln!("求解失败　{err:#}");
        std::process::exit(1)
    }
}
