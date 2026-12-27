//! 从同一份核对结果排出可阅读的诊次记录。
use super::{brief, reading};
use crate::{scheme, value::*};
use anyhow::Result;
use serde_json::Value;
use std::fmt::Write;

fn words(v: &Value) -> String {
    v.as_array()
        .into_iter()
        .flatten()
        .filter_map(Value::as_str)
        .map(|x| {
            x.strip_prefix('!')
                .map_or_else(|| x.to_string(), |k| format!("明否「{k}」"))
        })
        .collect::<Vec<_>>()
        .join("、")
}
fn count(v: &Value) -> String {
    v.as_str()
        .map(str::to_string)
        .unwrap_or_else(|| v.to_string())
}
fn title(v: &Value) -> &str {
    v.as_str().unwrap_or("未定")
}
fn print_words(text: &mut String, label: &str, v: &Value) -> Result<()> {
    let terms = words(v);
    if !terms.is_empty() {
        writeln!(text, "- {label}　{terms}")?;
    }
    Ok(())
}

fn source_report(text: &mut String, out: &Value, b: &Value) -> Result<()> {
    let mut points = vec![];
    for r in array(&out["reasoning"]["transfer"]["judgments"])? {
        let neg = if r["target"].as_i64().is_some_and(|x| x < 0) {
            reading()?["negative_modes"][string(&r["term"][0])?]
                .as_str()
                .unwrap_or("否定")
        } else {
            ""
        };
        let what = array(&r["term"])?
            .iter()
            .rev()
            .find_map(Value::as_str)
            .unwrap_or("");
        points.push(format!(
            "{}　{neg}{what}（律 {}）",
            string(&r["role"])?,
            r["law"]
        ));
    }
    if let Some(groups) = b["分读"].as_object() {
        for (name, rows) in groups {
            if let Some(items) = rows.as_array() {
                for row in items {
                    points.push(format!(
                        "{}　{}（{name}，{}）",
                        title(&row[1]),
                        title(&row[2]),
                        title(&row[0])
                    ));
                }
            }
        }
    }
    if let Some(groups) = b["分家推导"].as_object() {
        for (topic, r) in groups {
            for (id, a) in obj(&r["fired"])? {
                points.push(format!("{topic}　{}（{id}）", words(a)));
            }
        }
    }
    for row in array(&out["ingredients"]["solutions"]["evidence"]["derivations"])? {
        points.push(format!(
            "{}　{}（{}）",
            title(&row["kind"]),
            title(&row["title"]),
            words(&row["sources"])
        ));
    }
    if !points.is_empty() {
        writeln!(text, "\n## 辨证与治法\n")?;
        for x in points {
            writeln!(text, "- {x}")?;
        }
        print_words(text, "转用条件", &b["转用条件"])?;
        for a in array(&out["reasoning"]["transfer"]["added"])? {
            for rule in obj(&a["basis"])?.values() {
                writeln!(text, "- {}", string(&rule["reading"])?)?;
            }
        }
    }
    Ok(())
}
fn render_versions(text: &mut String, out: &Value) -> Result<()> {
    for (id, r) in obj(&out["plans"]["versions"])? {
        writeln!(
            text,
            "\n## {} · {}（{}）\n",
            title(&r["name"]),
            title(&r["status"]),
            id
        )?;
        for reason in ["sources", "pending", "blocks"] {
            for e in array(&r[reason])? {
                let clause = e["id"]
                    .as_str()
                    .map(str::to_string)
                    .unwrap_or_else(|| format!("律 {}", e["law"]));
                writeln!(
                    text,
                    "- {clause}　{}",
                    if let Some(r) = e["review"]["status"].as_str() {
                        r.to_owned()
                    } else if e["needs"]
                        .as_array()
                        .is_some_and(|a| a.iter().all(Value::is_string))
                    {
                        words(&e["needs"])
                    } else if e["law"].is_number() {
                        format!("律 {}", e["law"])
                    } else {
                        title(&e["via"]).to_owned()
                    }
                )?;
                for k in ["blocks", "uncertain"] {
                    if let Some(groups) = e[k].as_array() {
                        for g in groups {
                            let label = if k == "blocks" { "受阻" } else { "须核" };
                            if g.is_string() {
                                writeln!(text, "  - {label}　{}", title(g))?;
                            } else {
                                writeln!(text, "  - {label}　{}", words(g))?;
                            }
                        }
                    }
                }
                print_words(text, "所指方义", &e["parts"])?;
                print_words(text, "目的", &e["goals"])?;
            }
        }
        let raw = array(&r["reference"]["slots"])?
            .iter()
            .map(|x| title(&x["raw"]))
            .collect::<Vec<_>>();
        writeln!(text, "- 原列　{}", raw.join("　"))?;
        let a = &r["adjustment"];
        if a["supported"] == true {
            if r["changed"] == true {
                for branch in array(&a["branches"])? {
                    if branch["state"] == "matched" {
                        writeln!(
                            text,
                            "- {}　{}",
                            title(&branch["id"]),
                            title(&branch["quote"])
                        )?;
                    }
                }
                print_words(text, "按已给条件改列", &r["ingredients"])?;
            }
            print_words(text, "待核方后条件", &a["pending"])?;
            if let Some(gaps) = a["unresolved"].as_array() {
                for gap in gaps {
                    writeln!(
                        text,
                        "- {}　{}",
                        title(&gap["material"]),
                        title(&gap["reason"])
                    )?;
                }
            }
        }
        print_words(text, "病历排除", &r["review"]["excluded"])?;
        for p in array(&r["review"]["pairs"])? {
            writeln!(
                text,
                "- {}与{}　{}",
                title(&p["left"]),
                title(&p["right"]),
                title(&p["status"])
            )?;
        }
    }
    let undetermined = array(&out["plans"]["unlocated"])?;
    if !undetermined.is_empty() {
        let names: Set = undetermined
            .iter()
            .map(|r| title(&r["name"]).to_string())
            .collect();
        writeln!(
            text,
            "\n方文所指尚未定　{}",
            names.into_iter().collect::<Vec<_>>().join("、")
        )?;
    }
    let combo = &out["plans"]["combination"];
    if let Some(answer) = combo.get("answer") {
        writeln!(text, "\n## 合方\n\n{}\n", title(&combo["assumption"]))?;
        writeln!(
            text,
            "- 方义合取　{}",
            title(&answer["selection"]["status"])
        )?;
        for col in array(&answer["choices"])? {
            let phrase = match col["blend"]["status"].as_str() {
                Some("solved") => "所给共用位保比相容",
                Some("conflict") => "原量比冲突",
                _ => "共用位尚缺量、制法或单位",
            };
            let members = obj(&col["members"])?
                .keys()
                .cloned()
                .collect::<Vec<_>>()
                .join("、");
            writeln!(
                text,
                "- {}　{phrase}\n  - 所涉药位　{members}",
                words(&col["selected"])
            )?;
        }
        for row in array(&answer["cycles"])? {
            writeln!(
                text,
                "- {}　共用量闭路乘积为 {}",
                words(&row["block"]),
                title(&row["witness"]["blend"]["product"])
            )?;
        }
    }
    Ok(())
}

fn components(text: &mut String, out: &Value, b: &Value) -> Result<()> {
    let data = &out["ingredients"]["solutions"];
    if data.get("exact").is_some() {
        writeln!(text, "\n## 从要求反求药组\n")?;
        for (goal, basket) in obj(&data["admissible"])? {
            let name = data["evidence"]["derivations"]
                .as_array()
                .and_then(|a| a.iter().find(|x| x["id"] == *goal))
                .and_then(|x| x["title"].as_str())
                .unwrap_or(goal);
            writeln!(text, "- {name}　{} 个药物或部位候选", obj(basket)?.len())?;
        }
        for (key, display) in [("exact", "原有依据"), ("relaxed", "近性试组")] {
            let f = &data[key]["answer"]["common"];
            if f.is_null() {
                continue;
            }
            if f["root"] == 0 {
                writeln!(text, "- {display}　没有同时满足全部要求的药组")?;
                continue;
            }
            writeln!(
                text,
                "- {display}　共 {} 组，按包含极小者 {} 组，最少 {} 味",
                count(&f["all_count"]),
                count(&f["count"]),
                count(&f["size"])
            )?;
            let cap = number(&reading()?["display"]["groups"])?;
            if let Some(rows) = f["minimal"].as_array().filter(|rows| rows.len() <= cap) {
                for r in rows {
                    writeln!(text, "  - {}", words(r))?;
                }
            } else {
                writeln!(text, "  - 一组最短解　{}", words(&f["one"]))?;
            }
            if !obj(&data[key]["support"])?.is_empty() {
                writeln!(text, "\n一组解的逐味依据\n")?;
            }
            for (name, p) in obj(&data[key]["support"])? {
                let mut claims = vec![];
                for (goal, refs) in obj(&p["covers"])? {
                    let basis = words(refs);
                    claims.push(if basis.is_empty() {
                        format!("{goal}（待证）")
                    } else {
                        format!("{goal}（{basis}）")
                    });
                }
                writeln!(text, "- {name}　{}", claims.join("，"))?;
            }
        }
        for (g, tests) in obj(&data["evidence"]["conditions_pending"])? {
            for (k, r) in obj(tests)? {
                writeln!(
                    text,
                    "- {g}　{}须{}（{k}）",
                    title(&r["subject"]),
                    words(&r["conditions"])
                )?;
            }
        }
        for (goal, items) in obj(&data["excluded"])? {
            let n = number(&reading()?["display"]["examples"])?;
            for (name, reasons) in obj(items)?.iter().take(n) {
                for r in array(reasons)? {
                    let Some(note) = r["reason"].as_str() else {
                        continue;
                    };
                    writeln!(
                        text,
                        "- {goal}排除{name}　{note} {}",
                        r["ref"].as_str().unwrap_or_default()
                    )?;
                }
            }
        }
        print_words(text, "未据以选药的项", &data["evidence"]["unlinked"])?;
        writeln!(text, "- 尚缺　{}", words(&data["open"]))?;
    }
    if let Some(r) = b.get("指定药组") {
        writeln!(
            text,
            "\n所查药组　{}（{}）",
            words(&r["chosen"]),
            if r["accepted"] == true {
                "满足"
            } else {
                "不满足"
            }
        )?;
    }
    if let Some(c) = b.get("补证比较") {
        writeln!(text, "\n## 追加给证\n")?;
        for (k, r) in obj(&c["各支"])? {
            writeln!(
                text,
                "- {k}　{} 组，最少 {} 位",
                count(&r["all_count"]),
                count(&r["size"])
            )?;
        }
        writeln!(text, "- 各支共用　{} 组", count(&c["共用"]["all_count"]))?;
        print_words(text, "共用的一组", &c["共用"]["one"])?;
    }
    if let Some(p) = b.get("审方") {
        writeln!(text, "\n## 审方\n\n{}", title(&p["status"]))?;
        print_words(text, "所列", &p["members"])?;
        print_words(text, "尚未覆盖", &p["unmet"])?;
        for row in array(&p["conflicts"])? {
            writeln!(text, "- 触及排除　{}", words(row))?;
        }
        if let Some(one) = p["改列"].get("one") {
            print_words(text, "试加", &one["added"])?;
            print_words(text, "试去", &one["removed"])?;
            print_words(text, "改后", &one["members"])?;
        }
    }
    Ok(())
}

pub fn text(out: &Value) -> Result<String> {
    let b = brief(out)?;
    let mut page = if out["phase"] == out["status"] {
        format!("# {}\n\n", title(&out["phase"]))
    } else {
        format!("# {}　{}\n\n", title(&out["phase"]), title(&out["status"]))
    };
    if let Some(first) = out["record"].get("prior") {
        print_words(&mut page, "初诊已知", &first["facts"])?;
        print_words(&mut page, "本次复察", &out["record"]["current"]["facts"])?;
    } else {
        print_words(&mut page, "本次给证", &out["record"]["facts"])?;
    }
    if let Some(ex) = out["record"]["excluded"]
        .as_array()
        .filter(|a| !a.is_empty())
    {
        writeln!(page, "- 未纳入本次推断　{} 条记录", ex.len())?;
    }
    if let Some(r) = out.get("transition") {
        writeln!(page, "\n## 复察与后续\n")?;
        for (k, label) in [
            ("supported", "原记录可推出"),
            ("robust", "全部相容补值均支持"),
            ("possible", "至少一种补值可取"),
        ] {
            print_words(&mut page, label, &r["result"][k])?;
        }
        let possible = strings(&r["result"]["possible"])?;
        let robust = strings(&r["result"]["robust"])?;
        if possible != robust {
            let mut pending = Set::new();
            for rule in array(&r["result"]["rules"])? {
                if !strings(&rule["rule"]["gives"])?
                    .is_disjoint(&possible.difference(&robust).cloned().collect())
                {
                    pending.extend(strings(&rule["missing"])?);
                }
            }
            if !pending.is_empty() {
                writeln!(
                    page,
                    "- 影响后续选择的未决项　{}",
                    pending.into_iter().collect::<Vec<_>>().join("、")
                )?;
            }
        }
        for v in array(&out["application"]["feasible"])? {
            let qa = &out["application"]["readings"][string(v)?];
            let view = &qa["views"][string(&scheme::data()?["joint"])?];
            let titles = list(&view["common"])?
                .iter()
                .map(|&k| title(&qa["scheme"]["plans"][k]["title"]))
                .collect::<Vec<_>>();
            if !titles.is_empty() {
                writeln!(page, "- {}　{}", string(v)?, titles.join("、"))?;
            }
        }
        return Ok(page);
    }
    if out.get("reasoning").is_none() {
        print_words(&mut page, "正反相抵", &out["conflicts"])?;
        if let Some(readings) = out["application"]["readings"].as_object() {
            for (name, v) in readings {
                print_words(
                    &mut page,
                    name,
                    &v["views"][string(&scheme::data()?["joint"])?]["conflict"]["core"],
                )?;
            }
        }
        return Ok(page);
    }
    source_report(&mut page, out, &b)?;
    render_versions(&mut page, out)?;
    components(&mut page, out, &b)?;
    if let Some(add) = b["补核原方证"].as_array() {
        writeln!(page, "\n## 尚缺的原方证\n")?;
        for r in add {
            writeln!(
                page,
                "- {}（{}）　{}",
                title(&r["方"]),
                title(&r["分项"]),
                words(&r["未给"])
            )?;
        }
    }
    if let Some(anchors) = b["近案加减"]["候选"].as_array() {
        writeln!(page, "\n## 近案\n\n{}\n", title(&b["近案加减"]["前提"]))?;
        for r in anchors {
            writeln!(
                page,
                "- {}（第 {} 题）　{}",
                title(&r["formula"]),
                r["id"],
                title(&r["status"])
            )?;
            print_words(&mut page, "待核原有条件", &r["missing"])?;
            print_words(&mut page, "改列示例", &r["改列"]["one"]["members"])?;
        }
    }
    if let Some(z) = b.get("近案保性味") {
        writeln!(page, "\n## 近案的性味\n\n{}\n", title(&z["前提"]))?;
        for v in ["各案已用", "任一案已用", "按本草选"] {
            writeln!(page, "- {v}　极小组 {} 个", count(&z[v]["count"]))?;
            print_words(&mut page, "其中一组", &z[v]["one"])?;
        }
    }
    if let Some(x) = b.get("方向对照") {
        writeln!(page, "\n## 方向对照\n\n{}", title(&x["假设"]))?;
        if let Some(a) = x["最接近所估方向"]["degrees"].as_f64() {
            writeln!(page, "- 估计方向与最接近药组的夹角　{a:.2}°")?;
            print_words(&mut page, "一组见证", &x["最接近所估方向"]["witness"])?;
        } else {
            writeln!(page, "- {}", title(&x["判定"]))?;
        }
    }
    Ok(page)
}
