//! 将各读法的方证、禁例、加减和复察依据接回指定制本及候选药列。
use crate::{
    config, materia, scheme,
    value::{array, obj, string},
    versions::Versions,
};
use anyhow::{Context, Result, ensure};
use serde_json::{Map, Value, json};
use std::borrow::Cow;
use std::collections::BTreeSet;

fn status<'a>(view: &'a Value, k: &str) -> Result<&'a str> {
    string(&view["answers"][k]["status"]).with_context(|| format!("未列判断 {k}"))
}

struct Reading<'a> {
    name: &'a str,
    base: &'a Value,
    current: &'a Value,
    program: Cow<'a, Value>,
}

impl<'a> Reading<'a> {
    fn new(name: &'a str, family: &'a Value, rules: &Value) -> Result<Self> {
        let joint = string(&rules["joint"])?;
        let current = family["views"].get(joint).context("缺联合判断")?;
        let stub = &family["scheme"];
        // 复察时按原读法重建初诊条件。后见的反应只进入本次决定。
        let (base, program) = if let Some(first) = family.get("as_of_first") {
            let options = obj(&stub["options"])?.keys().cloned().collect();
            (
                first,
                Cow::Owned(scheme::build(string(&rules["first"])?, &options, joint)?),
            )
        } else {
            (current, Cow::Borrowed(stub))
        };
        Ok(Self {
            name,
            base,
            current,
            program,
        })
    }

    fn roles(&self, key: &str, rules: &Value) -> Result<Value> {
        let Some(method) = rules["methods"].get(key) else {
            return Ok(json!([]));
        };
        let mut yes: BTreeSet<_> = obj(&self.base["proof"])?.keys().cloned().collect();
        for (prior, term) in obj(&rules["forwarding"])? {
            if yes.contains(prior) {
                yes.insert(string(term)?.to_owned());
            }
        }
        let no = yes
            .iter()
            .filter_map(|s| s.strip_prefix('!').map(str::to_owned))
            .collect();
        materia::candidates(string(method)?, &yes, &no)
    }

    fn indication(&self, key: &str, exact: bool, rules: &Value) -> Result<Value> {
        let Some(plan) = self.program["plans"].get(key) else {
            return Ok(json!({"status":"不在本次决定域"}));
        };
        let view = self.base;
        if view["status"] == "相抵" {
            return Ok(json!({"status":"相抵"}));
        }
        let proof = obj(&view["proof"])?;
        let trigger = string(&plan["positive"])?;
        let mut screening = Map::new();
        for x in array(&plan["blocks"])? {
            let k = string(x)?;
            screening.insert(k.to_owned(), json!(status(view, k)?));
        }
        let verdict = if !exact {
            "与指定制本不符，原方依据不能直接转用"
        } else if !proof.contains_key(trigger) {
            if status(view, trigger)? == "排除" {
                "本条已排除"
            } else {
                "未取得完整指征"
            }
        } else if view["blocked"].get(key).is_some() {
            "有正据且触及禁令或例外"
        } else if !array(&view["common"])?.iter().any(|x| x == key) {
            "有正据，仍有受阻补全"
        } else {
            "全部解释均通过列明条件"
        };
        let mut report = json!({"status":verdict,"reason":trigger,"screening":screening,
            "roles_on_original":self.roles(key,rules)?});
        if let Some(change) = rules["changes"].get(key)
            && proof.contains_key(string(&change["trigger"])?)
        {
            let mut changes = Map::new();
            for (k, part) in obj(&self.program["rules"])? {
                if part["kind"] == change["group"] {
                    changes.insert(k.clone(), json!(status(view, k)?));
                }
            }
            report["changes"] = Value::Object(changes);
            let intact = status(view, string(&change["intact"])?)?;
            report["unaltered"] = json!(intact);
            if exact && intact != "必然" {
                let field = if intact == "排除" {
                    "excluded"
                } else {
                    "pending"
                };
                report["status"] = json!(string(&change[field])?);
            }
        }
        Ok(report)
    }

    fn gate(&self, key: &str, exact: bool, rules: &Value) -> Result<Value> {
        let mut report = self.indication(key, exact, rules)?;
        let current = self.current;
        if let Some(after) = rules["after"].get(key)
            && current["proof"].get(string(&after["trigger"])?).is_some()
        {
            let mut tests = Map::new();
            for k in array(&after["tests"])? {
                let k = string(k)?;
                tests.insert(k.to_owned(), json!(status(current, k)?));
            }
            report["prior_status"] = report["status"].clone();
            report[string(&after["field"])?] = Value::Object(tests);
            if exact {
                let common = array(&current["common"])?;
                let verdict = obj(&after["decision"])?
                    .iter()
                    .find(|(k, _)| common.iter().any(|x| x == k.as_str()))
                    .map(|(_, value)| value)
                    .unwrap_or(&after["otherwise"]);
                report["status"] = json!(string(verdict)?);
            }
        }
        Ok(report)
    }
}

pub fn attach(out: &Value, active: &BTreeSet<String>) -> Result<Value> {
    let rules = scheme::data()?;
    let mut relevant = active.clone();
    let requests = out["case"].get("review").map(obj).transpose()?;
    if let Some(requests) = requests {
        relevant.extend(requests.keys().cloned());
    }
    ensure!(
        relevant.iter().all(|k| rules["versions"].get(k).is_some()),
        "须按已登记的制本号审查"
    );
    let mut result = json!({"versions":{},"limits":rules["limits"]});
    if relevant.is_empty() {
        return Ok(result);
    }
    let readings = obj(&out["readings"])?
        .iter()
        .map(|(name, family)| Reading::new(name, family, rules))
        .collect::<Result<Vec<_>>>()?;
    let versions = Versions::load(config::root())?;
    let policy = config::json("versions.rules.json")?;
    for key in relevant {
        let [book, line, title] = array(&rules["versions"][&key])?.as_slice() else {
            anyhow::bail!("制本书名、行号或标题缺失 {key}");
        };
        let book = string(book)?;
        let line = usize::try_from(line.as_u64().context("制本行号")?)?;
        let v = versions.get(book, line)?;
        ensure!(v["name"] == *title, "制本位置变化 {key}");
        let proposal = requests
            .and_then(|x| x.get(&key))
            .unwrap_or(&v["candidate"]);
        let review = versions.review(book, line, proposal, &BTreeSet::new())?;
        let exact = review["matches"].as_bool().context("缺制本比对结果")?;
        let names = array(&proposal["slots"])?
            .iter()
            .filter(|s| s["role"] != policy["removed"])
            .map(|s| {
                string(&s["material"])
                    .map(str::to_owned)
                    .context("候选药物缺名")
            })
            .collect::<Result<Vec<_>>>()?;
        let mut gates = Map::new();
        for r in &readings {
            gates.insert(r.name.to_owned(), r.gate(&key, exact, rules)?);
        }
        let post = array(&v["post"])?
            .iter()
            .map(|part| {
                Value::Object(
                    [
                        "id",
                        "quote",
                        "mode",
                        "object",
                        "relation",
                        "conditions",
                        "exceptions",
                        "time",
                    ]
                    .into_iter()
                    .map(|k| (k.to_owned(), part[k].clone()))
                    .collect(),
                )
            })
            .collect::<Vec<_>>();
        let mut source = Map::new();
        for l in array(&v["locations"])? {
            let k = string(l)?;
            source.insert(k.to_owned(), v["sources"][k]["text"].clone());
        }
        result["versions"][&key] = json!({"id":v["id"],"book":book,"line":line,"title":title,
            "gates":gates,"slots":v["slots"],"post":post,"source":source,"reference":v["reference"],
            "same_name":v["same_name"],"matches":exact,"differences":review["differences"],
            "candidate":proposal,"ratios":review["ratios"],"repeated":review["repeated"],
            "flagged":materia::screening(&names)?,"gaps":review["gaps"],"untested":review["unchecked"]});
    }
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn changed_candidate_and_screening() -> Result<()> {
        let mut packet = json!({"case":{},"readings":{}});
        let key = "SH195";
        let initial = attach(&packet, &BTreeSet::from([key.to_owned()]))?;
        assert_eq!(initial["versions"][key]["matches"], true);
        let mut candidate = initial["versions"][key]["candidate"].clone();
        candidate["slots"][0]["material"] = json!("甘遂");
        packet["case"]["review"][key] = candidate;
        let result = attach(&packet, &BTreeSet::new())?;
        let trial = &result["versions"][key];
        assert_eq!(trial["matches"], false);
        assert_eq!(trial["differences"][0]["field"], "material");
        assert!(!array(&trial["flagged"])?.is_empty());
        packet["case"]["review"][key]["slots"][0]["material"] = Value::Null;
        assert!(attach(&packet, &BTreeSet::new()).is_err());
        assert!(attach(&json!({"case":{"review":{"X":{}}}}), &BTreeSet::new()).is_err());
        Ok(())
    }

    #[test]
    fn later_decision_keeps_first_verdict() -> Result<()> {
        let config = json!({
            "joint":"joint","methods":{},
            "changes":{"V":{"trigger":"A","intact":"B","group":"C","pending":"p","excluded":"e"}},
            "after":{"V":{"trigger":"D","field":"next","tests":["T"],"decision":{"T":"yes"},"otherwise":"unknown"}}
        });
        let base = json!({"proof":{"A":[]},"answers":{"B":{"status":"未定"},"C":{"status":"必然"}},"common":["V"]});
        let current = json!({"proof":{"D":[]},"answers":{"T":{"status":"必然"}},"common":["T"]});
        let program =
            json!({"plans":{"V":{"positive":"A","blocks":[]}},"rules":{"C":{"kind":"C"}}});
        let r = Reading {
            name: "test",
            base: &base,
            current: &current,
            program: Cow::Owned(program),
        };
        let report = r.gate("V", true, &config)?;
        assert_eq!(report["prior_status"], "p");
        assert_eq!(report["changes"]["C"], "必然");
        assert_eq!(report["next"]["T"], "必然");
        assert_eq!(report["status"], "yes");
        let altered = r.gate("V", false, &config)?;
        assert_eq!(altered["prior_status"], altered["status"]);
        assert_eq!(altered["next"], report["next"]);
        Ok(())
    }
}
