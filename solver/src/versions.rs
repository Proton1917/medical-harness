//! 从三书原分项和有号律重建制本。方名、制本、方后条件和本次实施分开读取。
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

#[path = "versions/catalog.rs"]
mod catalog;
#[path = "versions/review.rs"]
mod review;

type Rows = Arc<Vec<Value>>;
static CACHE: Mutex<Option<(PathBuf, Rows)>> = Mutex::new(None);

#[derive(Clone)]
pub struct Versions {
    rows: Rows,
    rules: &'static Value,
}

fn list(v: &Value) -> &[Value] {
    v.as_array().map(Vec::as_slice).unwrap_or_default()
}
fn text(v: &Value) -> &str {
    v.as_str().unwrap_or_default()
}
fn fields(v: &Value, keys: &[&str]) -> Value {
    Value::Object(keys.iter().map(|k| (k.to_string(), v[k].clone())).collect())
}
fn candidate(v: &Value) -> Value {
    let slots: Vec<_> = list(&v["slots"])
        .iter()
        .map(|x| {
            fields(
                x,
                &[
                    "position",
                    "material",
                    "role",
                    "quantity",
                    "proportions",
                    "process",
                    "subsidiary",
                ],
            )
        })
        .collect();
    let post: Vec<_> = list(&v["post"])
        .iter()
        .map(|x| {
            fields(
                x,
                &[
                    "id", "subject", "relation", "object", "mode", "when", "unless", "timing",
                    "args",
                ],
            )
        })
        .collect();
    json!({"slots":slots,"post":post})
}

impl Versions {
    /// 同一根目录的多次查询共享进程内目录，返回值与缓存相互独立。
    pub fn load(root: &Path) -> Result<Self> {
        let root = root.canonicalize()?;
        let rules = crate::config::json("versions.rules.json")?;
        let mut cache = CACHE
            .lock()
            .map_err(|_| anyhow::anyhow!("制本缓存不可用"))?;
        if let Some((path, rows)) = cache.as_ref()
            && path == &root
        {
            return Ok(Self {
                rows: rows.clone(),
                rules,
            });
        }
        let rows = Arc::new(catalog::build(&root, rules)?);
        *cache = Some((root, rows.clone()));
        Ok(Self { rows, rules })
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = &Value> {
        self.rows.iter()
    }

    fn row(&self, book: &str, line: usize) -> Result<&Value> {
        self.iter()
            .find(|v| v["book"] == book && v["line"] == line)
            .with_context(|| format!("未找到药列 {book} {line}"))
    }

    fn at(&self, key: &Value) -> Result<&Value> {
        self.row(
            key["book"].as_str().context("回指分书")?,
            key["line"].as_u64().context("回指行号")? as usize,
        )
    }

    pub fn get(&self, book: &str, line: usize) -> Result<Value> {
        let mut row = self.row(book, line)?.clone();
        row["candidate"] = candidate(&row);
        let spec = &self.rules["reference"];
        if spec["origin"]["book"] == book && spec["origin"]["line"] == line {
            let target = self.at(&spec["target"])?;
            let mut r = fields(
                spec,
                &[
                    "source",
                    "assumption",
                    "target",
                    "methods",
                    "stop",
                    "repeat",
                ],
            );
            r["text"] = target["sources"][text(&spec["passage"])]["text"].clone();
            ensure!(r["text"].is_string(), "未找到回指原段");
            row["reference"] = r;
        }
        Ok(row)
    }

    pub fn review(
        &self,
        book: &str,
        line: usize,
        candidate: &Value,
        facts: &BTreeSet<i64>,
    ) -> Result<Value> {
        review::check(self.row(book, line)?, candidate, facts, self.rules)
    }

    fn matches(v: &Value, q: &Value) -> bool {
        let key = &v["sources"][text(&v["locations"][0])];
        if q.get("id").is_some_and(|id| v["id"] != *id)
            || q.get("book").is_some_and(|book| v["book"] != *book)
            || q.get("line").is_some_and(|line| {
                !list(&v["locations"])
                    .iter()
                    .any(|k| v["sources"][text(k)]["line"] == *line)
            })
            || q.get("name").is_some_and(|n| {
                ![&v["name"], &v["title"], &key["text"]]
                    .iter()
                    .any(|s| text(s).contains(text(n)))
            })
            || q.get("drug").is_some_and(|drug| {
                !list(&v["slots"]).iter().any(|x| {
                    text(&x["raw"]).contains(text(drug))
                        || text(&x["material"]).contains(text(drug))
                })
            })
        {
            return false;
        }
        if let Some(s) = q.get("source") {
            return [
                "conditions",
                "heading",
                "ingredients",
                "post",
                "context",
                "adjacent",
                "nearby",
            ]
            .iter()
            .any(|k| {
                list(&v[k])
                    .iter()
                    .any(|a| a["id"] == *s || a["source"] == *s)
            });
        }
        true
    }

    /// 无操作名时按所给字段区分检索、单方、审查与回指。
    pub fn query(&self, request: &Value) -> Result<Value> {
        let obj = request.as_object().context("制本查询须为对象")?;
        let q = request;
        let op = if let Some(op) = q.get("op") {
            op.as_str().context("操作名须为字符串")?
        } else if obj.contains_key("reference") || obj.contains_key("volumes") {
            "reference"
        } else if obj.contains_key("candidate") {
            "review"
        } else if obj.contains_key("line") || obj.contains_key("id") {
            "get"
        } else {
            "search"
        };
        ensure!(
            matches!(op, "reference" | "review" | "get" | "search"),
            "未知制本操作 {op}"
        );
        for k in obj.keys() {
            let allowed = match k.as_str() {
                "op" => true,
                "book" | "line" | "id" | "name" | "drug" | "source" => op != "reference",
                "same_review" | "same_sweat" | "warm" | "reference" | "volumes" => {
                    op == "reference"
                }
                "facts" => matches!(op, "reference" | "review"),
                "candidate" => op == "review",
                "detail" => matches!(op, "search" | "get"),
                _ => false,
            };
            ensure!(allowed, "{op} 不接受字段 {k}");
        }
        let facts: BTreeSet<i64> = match q.get("facts") {
            None => BTreeSet::new(),
            Some(f) => serde_json::from_value(f.clone()).context("facts 须为有号原子号列表")?,
        };
        if op == "reference" {
            return review::reference(self, q, &facts);
        }
        for k in ["name", "drug", "source", "book"] {
            if let Some(x) = q.get(k) {
                ensure!(!text(x).is_empty(), "{k} 须为非空字符串");
            }
        }
        if let Some(b) = q.get("book") {
            ensure!(self.rules["books"].get(text(b)).is_some(), "未收录该分书");
        }
        if let Some(l) = q.get("line") {
            ensure!(
                l.as_u64().is_some_and(|n| n > 0) && obj.contains_key("book"),
                "行号须为正整数并指定分书"
            );
        }
        if let Some(id) = q.get("id") {
            ensure!(id.as_u64().is_some(), "制本原号须为非负整数");
        }
        let detail = q
            .get("detail")
            .map(|b| b.as_bool().context("detail 须为布尔值"))
            .transpose()?
            .unwrap_or(false);
        let hits: Vec<_> = self.iter().filter(|v| Self::matches(v, q)).collect();
        let address = |v: &Value| v["line"].as_u64().map(|x| x as usize).context("无药列行号");
        if op == "search" {
            return hits
                .into_iter()
                .map(|v| {
                    if detail {
                        return self.get(text(&v["book"]), address(v)?);
                    }
                    let e = &v["sources"][text(&v["locations"][0])];
                    let mut r = fields(
                        v,
                        &["book", "line", "name", "title", "id", "evidence", "gaps"],
                    );
                    r["chapter"] = e["chapter"].clone();
                    r["clause"] = e["clause"].clone();
                    r["slots"] = json!(list(&v["slots"]).len());
                    r["post"] = json!(list(&v["post"]).len());
                    Ok(r)
                })
                .collect::<Result<Vec<_>>>()
                .map(Value::Array);
        }
        ensure!(hits.len() == 1, "命中 {} 处，请定位一处制本", hits.len());
        let v = hits[0];
        if op == "review" {
            self.review(text(&v["book"]), address(v)?, &q["candidate"], &facts)
        } else {
            self.get(text(&v["book"]), address(v)?)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn table() -> Result<Versions> {
        let root = Path::new(option_env!("CARGO_MANIFEST_DIR").unwrap_or("solver"))
            .parent()
            .unwrap();
        Versions::load(root)
    }

    #[test]
    fn catalogue_and_original_candidates() -> Result<()> {
        let versions = table()?;
        let mut counts = [0; 6];
        for (i, v) in versions.iter().enumerate() {
            assert_eq!(v["id"], i);
            let slots = list(&v["slots"]);
            counts[0] += 1;
            counts[1] += slots.len();
            counts[2] += slots.iter().filter(|x| x["quantity"].is_null()).count();
            counts[3] += slots
                .iter()
                .map(|x| list(&x["process"]).len())
                .sum::<usize>();
            counts[4] += list(&v["post"]).len();
            counts[5] += list(&v["post"])
                .iter()
                .filter(|x| !list(&x["laws"]).is_empty())
                .count();
            let book = text(&v["book"]);
            let line = v["line"].as_u64().unwrap() as usize;
            let mut original = versions.get(book, line)?["candidate"].take();
            let check = versions.review(book, line, &original, &BTreeSet::new())?;
            assert_eq!(check["matches"], true);
            original["slots"].as_array_mut().unwrap().pop();
            assert_eq!(
                versions.review(book, line, &original, &BTreeSet::new())?["matches"],
                false
            );
        }
        assert_eq!(counts, [524, 2751, 135, 817, 3691, 3685]);
        Ok(())
    }

    #[test]
    fn edition_and_dose() -> Result<()> {
        let versions = table()?;
        let a = versions.query(&json!({"id":2}))?;
        let b = versions.query(&json!({"book":"WB","line":101}))?;
        assert_eq!(a["name"], b["name"]);
        assert_eq!(a["ratios"][0]["ratios"][1], "1");
        assert_eq!(b["ratios"][0]["ratios"][1], "1/2");
        assert_eq!(
            list(&versions.query(&json!({"name":"桂枝汤","book":"WB","drug":"芍藥"}))?).len(),
            1
        );
        assert_eq!(
            versions.query(&json!({"source":"SH05B.4@14"}))?[0]["line"],
            195
        );
        let mut candidate = a["candidate"].clone();
        candidate["slots"][0]["quantity"]["terms"][0]["numerator"] = json!(6);
        let trial = versions.query(
            &json!({"book":"SH","line":195,"candidate":candidate,"facts":[721,35154,35155]}),
        )?;
        assert_eq!(trial["matches"], false);
        assert_eq!(trial["differences"][0]["field"], "quantity");
        assert_eq!(trial["ratios"]["candidate"][0]["ratios"][1], "1/2");
        let stop = |t: &Value| {
            list(&t["reference_checks"]["post"])
                .iter()
                .any(|r| r["law"] == 24506 && r["status"] == "前件齐")
        };
        assert!(stop(&trial));
        for drop in [721, 35154, 35155] {
            let mut facts = BTreeSet::from([721, 35154, 35155]);
            facts.remove(&drop);
            assert!(!stop(&versions.review("SH", 195, &candidate, &facts)?));
            facts.insert(-drop);
            assert!(!stop(&versions.review("SH", 195, &candidate, &facts)?));
        }
        assert!(
            versions
                .review("SH", 195, &candidate, &BTreeSet::from([721, -721]))
                .is_err()
        );
        assert_eq!(versions.get("SH", 195)?["candidate"], a["candidate"]);
        Ok(())
    }

    #[test]
    fn variant_and_shared_proportion() -> Result<()> {
        let v = table()?;
        let variant = v.query(&json!({"id":223}))?;
        let slot = &variant["slots"][1];
        assert_eq!(slot["material"], "桂枝");
        assert_eq!(slot["quantity"]["terms"][0]["numerator"], 2);
        let law = |key: &str| {
            list(&variant["ingredients"])
                .iter()
                .find(|x| x["id"] == key)
                .unwrap()["laws"]
                .clone()
        };
        assert_eq!(law("JG12B.8@5"), json!([]));
        assert_eq!(law("JG12B.8@7")[0]["id"], 31956);
        let topical = v.get("JG", 1748)?;
        let root = &topical["slots"][0];
        assert_eq!(root["quantity"]["terms"][0]["unit"], "枚");
        assert_eq!(root["proportions"], json!(["equal_parts"]));
        Ok(())
    }

    #[test]
    fn same_name_and_scope() -> Result<()> {
        let v = table()?;
        let a = v.get("JG", 2086)?;
        let b = v.get("JG", 2700)?;
        assert_eq!(a["candidate"]["slots"], b["candidate"]["slots"]);
        assert_ne!(a["post"], b["post"]);
        assert_eq!(
            v.get("WB", 411)?["slots"][34]["subsidiary"][0]["args"]["material"],
            "高米醋"
        );
        assert_eq!(
            v.get("WB", 1490)?["slots"][10]["subsidiary"][0]["args"]["material"],
            "九制洋参"
        );
        assert_eq!(
            v.get("JG", 2073)?["slots"][0]["process"][3],
            json!(["negative", "㕮咀"])
        );
        let mut trial = json!({"reference":["14","6","2"],"warm":true,"same_review":true,"facts":[35154,-35158,49685,49975]});
        let result = v.query(&trial)?;
        assert_eq!(result["repeat_conflict"], true);
        assert_eq!(result["proportional"], true);
        assert_eq!(result["same_values"], false);
        trial["reference"] = json!([8, 3, 1]);
        trial["same_review"] = json!(false);
        assert_eq!(v.query(&trial)?["repeat_conflict"], false);
        assert_eq!(v.query(&trial)?["proportional"], false);
        trial["same_sweat"] = json!(true);
        trial["facts"] = json!([721, -35158]);
        assert!(v.query(&trial)?["repeat_conflict"].is_null());
        Ok(())
    }
}
