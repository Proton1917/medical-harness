//! 有号项与严格的 JSON 输入。对象的键不能重复，数字和布尔量分别处理。
use anyhow::{Context, Result, ensure};
use serde::{
    Deserialize, Deserializer,
    de::{self, MapAccess, SeqAccess, Visitor},
};
use serde_json::{Map, Value};
use std::{collections::BTreeSet, fmt};

pub type Set = BTreeSet<String>;
pub type Object = Map<String, Value>;

pub fn atom(t: &str) -> &str {
    t.strip_prefix('!').unwrap_or(t)
}
pub fn opposite(t: &str) -> String {
    t.strip_prefix('!')
        .map_or_else(|| format!("!{t}"), String::from)
}
pub fn string(v: &Value) -> Result<&str> {
    v.as_str()
        .filter(|s| !s.is_empty())
        .context("须为非空字符串")
}
pub fn obj(v: &Value) -> Result<&Object> {
    v.as_object().context("须为对象")
}
pub fn array(v: &Value) -> Result<&Vec<Value>> {
    v.as_array().context("须为数组")
}
pub fn number(v: &Value) -> Result<usize> {
    Ok(usize::deserialize(v)?)
}
pub fn list(v: &Value) -> Result<Vec<&str>> {
    array(v)?.iter().map(string).collect()
}
pub fn strings(v: &Value) -> Result<Set> {
    let s: Set = list(v)?.into_iter().map(String::from).collect();
    ensure!(s.len() == array(v)?.len(), "项重复");
    Ok(s)
}
pub fn optional(v: &Value, key: &str) -> Result<Set> {
    v.get(key)
        .map(strings)
        .transpose()
        .map(Option::unwrap_or_default)
}
pub fn flag(v: &Value, key: &str) -> Result<bool> {
    match v.get(key) {
        Some(x) => x.as_bool().context("须为布尔值"),
        None => Ok(false),
    }
}

struct Strict(Value);
struct Read;
impl<'de> Visitor<'de> for Read {
    type Value = Strict;
    fn expecting(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "JSON 值")
    }
    fn visit_bool<E>(self, v: bool) -> Result<Strict, E> {
        Ok(Strict(v.into()))
    }
    fn visit_i64<E>(self, v: i64) -> Result<Strict, E> {
        Ok(Strict(v.into()))
    }
    fn visit_u64<E>(self, v: u64) -> Result<Strict, E> {
        Ok(Strict(v.into()))
    }
    fn visit_f64<E: de::Error>(self, v: f64) -> Result<Strict, E> {
        ensure_finite::<E>(v).map(Strict)
    }
    fn visit_str<E>(self, v: &str) -> Result<Strict, E> {
        Ok(Strict(v.into()))
    }
    fn visit_unit<E>(self) -> Result<Strict, E> {
        Ok(Strict(Value::Null))
    }
    fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<Strict, A::Error> {
        let mut values = vec![];
        while let Some(Strict(t)) = seq.next_element()? {
            values.push(t);
        }
        Ok(Strict(Value::Array(values)))
    }
    fn visit_map<A: MapAccess<'de>>(self, mut items: A) -> Result<Strict, A::Error> {
        let mut values = Object::new();
        while let Some((k, Strict(t))) = items.next_entry::<String, Strict>()? {
            if values.contains_key(&k) {
                return Err(de::Error::custom(format!("字段重复 {k}")));
            }
            values.insert(k, t);
        }
        Ok(Strict(Value::Object(values)))
    }
}
fn ensure_finite<E: de::Error>(v: f64) -> Result<Value, E> {
    serde_json::Number::from_f64(v)
        .map(Value::Number)
        .ok_or_else(|| de::Error::custom("数值超出范围"))
}
impl<'de> Deserialize<'de> for Strict {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Strict, D::Error> {
        d.deserialize_any(Read)
    }
}
pub fn parse(src: &[u8]) -> Result<Value> {
    Ok(serde_json::from_slice::<Strict>(src)?.0)
}
