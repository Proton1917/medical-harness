//! 按同一病史、原文与给定释义求解文献中的医学判断。
pub mod adjust;
pub mod analogy;
pub mod assembly;
pub mod blend;
pub mod certificate;
pub mod chart;
pub mod combination;
pub mod config;
pub mod course;
pub mod diagram;
pub mod distance;
pub mod dose_angle;
pub mod engine;
pub mod extrapolate;
pub mod interaction;
pub mod library;
pub mod mapping;
pub mod materia;
pub mod meaning;
pub mod modification;
pub mod numbered;
pub mod patient;
pub mod questions;
pub mod records;
pub mod recover;
pub mod review;
pub mod revision;
pub mod routes;
pub mod scheme;
pub mod schools;
pub mod textbook;
pub mod transition;
pub mod value;
pub mod versions;

use anyhow::{Context, Result, bail, ensure};
use serde::Deserialize;
use serde_json::{Value, json};
use std::collections::BTreeSet;
use std::sync::OnceLock;

/// 各目录只在首次请求时打开。批量求解只共享规则及其索引，病例相互独立。
#[derive(Default)]
pub struct Solver {
    laws: OnceLock<library::Library>,
    catalog: OnceLock<versions::Versions>,
    drugs: OnceLock<materia::Materia>,
    mixtures: OnceLock<combination::Composition>,
    geometry: OnceLock<materia::geometry::Geometry>,
    atlas: OnceLock<extrapolate::Atlas>,
}
fn cached<T>(cell: &OnceLock<T>, loader: impl FnOnce() -> Result<T>) -> Result<&T> {
    if let Some(v) = cell.get() {
        return Ok(v);
    }
    let _ = cell.set(loader()?);
    cell.get().context("无法加载目录")
}
pub(crate) fn ids(v: &Value) -> Result<BTreeSet<i64>> {
    let a = Vec::<i64>::deserialize(v)?;
    let nums = a.iter().copied().collect::<BTreeSet<_>>();
    ensure!(
        nums.len() == a.len() && !nums.contains(&i64::MIN),
        "有号项重复或越界"
    );
    Ok(nums)
}
fn near_args(q: &Value) -> Result<(BTreeSet<i64>, BTreeSet<i64>, Option<&str>)> {
    ensure!(
        value::obj(q)?
            .keys()
            .all(|k| matches!(k.as_str(), "facts" | "menu" | "formula")),
        "近方查询字段错误"
    );
    Ok((
        ids(&q["facts"])?,
        ids(&q["menu"])?,
        q.get("formula")
            .filter(|f| !f.is_null())
            .map(value::string)
            .transpose()?,
    ))
}
impl Solver {
    pub fn atlas(&self) -> Result<&extrapolate::Atlas> {
        cached(&self.atlas, extrapolate::Atlas::load)
    }
    pub fn library(&self) -> Result<&library::Library> {
        cached(&self.laws, || library::Library::load(config::root()))
    }
    pub fn versions(&self) -> Result<&versions::Versions> {
        cached(&self.catalog, || versions::Versions::load(config::root()))
    }
    pub fn materia(&self) -> Result<&materia::Materia> {
        cached(&self.drugs, || materia::Materia::load(config::root()))
    }
    pub fn geometry(&self) -> Result<&materia::geometry::Geometry> {
        cached(&self.geometry, || {
            materia::geometry::Geometry::load(self.materia()?)
        })
    }
    pub fn composition(&self) -> Result<&combination::Composition> {
        cached(&self.mixtures, || {
            combination::Composition::load(config::root())
        })
    }
    pub fn query(&self, topic: &str, request: &Value, formula: Option<&str>) -> Result<Value> {
        ensure!(request.is_object(), "查询须为对象");
        ensure!(
            formula.is_none() || topic == "library",
            "--formula 只用于有号单诊反查"
        );
        match topic {
            "application" => engine::solve(request),
            "meaning" => meaning::query(request),
            "patient" => patient::query(self, request),
            "revision" => revision::query(request),
            "angle" => self.geometry()?.query(self.versions()?, request),
            "dose-angle" => dose_angle::query(self.versions()?, request),
            "interaction" => interaction::query(request),
            "directions" => diagram::directions::query(request),
            "optimum" => diagram::optimum::query(request),
            "extrapolate" => extrapolate::query(self, request),
            "transition" => transition::query(request),
            "profiles" => materia::profiles::query(self.materia()?, request),
            "adjust" => adjust::query(self.versions()?, request),
            "assembly" => assembly::query(self.versions()?, request),
            "mapping" => mapping::query(request),
            "recover" => recover::query(request),
            "cover" => diagram::cover::query(request),
            "transfer" => self.library()?.transfer(request),
            "principles" => materia::synthesis::principles(self.materia()?, request),
            "synthesis" => materia::synthesis::query(self.materia()?, request),
            "records" => records::prepare(request),
            "chart" => chart::read(self.library()?, request),
            "library" if request.get("records").is_some() => {
                numbered::query(self.library()?, request, formula)
            }
            "library" => self.library()?.query(request, formula),
            "solve" => self.library()?.solve(&ids(&request["facts"])?),
            "near" => {
                let (facts, menu, f) = near_args(request)?;
                self.library()?.near(&facts, &menu, f)
            }
            "schools" => schools::query(request),
            "course" => course::query(request),
            "questions" => questions::query(request),
            "modification" => modification::query(request),
            "versions" => self.versions()?.query(request),
            "combination" => self.composition()?.query(request),
            "materia" => self.materia()?.query(request),
            "blend" => blend::query(request),
            "analogy" => analogy::query(request),
            "textbook" => textbook::query(request),
            "variants" | "paired" | "concurrent" => routes::query(self.versions()?, topic, request),
            _ => bail!("没有登记的查询 {topic}"),
        }
    }
    pub fn verify(
        &self,
        topic: &str,
        q: &Value,
        formula: Option<&str>,
        proof: &Value,
    ) -> Result<()> {
        ensure!(
            formula.is_none() || topic == "library",
            "--formula 只用于有号单诊反查"
        );
        match topic {
            "application" => engine::verify(q, proof),
            "meaning" => meaning::verify(q, proof),
            "patient" => patient::verify(self, q, proof),
            "revision" => revision::verify(q, proof),
            "dose-angle" => dose_angle::verify(self.versions()?, q, proof),
            "interaction" => interaction::verify(q, proof),
            "directions" => diagram::directions::verify(q, proof),
            "optimum" => diagram::optimum::verify(q, proof),
            "extrapolate" => extrapolate::verify(self, q, proof),
            "transition" => transition::verify(q, proof),
            "adjust" => adjust::verify(self.versions()?, q, proof),
            "assembly" => assembly::verify(self.versions()?, q, proof),
            "recover" => recover::verify(q, proof),
            "cover" => diagram::cover::verify(q, proof),
            "transfer" => self.library()?.verify_transfer(q, proof),
            "synthesis" => materia::synthesis::verify(self.materia()?, q, proof),
            "library" if q.get("records").is_some() => {
                numbered::verify(self.library()?, q, formula, proof)
            }
            "library" => self.library()?.verify(q, formula, proof),
            "solve" => self.library()?.verify_row(&ids(&q["facts"])?, proof),
            "near" => {
                let (facts, menu, f) = near_args(q)?;
                self.library()?.verify_near(&facts, &menu, f, proof)
            }
            "schools" => schools::verify(q, proof),
            "course" => course::verify(q, proof),
            "questions" => questions::verify(q, proof),
            "modification" => modification::verify(q, proof),
            "blend" => blend::verify(q, proof),
            "variants" | "paired" | "concurrent" => {
                routes::verify(self.versions()?, topic, q, proof)
            }
            _ => {
                ensure!(self.query(topic, q, formula)? == *proof, "结果与原题不合");
                Ok(())
            }
        }
    }
    pub fn call(&self, req: &Value) -> Result<Value> {
        ensure!(
            value::obj(req)?
                .keys()
                .all(|k| matches!(k.as_str(), "topic" | "case" | "formula" | "verify")),
            "批量请求字段有误"
        );
        let topic = value::string(&req["topic"])?;
        let q = req.get("case").context("缺原问题")?;
        let formula = req.get("formula").map(value::string).transpose()?;
        if let Some(proof) = req.get("verify") {
            self.verify(topic, q, formula, proof)?;
            return Ok(json!({"verified":true}));
        }
        self.query(topic, q, formula)
    }
}
pub mod display;
