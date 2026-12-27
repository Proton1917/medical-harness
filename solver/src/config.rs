//! 一个求解进程固定同一套数据。切换目录须重新加载，不能混用两次读数。
use anyhow::{Context, Result, ensure};
use serde_json::Value;
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::{Mutex, OnceLock};

struct Source {
    root: PathBuf,
    overlay: Option<PathBuf>,
}
static SOURCE: OnceLock<Source> = OnceLock::new();
fn default_root() -> PathBuf {
    for path in [std::env::current_exe(), std::env::current_dir()]
        .into_iter()
        .flatten()
    {
        if let Some(root) = path
            .ancestors()
            .find(|p| p.join("solver/data").is_dir() && p.join("formal").is_dir())
        {
            return root.to_owned();
        }
    }
    PathBuf::from(".")
}
pub fn configure(repo: Option<PathBuf>, overlay: Option<PathBuf>) -> Result<()> {
    let root = repo.unwrap_or_else(default_root);
    ensure!(root.is_dir(), "仓库目录不存在 {}", root.display());
    if let Some(dir) = &overlay {
        ensure!(dir.is_dir(), "配置目录不存在 {}", dir.display());
    }
    ensure!(
        SOURCE.set(Source { root, overlay }).is_ok(),
        "已经加载了数据目录"
    );
    Ok(())
}
fn source() -> &'static Source {
    SOURCE.get_or_init(|| Source {
        root: default_root(),
        overlay: None,
    })
}
pub fn root() -> &'static Path {
    &source().root
}
pub fn file(name: &str) -> PathBuf {
    if let Some(dir) = &source().overlay {
        let p = dir.join(name);
        if p.try_exists().unwrap_or(true) {
            return p;
        }
    }
    root().join("solver/data").join(name)
}

type Cache<T> = OnceLock<Mutex<HashMap<&'static str, &'static T>>>;
fn asset<T>(
    cache: &'static Cache<T>,
    name: &'static str,
    load: impl FnOnce() -> Result<T>,
) -> Result<&'static T> {
    let mut entries = cache
        .get_or_init(Default::default)
        .lock()
        .map_err(|_| anyhow::anyhow!("数据缓存不可读"))?;
    if let Some(t) = entries.get(name) {
        return Ok(t);
    }
    // 仅缓存程序指定的静态文件名，病历与单次查询不进入缓存。
    let value: &'static T = Box::leak(Box::new(load()?));
    entries.insert(name, value);
    Ok(value)
}
pub fn text(name: &'static str) -> Result<&'static str> {
    static FILES: Cache<String> = OnceLock::new();
    Ok(asset(&FILES, name, || {
        std::fs::read_to_string(root().join(name)).with_context(|| name)
    })?)
}
pub fn json(name: &'static str) -> Result<&'static Value> {
    static TABLES: Cache<Value> = OnceLock::new();
    asset(&TABLES, name, || {
        let path = file(name);
        let bytes = std::fs::read(&path).with_context(|| format!("读取 {}", path.display()))?;
        crate::value::parse(&bytes).with_context(|| format!("解析 {}", path.display()))
    })
}
