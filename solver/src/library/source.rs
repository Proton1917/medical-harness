//! 从正式导出中只取原律、命名续表、固定参数、分书范围和原文。未用各列的解表。
use super::*;
use serde_json::value::RawValue;

#[derive(Deserialize)]
struct Document {
    schema_version: usize,
    research: Research,
    global: Global,
}
#[derive(Deserialize)]
struct Research {
    locations: Vec<Location>,
    readings: Vec<Value>,
}
#[derive(Deserialize)]
pub(super) struct Location {
    key: String,
    book: String,
    chapter: String,
    clause: Value,
    line: usize,
    role: String,
    text: String,
    items: Vec<Item>,
}
#[derive(Deserialize)]
struct Item {
    id: String,
    start: usize,
    end: usize,
    quote: String,
    layer: String,
    speaker: String,
    mode: String,
}
#[derive(Deserialize)]
pub(super) struct Citation {
    pub formula: usize,
    #[serde(rename = "use")]
    usage: Value,
}
#[derive(Deserialize)]
struct Global {
    program: Program,
    recipes: Vec<Value>,
    naming: Naming,
    instantiation: Instantiation,
    open_models: Value,
    citations: HashMap<String, Citation>,
    formulae: Vec<Box<RawValue>>,
    parameters: Value,
    concepts: HashMap<String, String>,
    correspondences: Vec<Value>,
    reading_map: ReadingMap,
}
#[derive(Deserialize)]
struct ReadingMap {
    items: Value,
}
#[derive(Deserialize)]
struct Program {
    atoms: Vec<Value>,
    laws: Vec<Law>,
    options: Vec<Value>,
    shared: Value,
}
#[derive(Deserialize)]
pub(super) struct Law(pub Vec<i64>, pub i64, pub String, pub Value);
#[derive(Deserialize)]
struct Instantiation {
    shared_atoms: Ids,
}
#[derive(Deserialize)]
struct Naming {
    offset: usize,
    laws: Vec<Law>,
    links: Vec<Value>,
    local: Map<String, Active>,
    profiles: Map<String, Active>,
    clinical: Profiles<Clinical>,
    joint_witness: Profiles<Witness>,
}
#[derive(Deserialize)]
struct Profiles<T> {
    profiles: Map<String, T>,
}
#[derive(Deserialize)]
struct Active {
    active: Rules,
}
#[derive(Deserialize)]
struct Clinical {
    topic: i64,
    common: Ids,
}
#[derive(Deserialize)]
struct Witness {
    common_model: Option<Common>,
}
#[derive(Deserialize)]
struct Common {
    columns: Vec<usize>,
    common: Ids,
    choice_branch: Value,
    total_facts: usize,
}
pub(super) struct OptionRule {
    pub raw: Value,
    pub trigger: i64,
    pub denial: usize,
    pub members: Vec<(i64, i64)>,
}

impl Law {
    pub fn refs(&self) -> impl Iterator<Item = &str> {
        self.3
            .as_object()
            .into_iter()
            .flatten()
            .map(|(k, _)| k.as_str())
    }
    pub(super) fn terms(&self) -> impl Iterator<Item = i64> + '_ {
        self.0
            .iter()
            .copied()
            .chain((self.1 != 0).then_some(self.1))
            .map(i64::abs)
    }
}

// 同一来源展开的整组同撤。相同的展开只有一个组号，保留所有来源。
pub(super) struct Groups {
    pub rules: Map<usize, Rules>,
    pub owners: HashMap<usize, usize>,
    pub origins: Map<usize, Value>,
}
impl Groups {
    fn load(
        laws: &[Law],
        active: &Rules,
        cites: &HashMap<String, Citation>,
        base: usize,
    ) -> Result<Self> {
        let mut by_ref: HashMap<String, Rules> = HashMap::new();
        let mut params: HashMap<usize, Set<&str>> = HashMap::new();
        for &j in active {
            for k in laws[j].refs() {
                let k = k.strip_prefix("options/").unwrap_or(k);
                if cites.get(k).is_some_and(|c| c.usage == "parameter") {
                    params.entry(j).or_default().insert(k);
                } else {
                    let name = if matches!(k, "norms" | "strict_order") {
                        format!("{k}/{j}")
                    } else {
                        k.to_owned()
                    };
                    by_ref.entry(name).or_default().insert(j);
                }
            }
        }
        let mut by_rules: Map<Rules, Set<String>> = Map::new();
        for (k, js) in by_ref {
            by_rules.entry(js).or_default().insert(k);
        }
        let mut offset = base + laws.len();
        let mut owners = HashMap::<usize, usize>::new();
        let mut rules = Map::new();
        let mut origins = Map::new();
        for (js, refs) in by_rules {
            let id = if js.len() == 1 {
                base + js.first().unwrap()
            } else {
                offset += 1;
                offset - 1
            };
            let mut extra = Set::new();
            for &j in &js {
                owners
                    .entry(j)
                    .and_modify(|v| *v = (*v).min(id))
                    .or_insert(id);
                if let Some(keys) = params.get(&j) {
                    extra.extend(keys.iter().copied());
                }
            }
            if js.len() > 1 || refs.len() > 1 || !extra.is_empty() {
                origins.insert(id, json!({"sources":refs,"parameters":extra}));
            }
            rules.insert(id, js);
        }
        ensure!(owners.len() == active.len(), "生效律分组不全");
        Ok(Self {
            rules,
            owners,
            origins,
        })
    }
}

fn index(rows: Vec<Value>) -> Result<HashMap<String, Value>> {
    rows.into_iter()
        .map(|v| Ok((v["id"].as_str().context("缺少标识")?.to_owned(), v)))
        .collect()
}
impl Library {
    pub fn load(root: &Path) -> Result<Self> {
        let doc: Document =
            serde_json::from_slice(&std::fs::read(root.join("data/medical-harness.json"))?)?;
        ensure!(doc.schema_version == 3, "需要第三版统一导出");
        let g = doc.global;
        let settings = Settings::deserialize(crate::config::json("library.json")?)?;
        let mut naming = g.naming;
        let mut laws = g.program.laws;
        ensure!(naming.offset == laws.len(), "命名续表接点改变");
        laws.extend(naming.laws);
        for law in &mut laws {
            law.3
                .as_object_mut()
                .context("缺出处")?
                .retain(|_, mask| mask.as_u64().is_some_and(|n| n & settings.mask != 0));
        }
        let atoms = g.program.atoms;
        let active: Rules = (0..laws.len())
            .filter(|&j| laws[j].refs().next().is_some())
            .collect();
        ensure!(
            active
                == naming
                    .profiles
                    .remove(&settings.profile)
                    .context("读法不存在")?
                    .active,
            "有据联合掩码不合"
        );
        let clinical = naming
            .clinical
            .profiles
            .remove(&settings.profile)
            .context("缺同诊条件")?;
        let main = naming
            .joint_witness
            .profiles
            .remove(&settings.profile)
            .context("无共同见证")?
            .common_model
            .context("无共同模型")?;
        let patient = clinical.topic;
        let fixed = clinical.common;
        let shared = g.instantiation.shared_atoms;
        let background = &fixed | &Set::from([patient]);
        let product = &g.open_models["product"];
        ensure!(
            atoms.get(patient as usize) == Some(&json!(["scope", "patient"]))
                && fixed == main.common
                && main.choice_branch == product["fixed_projection"],
            "受诊者或共同量不同"
        );
        let coords = product["coordinates"].as_array().context("缺公共量坐标")?;
        let branch = main.choice_branch.as_array().context("缺读法坐标")?;
        ensure!(coords.len() == branch.len(), "读法坐标长度不合");
        let mut fixed_readings = json!({});
        for (c, b) in coords.iter().zip(branch) {
            fixed_readings[c.as_str().context("读法名")?] = b.clone();
        }
        let mut external = Ids::new();
        let mut fan = HashMap::<i64, Vec<usize>>::new();
        let mut source_forms = Set::new();
        for &j in &active {
            let law = &laws[j];
            ensure!(
                !law.0.is_empty() && law.terms().all(|i| i > 0 && (i as usize) < atoms.len()),
                "律 {j} 编号越界"
            );
            for &x in &law.0 {
                fan.entry(x).or_default().push(j);
            }
            if settings.external_kinds.contains(&law.2)
                || law.3.as_object().context("缺出处")?.keys().any(|s| {
                    s.starts_with(&settings.external_prefix)
                        && !s.starts_with(&settings.required_prefix)
                })
            {
                external.extend(law.0.iter().copied());
            }
            if law.1 != 0
                && settings
                    .formula_key(&atoms[law.1.unsigned_abs() as usize])
                    .is_some()
            {
                for k in law.refs() {
                    if let Some(c) = g.citations.get(k) {
                        source_forms.insert(c.formula);
                    }
                }
            }
        }
        let formulae = source_forms
            .into_iter()
            .map(|i| {
                Ok((
                    i,
                    serde_json::from_str(g.formulae.get(i).context("分项公式缺失")?.get())?,
                ))
            })
            .collect::<Result<_>>()?;
        let mut options = Map::new();
        let mut blocks = HashMap::new();
        let mut triggers = Map::new();
        for (i, o) in g.program.options.into_iter().enumerate() {
            if o["operator"] != "any"
                || o["mask"].as_u64().context("析取掩码")? & settings.mask == 0
            {
                continue;
            }
            let trigger = o["trigger"].as_i64().context("析取触发号")?;
            let denial = o["denial"].as_u64().context("析取拒绝号")? as usize;
            let members: Vec<(i64, i64)> = serde_json::from_value(o["members"].clone())?;
            ensure!(
                active.contains(&denial)
                    && laws[denial].1 == 0
                    && members.len() >= 2
                    && laws[denial].0.iter().copied().collect::<Ids>()
                        == members.iter().map(|p| p.1).chain([trigger]).collect(),
                "析取 {i} 的全阻挡条件不合"
            );
            for &(a, b) in &members {
                ensure!(
                    a > 0
                        && !shared.contains(&a)
                        && !matches!(
                            atoms[a as usize][0].as_str(),
                            Some("time" | "before" | "formulation")
                        )
                        && blocks.insert(a, b).is_none_or(|old| old == b),
                    "析取成员 {a} 的限制不合"
                );
            }
            triggers.insert(trigger, i);
            options.insert(
                i,
                OptionRule {
                    raw: o,
                    trigger,
                    denial,
                    members,
                },
            );
        }
        ensure!(
            triggers.keys().all(|x| !blocks.contains_key(x))
                && blocks
                    .iter()
                    .all(|(x, b)| !blocks.contains_key(b) && !blocks.contains_key(&-x)),
            "析取成员不能互相阻挡或触发新组"
        );
        let mut routes = Map::<String, Vec<Route>>::new();
        for &j in &active {
            let Law(xs, y, _, _) = &laws[j];
            ensure!(
                !blocks.contains_key(&-y)
                    && xs
                        .iter()
                        .all(|x| blocks.get(x).is_none_or(|b| xs.contains(b))),
                "析取选择会改变后续律 {j}"
            );
            if *y == 0
                || settings
                    .formula_key(&atoms[y.unsigned_abs() as usize])
                    .is_none()
            {
                continue;
            }
            ensure!(
                xs.iter().all(|x| external.contains(x)),
                "方证前件需要内部判断"
            );
            let option = triggers.get(y).copied();
            let branches = if let Some(i) = option {
                options[&i].members.iter().map(|p| p.0).collect()
            } else {
                vec![*y]
            };
            for target in branches {
                let key = settings
                    .formula_key(&atoms[target.unsigned_abs() as usize])
                    .context("用方组缺名")?;
                routes.entry(key.to_owned()).or_default().push(Route {
                    law: j,
                    target,
                    option,
                });
            }
        }
        let mut books = Map::new();
        for (book, local) in naming.local {
            let mut visible = Ids::new();
            for &j in &local.active {
                if laws[j]
                    .refs()
                    .any(|k| !matches!(k, "norms" | "strict_order"))
                {
                    visible.extend(laws[j].terms());
                }
            }
            for o in options.values().filter(|o| {
                o.raw["source"]
                    .as_str()
                    .is_some_and(|s| s.starts_with(&book))
            }) {
                visible.insert(o.trigger.abs());
                for &(a, b) in &o.members {
                    visible.extend([a.abs(), b.abs()]);
                }
            }
            let ids = local
                .active
                .intersection(&active)
                .copied()
                .filter(|&j| laws[j].0.iter().all(|x| visible.contains(&x.abs())))
                .collect();
            books.insert(book, (visible, ids));
        }
        let groups = Groups::load(&laws, &active, &g.citations, atoms.len())?;
        let info = json!({"profile":settings.profile,"patient":patient,"fixed":fixed,"shared":shared,"required_columns":main.columns.len(),
             "checked_facts":main.total_facts,"active_laws":active.len(),"option_count":options.len(),"external_size":external.len(),"edits":[],"fixed_readings":fixed_readings});
        let links = index(g.correspondences.into_iter().chain(naming.links).collect())?;
        let locations: HashMap<_, _> = doc
            .research
            .locations
            .into_iter()
            .map(|r| (r.key.clone(), r))
            .collect();
        // 用药位律的主语确定方名，原题题名可能另含治法或其他限定。
        let mut recipes = Map::<String, Vec<(String, usize)>>::new();
        let mut selectors = Map::new();
        let mut by_id = Map::new();
        for &selector in &external {
            if selector <= 0 || atoms[selector as usize][0] != "formulation" {
                continue;
            }
            let i = atoms[selector as usize][1].as_u64().context("制本号")? as usize;
            let names: Set<_> = fan[&selector]
                .iter()
                .filter_map(|&j| {
                    let h = laws[j].1;
                    let term = &atoms[h.unsigned_abs() as usize];
                    if h > 0 && term[0] == "ingredient" {
                        term[1].as_str()
                    } else {
                        None
                    }
                })
                .collect();
            ensure!(
                names.len() == 1 && i < g.recipes.len(),
                "制本药位缺唯一方名 {i}"
            );
            let name = names.first().unwrap();
            let key = g
                .concepts
                .get(*name)
                .map_or(*name, String::as_str)
                .to_owned();
            selectors.insert(selector, key.clone());
            by_id.insert(i, key);
        }
        for (i, rec) in g.recipes.iter().enumerate() {
            let key = by_id.remove(&i).context("制本缺生效药位")?;
            let loc = rec["occurrences"][0]["locations"][1]
                .as_str()
                .context("药列位置")?;
            let line = locations.get(loc).context("原文缺制本药列")?.line;
            recipes
                .entry(key)
                .or_default()
                .push((loc[..2].to_owned(), line));
        }
        Ok(Self {
            settings,
            supports: std::sync::OnceLock::new(),
            atoms,
            laws,
            active,
            options,
            fan,
            external,
            fixed,
            shared,
            patient,
            background,
            books,
            groups,
            info,
            locations,
            readings: index(doc.research.readings)?,
            citations: g.citations,
            links,
            shared_sources: g.program.shared,
            reading_map: g.reading_map.items,
            parameters: g.parameters,
            formulae,
            concepts: g.concepts,
            root: root.canonicalize()?,
            recipes,
            selectors,
            routes,
        })
    }

    pub fn atom(&self, x: i64) -> Result<&Value> {
        ensure!(x != 0, "有号项不能是零");
        self.atoms
            .get(x.unsigned_abs() as usize)
            .context("原子号越界")
    }
    pub fn is_external(&self, x: i64) -> bool {
        self.external.contains(&x)
    }
    pub fn item(&self, k: &str) -> Result<Value> {
        let loc = self
            .locations
            .get(k.split_once('@').context("分项号需含 @")?.0)
            .context("缺文献位置")?;
        let t = loc.items.iter().find(|i| i.id == k).context("分项不存在")?;
        let cite = self.citations.get(k).context("缺引文")?;
        ensure!(
            t.start <= t.end
                && loc
                    .text
                    .chars()
                    .skip(t.start)
                    .take(t.end - t.start)
                    .eq(t.quote.chars()),
            "引文位置不符 {k}"
        );
        let path = if self.parameters[k].get("selected").is_some() {
            json!(["parameters", k, "selected"])
        } else {
            json!(["formulae", cite.formula])
        };
        Ok(
            json!({"book":loc.book,"chapter":loc.chapter,"clause":loc.clause,"line":loc.line,"role":loc.role,
            "start":t.start,"end":t.end,"quote":t.quote,"layer":t.layer,"speaker":t.speaker,"mode":t.mode,
            "formula_path":path,"use":cite.usage,"readings":self.reading_map.get(k).cloned().unwrap_or(json!([]))}),
        )
    }

    pub(super) fn origin(&self, k: &str) -> Result<Value> {
        Ok(match k.split_once('/') {
            Some(("link", name)) => {
                let link = self.links.get(name).context("对应关系缺出处")?;
                json!({"kind":"link","items":link["sources"],"link":link})
            }
            Some(("shared", name)) => {
                let s = &self.shared_sources[name];
                json!({"kind":"shared","items":s["sites"],"shared":s})
            }
            Some((kind @ ("chain" | "options"), name)) => {
                json!({"kind":kind,"items":name.split('~').collect::<Vec<_>>()})
            }
            _ if matches!(k, "norms" | "strict_order") => json!({"kind":k,"items":[]}),
            _ => json!({"kind":"item","items":[k]}),
        })
    }
}
