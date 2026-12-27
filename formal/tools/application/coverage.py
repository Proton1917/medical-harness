"""逐章查证。分项与律按出处连接，判断保留有号编号，外证按登记位置连接。"""
import argparse
import csv
import json
from collections import Counter, defaultdict
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from global_closure import accepted, supports
from global_clinical import unpack
from global_conflicts import legal, relevant
from global_solver_trials import _solve, _audit
from global_ledger import require
from global_math import CONFIGS
from global_named import joined
from global_witness import check_expanded
from lookup import read_document
from outline import TITLES
from unified_bibliography import collect, COLUMNS
from unified_case import Corpus, InputError
from unified_catalogue import HERE, TABLE, local_data, local_source, usage
from unified_registry import Registry

STATES = ("可用", "部分可用", "待考", "尚未形式化")
CFG = "joint"
BIT = 1 << CONFIGS.index(CFG)
# 只分检索栏，不产生医学谓词或同义关系。
FIELDS = {
    "观察": "observed_sign sign_feature disease_sign pulse pulse_site tongue concurrent_sign possible_sign required_sign diagnostic_feature exterior_sign external_sign additional_sign subsequent_sign inquiry manifestation",
    "病机": "cause mechanism causal_relation causal_factor etiology possible_cause caused_by injury injured_by qi_transformation disease_site",
    "辨证": "diagnosis pulse_indication judged_as select_class",
    "治法": "intervention intervention_relation treatment treatment_change ordered_treatment suitable_method prevention listed_treatment needling_site",
    "禁忌": "contraindication eating_restriction avoidance",
    "药物": "primary_name catalogue_member flavour nature toxicity material material_attribute effect indication also_indicated associated_material",
    "方证与方名": "prescribed prescription_name prescription_heading base_prescription prescription_relation formulation prescription_reference",
    "药位与配伍": "ingredient ingredient_count recipe_role role_in_formula pairing_use material_relation add_material remove_material addition_condition",
    "制法与剂量": "preparation preparation_step processing boil_first water_input yield_volume decoction_yield decoct_again add_later add_during_preparation add_during_decoction decoct_separately liquid_input dose dosage_form divide_doses",
    "方后": "repeat_condition repeat_dose stop_condition stop_dosing administration increase_dose aftercare dose_course dose_limit dose_frequency daytime_dose nighttime_dose",
    "病程": "trajectory course_relation episode_relation case_history transmission progression transition transition_to onset_day outcome prognosis",
}
PRED = {p: name for name, group in FIELDS.items() for p in group.split()}
DOM = {"症候": "观察", "药材": "药物", "治则": "治法", "方剂": "方证与方名",
       "制法": "制法与剂量", "传变": "病程", "病因": "病机"}


def role(c, f):
    if f["strength"] == "forbidden":
        return "禁忌"
    if f["predicate"] in PRED:
        return PRED[f["predicate"]]
    if f["frame"] == "material":
        return "药物"
    return DOM.get(c["domain"], c["domain"])


def counts(rows):
    data = Counter(rows)
    return dict(合计=sum(data.values()), **{s: data[s] for s in STATES})


class Index(Corpus):
    def __init__(self):
        doc = read_document()
        self.locations, self.items = local_data(doc)
        self.registry = Registry(doc)
        self.g = joined(doc["global"])
        self.p = self.g["program"]
        self.readings = {r["id"]: r for r in doc["research"]["readings"]}
        self.links = {r["id"]: r for r in self.g["correspondences"]}
        self.laws, self.atoms = self.p["laws"], self.p["atoms"]
        plan = self.g["profiles"][CFG]
        self.active = list(accepted(self.laws, CFG))
        require(self.active == plan["active"] and len(self.active) == 53382, "联合律")
        self.columns = set(plan["mandatory"].values())
        require(len(self.columns) == 10134 and check_expanded(self.g, CFG) ==
                self.g["joint_witness"]["profiles"][CFG]["common_model"]["total_facts"], "规定列")
        holds, hits, self.bad = supports(self.laws, self.active, self.p["inputs"])
        require([dict(input=i, **self.bad[i]) for i in sorted(self.bad)] == plan["bad"]
                and not self.columns.intersection(self.bad), "冲突列")
        models = [[] for _ in self.p["inputs"]]
        for x, ids in holds.items():
            for i in ids - self.bad.keys():
                models[i].append(x)
        require([sorted(m) for m in models] == plan["model"], "逐列闭包")
        self.witness, self.direct, self.related = {}, defaultdict(list), defaultdict(list)
        self.by_head, self.by_need = defaultdict(list), defaultdict(list)
        self.denials, self.opposite = defaultdict(list), defaultdict(list)
        self.sources = {}
        for j in self.active:
            body, head, kind, refs = self.laws[j]
            valid = hits[j] - self.bad.keys()
            novel = {i for i in valid if head not in self.p["inputs"][i]}
            required = novel & self.columns
            self.witness[j] = dict(规定列=min(required, default=None), 局部列=min(novel, default=None),
                                   相容触发数=len(valid), 冲突列=sorted(hits[j] & self.bad.keys()))
            src = set()
            for ref, mask in refs.items():
                if not mask & BIT:
                    continue
                keys = self.origin(ref)["items"]
                for k in keys:
                    require(k in self.items, (j, ref, k))
                    src.add(k)
                    if k == ref:
                        self.direct[k].append(j)
            self.sources[j] = sorted(src)
            for k in src:
                self.related[k].append(j)
            self.by_head[head].append(j)
            for x in body:
                self.by_need[x].append(j)
                if not head:
                    self.denials[x].append(j)
        for row in self.g["opposite"]["cases"]:
            for k in (row["left"], row["right"]):
                self.opposite[k].append(row)
        self.clinical()
        self.entries = {}
        for k, item in self.items.items():
            row = self.locations[k.split("@")[0]]
            c = self.g["citations"][k]
            f = self.g["parameters"].get(k, {}).get("selected", self.g["formulae"][c["formula"]])
            state, reason = self.classify(k, c)
            self.entries[k] = dict(分项=k, 分书=row["book"], 篇章=row["chapter"], 篇首行=row["chapter_line"],
                                   条号=row["clause"], 位置=local_source(row), 原句=item["quote"], 栏目=role(c, f),
                                   谓词=f["predicate"], 用途=usage(c)[2], 状态=state, 理由=reason,
                                   本项律=self.direct[k], 关联律=self.related[k],
                                   观察推得律=[j for j in self.direct[k] if self.laws[j][2] == "direct"
                                         and usage(c)[2] in ("rule", "confirmed", "necessary_forecast")
                                         and c["math"] == "bound" and self.witness[j]["观察输入"]])
        self.external_index()

    def clinical(self):
        # 同诊补上患者及共享量。另从每列撤去所有非观察条件，并和只给背景比较。
        data = unpack(self.g, CFG)
        info = self.g["clinical"]["profiles"][CFG]
        base = set(info["common"]) | {info["topic"]}
        inputs = data["inputs"]
        _, hits, bad = supports(self.laws, self.active, inputs)
        require([dict(input=i, **bad[i]) for i in sorted(bad)] == data["bad"], "同诊冲突")
        _audit(self.p, self.active, data, CFG)
        external = relevant(self.laws, self.active)[0]
        observed = {x for x in external if self.atoms[abs(x)][0] in
                    ("observed", "observed_on", "pulse_feature", "exam")} - base
        reduced = sorted({tuple(sorted(observed.intersection(xs))) for xs in inputs}, key=lambda xs: (len(xs), xs))
        require(not reduced[0], "缺空观察对照")
        given = [sorted(base.union(xs)) for xs in reduced]
        require(all(legal(self.atoms, xs) for xs in given), "观察列不合法")
        plan = _solve(self.p, self.active, given, CFG)
        _audit(self.p, self.active, dict(plan, inputs=given), CFG)
        truth, after, errors = supports(self.laws, self.active, given)
        require(0 not in errors and set(errors) == {r["input"] for r in plan["bad"]}, "观察冲突")
        self.visit = dict(同诊列=len(inputs), 同诊冲突=len(bad), 观察列含空对照=len(reduced),
                          观察冲突=len(errors), 同诊受阻=info["summary"]["combined"])
        self.visit_bad = bad
        self.obs_errors = [dict(观察=reduced[i], 反证=errors[i]) for i in errors]
        self.visit["观察反证"] = self.obs_errors
        self.patient_inputs = inputs
        for j in self.active:
            head = self.laws[j][1]
            usable = hits[j] - bad.keys()
            good = after[j] - errors.keys()
            i = min((i for i in good if head not in given[i]), default=None)
            different = i is not None and 0 not in truth[head]
            self.witness[j].update(同诊列=min(usable, default=None), 同诊冲突=sorted(hits[j] & bad.keys()),
                                   观察输入=reduced[i] if different else None)
        require(all(not hits[j] - bad.keys() and hits[j] for j in self.visit["同诊受阻"]), "同诊受阻分支")

    def classify(self, k, c):
        use = usage(c)[2]
        if c["math"] == "variable" or use in ("pending", "variant", "conjecture") or any(
                self.readings[r]["decision"] == "未决" for r in self.g["reading_map"]["items"].get(k, ())):
            return STATES[2], "存在未决读法、异文、未定量或猜测"
        rules = [j for j in self.direct[k] if self.laws[j][1] and self.laws[j][2] == "direct"]
        if rules and c["math"] == "bound" and use in ("rule", "confirmed", "necessary_forecast"):
            if set(rules).intersection(self.visit["同诊受阻"]):
                return STATES[1], "有分支在同诊下无相容见证"
            if all(self.witness[j]["规定列"] is not None for j in rules):
                return STATES[0], "全部直接分支有规定列正向见证"
            if any(not self.witness[j]["相容触发数"] for j in rules):
                return STATES[1], "有分支在联合读法下未获相容见证"
            return STATES[1], "部分或全部分支只在局部设例中取得见证"
        if self.related[k]:
            return STATES[1], "仅接记载、间接关系、约束或其他非直接用途"
        return STATES[3], "本项在联合读法中没有出处相连的生效律"

    def external_index(self):
        self.ext, self.back, self.questions = {}, defaultdict(list), defaultdict(list)
        for q in self.registry.data:
            for k in self.registry.refs(q):
                self.questions[k].append(q)
        extra = {}
        with TABLE.open(encoding="utf8", newline="") as f:
            for row in csv.DictReader(f, delimiter="\t"):
                if row["类别"] in ("校读书证", "校读补证", "现代对读", "补证", "算术校读"):
                    extra[row["标识"]] = row
        records, _, missing = collect()
        require(not missing and len(records) == 1468, "外部书证")
        with (HERE / "外部书证.tsv").open(encoding="utf8", newline="") as f:
            rows = csv.reader(f, delimiter="\t")
            require(next(rows) == COLUMNS and list(rows) == records, "外证逐栏核对")
        for data in records:
            row = dict(zip(COLUMNS, data))
            q = row["总目标识"]
            keys, state = [], STATES[3]
            if row["类别"] == "逐题书证":
                claim = self.registry.data[q]
                require(row["题目或节次"] == claim["question"], q)
                keys = sorted(self.registry.refs(q))
                state = STATES[1] if claim["status"] in ("已证明", "已反驳") else STATES[2]
            elif row["类别"] == "校读补证":
                keys, state = self.reading_sources(extra[q]["关联"])
            self.add_ext(row["检索键"], row, keys, state)
        for name, row in extra.items():
            kind = row["类别"]
            if kind == "校读补证":
                continue
            refs = row["关联"].split(",")
            keys, state = [], STATES[3]
            if kind == "校读书证":
                keys, state = self.reading_sources(refs[0])
            elif kind == "现代对读":
                keys, state = refs, STATES[2]
            elif kind == "算术校读":
                keys = sorted({k for q in refs for k in self.registry.refs(q)})
                state = STATES[1]
            self.add_ext(name, row, keys, state)

    def reading_sources(self, r):
        keys = self.g["reading_map"]["cases"][r]["items"]
        return keys, STATES[2] if self.readings[r]["decision"] == "未决" else STATES[1]

    def add_ext(self, name, row, keys, state):
        require(name not in self.ext, name)
        for k in keys:
            require(k in self.entries or k in self.locations, k)
            self.back[k].append(name)
        self.ext[name] = dict(索引=name, 资料=row, 状态=state, 原登记定位=keys)

    def law(self, j):
        body, head, kind, refs = self.laws[j]
        negatives = self.by_head[-head] if head else []
        exclusions = {i: self.laws[i][0] for i in self.denials[head]}
        return dict(律号=j, 前件=body, 后件=head, 类型=kind,
                    释义={x: self.atoms[abs(x)] for x in body + [head] if x},
                    触发输入={t: self.p["inputs"][self.witness[j][t]] for t in ("规定列","局部列")
                          if self.witness[j][t] is not None},
                    来源={k: self.origin(k) for k, mask in refs.items() if mask & BIT},
                    分项=self.sources[j], 见证=self.witness[j], 反号律=negatives, 拒绝条件=exclusions,
                    拒绝条件中其他判断的来源={x: self.by_head[x] for xs in exclusions.values() for x in xs if x != head},
                    同诊反证={i: dict(self.visit_bad[i], 输入=self.patient_inputs[i]) for i in self.witness[j]["同诊冲突"]},
                    冲突试例={i: dict(self.bad[i], 输入=self.p["inputs"][i]) for i in self.witness[j]["冲突列"]})

    def detail(self, k):
        src = self.item(k, CFG)
        path = src["formula_path"]
        f = self.g
        for key in path:
            f = f[key]
        return dict(self.entries[k], 定位=src, 采用式=f, 其他读法与采用支=self.g["parameters"].get(k, {}),
                    引用=self.g["citations"][k], 逐律=[self.law(j) for j in self.related[k]],
                    校读={r: self.readings[r] for r in src["readings"]}, 相反记载=self.opposite[k],
                    登记题=self.questions[k], 同行题=self.questions[k.split("@")[0]], 分项外证=self.back[k], 同行外证=self.back[k.split("@")[0]])

    def summary(self, grouping):
        groups = defaultdict(list)
        obs = Counter()
        for row in self.entries.values():
            g = tuple(row[t] for t in grouping)
            groups[g].append(row["状态"])
            obs[g] += bool(row["观察推得律"])
        return [dict(zip(grouping, k), **counts(rows), 观察新增=obs[k]) for k, rows in groups.items()]

    def query(self, targets, obs):
        require(targets, "没有可问的生效后件，不能将引文当作判断")
        try:
            result = self.run(dict(observations=obs, ask=sorted(targets)))["results"][CFG]
        except InputError as e:
            return dict(status=e.status, reason=str(e))
        # 原入口对整份见证回代。只显示正向推导、三种读数与缺少的前件。
        if result["status"] != "model":
            return result
        trace = result["base"]["trace"]
        return dict(状态="有解", 输入=obs, 正向律=trace, 来源={j: self.sources[j] for j in trace},
                    判断=[dict(有号项=r["query"], 从输入或正向律取得=r["supplied"] == r["query"] or
                             any(self.laws[j][1] == r["query"] for j in trace),
                             可能读数=r["feasible"], 结论=r["status"]) for r in result["answers"]],
                    各律未给前件=result["candidate_gaps"], 释义=result["atoms"])

    def check(self):
        require(len(self.ext) == 3795 and len(self.entries) == 58051, "分母")
        for j in self.active:
            body, head, _, _ = self.laws[j]
            require(j in self.by_head[head] and all(j in self.by_need[x] for x in body), j)
            for k in self.sources[j]:
                require(j in self.related[k], (j, k))
            for name in ("局部列", "规定列"):
                i = self.witness[j][name]
                if i is not None:
                    m = self.g["profiles"][CFG]["model"][i]
                    require(head in m and set(body).issubset(m)
                            and head not in self.p["inputs"][i] and i not in self.bad, (name, i, j))
        require([j for j in self.active if self.laws[j][2] == "direct" and
                 not self.witness[j]["相容触发数"]] == [27001, 46450], "不可达直接律")
        for k, r in self.entries.items():
            require(self.item(k, CFG)["quote"] == r["原句"] and
                    all(k in self.sources[j] for j in self.related[k]), k)
            require(set(self.direct[k]) == {j for j in self.g["citations"][k].get("laws", [])
                                           if self.laws[j][3][k] & BIT}, k)
        require(not self.direct["WB01F.8@3"] and self.sources[25168] == ["SH06A.45@2"]
                and 53688 in self.denials[34667] and 53688 in self.denials[33957], "禁令与转述")
        require(self.witness[38735]["局部列"] is not None and
                self.witness[38735]["同诊列"] is None and self.witness[38735]["同诊冲突"], "补受诊者")
        require(self.witness[3838]["观察输入"] == (5326, 5994, 5995, 5996), "逆调论篇观察")
        require(self.summary([])[0] == dict(合计=58051, 可用=36849, 部分可用=16324,
                                        待考=498, 尚未形式化=4380, 观察新增=1025), "分母回归")
        positive = self.query({34667}, [3289])
        require(25168 in positive["正向律"] and positive["判断"][0]["可能读数"] == ["positive"], "脉浮")
        conflict = self.query({34667}, [3289, 36411])
        require(conflict["status"] == "incompatible" and
                {j for ids in conflict["base"]["core"]["grouped"]["groups"].values() for j in ids}
                == {25168, 25543, 53688}, "脉浮与咽喉干燥")
        return dict(核对="通过", 同诊=self.visit, 观察推得分项=sum(bool(r["观察推得律"]) for r in self.entries.values()), 生效律=len(self.active), 规定列=len(self.columns),
                    试验列=len(self.p["inputs"]), 冲突列=len(self.bad), 逐章组数=len(self.summary(["分书","篇章","篇首行"])),
                    全部分项=counts(r["状态"] for r in self.entries.values()), 分书=self.summary(["分书"]),
                    栏目=self.summary(["栏目"]), 外证=counts(r["状态"] for r in self.ext.values()),
                    分类外证={t: counts(r["状态"] for r in self.ext.values() if r["资料"]["类别"] == t)
                          for t in sorted({r["资料"]["类别"] for r in self.ext.values()})})


def main():
    p = argparse.ArgumentParser(description=__doc__)
    group = p.add_mutually_exclusive_group()
    group.add_argument("--check", action="store_true")
    group.add_argument("--item")
    group.add_argument("--law", type=int)
    group.add_argument("--atom", type=int)
    group.add_argument("--external")
    group.add_argument("--question")
    group.add_argument("--summary", choices=["分书", "篇章", "栏目", "逐章分栏", "外证"])
    p.add_argument("--book", choices=TITLES.values())
    p.add_argument("--chapter")
    p.add_argument("--observed-only", action="store_true")
    p.add_argument("--text")
    p.add_argument("--role")
    p.add_argument("--status", choices=STATES)
    p.add_argument("--observations", nargs="*", type=int)
    p.add_argument("--limit", type=int, default=10, help="0 显示全部")
    p.add_argument("--offset", type=int, default=0)
    args = p.parse_args()
    if args.limit < 0 or args.offset < 0:
        p.error("页长和偏移须非负")
    if args.observations is not None and all(v is None for v in (args.item,args.law,args.atom)):
        p.error("需指定分项、律或有号判断")
    if (args.observed_only or any(v is not None for v in (args.book,args.chapter,args.text,args.role,args.status))) and (
            args.check or any(v is not None for v in (args.item,args.law,args.atom,args.question,args.summary))):
        p.error("过滤项只用于分项列表或外证检索")
    if args.external is not None and (args.observed_only or any(v is not None for v in (args.book, args.chapter, args.text, args.role))):
        p.error("外证用 --external 搜索任一栏，另可按状态筛选")
    x = Index()
    targets = set()
    if args.check:
        out = x.check()
    elif args.item is not None:
        if args.item not in x.items:
            p.error("无此分项")
        out = x.detail(args.item)
        targets = {x.laws[j][1] for j in x.direct[args.item]} - {0}
    elif args.law is not None:
        if args.law not in x.witness:
            p.error("不在联合生效律中")
        out = x.law(args.law)
        out["原文"] = [x.entries[k] for k in x.sources[args.law]]
        targets = {out["后件"]} - {0}
    elif args.atom is not None:
        a = args.atom
        if not 0 < abs(a) < len(x.atoms):
            p.error("无此判断")
        targets = {a}
        ids = sorted(set(x.by_need[a] + x.by_head[a] + x.by_need[-a] + x.by_head[-a]))
        out = dict(判断=a, 正号释义=x.atoms[abs(a)], 前件律=x.by_need[a], 后件律=x.by_head[a],
                   反号前件律=x.by_need[-a], 反号后件律=x.by_head[-a], 各律分项={j:x.sources[j] for j in ids})
    elif args.question is not None:
        q = args.question
        if q not in x.registry.data:
            p.error("无此题")
        out = dict(原题=x.registry.data[q], 证据=x.registry.links[q], 登记定位=sorted(x.registry.refs(q)),
                   逐题外证=[k for k,r in x.ext.items() if r["资料"].get("总目标识") == q])
    elif args.summary:
        if args.summary == "外证":
            out = {t: counts(r["状态"] for r in x.ext.values() if r["资料"]["类别"] == t)
                   for t in sorted({r["资料"]["类别"] for r in x.ext.values()})}
        else:
            keys = {"逐章分栏":["分书","篇章","篇首行","栏目"], "篇章":["分书","篇章","篇首行"]}
            out = x.summary(keys.get(args.summary, [args.summary]))
    else:
        if args.external is not None:
            rows = [r for r in x.ext.values() if args.external in r["索引"] or
                    any(args.external in s for s in r["资料"].values())]
        else:
            rows = [r for r in x.entries.values() if (not args.book or args.book == r["分书"])
                    and (not args.chapter or args.chapter in r["篇章"])
                    and (not args.text or args.text in r["原句"])
                    and (not args.role or args.role == r["栏目"])
                    and (not args.observed_only or r["观察推得律"])]
        if args.status:
            rows = [r for r in rows if r["状态"] == args.status]
        out = dict(分母=counts(r["状态"] for r in rows), 偏移=args.offset,
                   记录=rows[args.offset:args.offset+args.limit if args.limit else None])
    if args.observations is not None:
        if not targets:
            p.error("无直接后件可问")
        out["本诊"] = x.query(targets, args.observations)
    print(json.dumps(out, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
