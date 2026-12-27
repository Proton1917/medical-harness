"""七分书单诊。按有号律读回方证，再在同一列试接制本。"""
import argparse
import csv
from functools import cached_property
from collections import Counter, defaultdict
import json
from pathlib import Path
import sys

TOOLS = Path(__file__).resolve().parents[1]
if str(TOOLS) not in sys.path:
    sys.path.insert(0, str(TOOLS))

from application import records, versions
from global_closure import consequences
from global_conflicts import legal
from global_ledger import require
from global_math import BOOKS
from global_named import joined
from global_program import norm
from global_solver_trials import _audit
from lookup import read_document, sources
from unified_case import Corpus, Diagnosis, InputError, MODES, SUPPLEMENT, parse, unique
from unified_projection import Complete, package, var


OBS = {"observed", "observed_on", "pulse_feature", "exam"}
LIMIT = ("固定 joint 共同量、同一人同一次决定。仅在原表有号域内求解。正文宜可、"
         "方名陈述、异层及否定分列。同名制本逐一试接，另核制本所指、"
         "剂次与复察条件。")


def family(d, row, scope=None):
    """有据解的精确表示。投影时，含可选域外成员的子句恒可在外部满足。"""
    if row["status"] != "model":
        return None
    def visible(x):
        return scope is None or abs(x) in scope
    known = d.background | set(row["input"]) | {d.laws[j][1] for j in row["trace"]}
    lower = {x for x in known if visible(x)}
    upper = lower | {x for xs in row["available"].values() for x in xs if visible(x)}
    edges = {i: xs for i, xs in row["available"].items()
             if lower.isdisjoint(xs) and all(map(visible, xs))}
    lower.update(xs[0] for xs in edges.values() if len(xs) == 1)
    return dict(must=sorted(lower), may=sorted(upper), hit=edges)


def outside(src, dst):
    """给出 src 中一份不在 dst 的行，或证实包含。逐个反转 dst 的限制。"""
    if src is None:
        return None
    upper = set(src["may"])
    if dst is None or upper.difference(dst["may"]):
        return sorted(upper)
    for drop in [[x] for x in dst["must"]] + list(dst["hit"].values()):
        left = upper.difference(drop)
        if left.issuperset(src["must"]) and all(left.intersection(xs) for xs in src["hit"].values()):
            return sorted(left)
    return None


def formula_key(term):
    if term[0] in ("reports", "priority", "timing") and isinstance(term[1], list):
        return formula_key(term[1])
    if term[0] == "stated_prescription":
        return term[1]
    if term[1] == "prescribe":
        return term[2]
    if term[1] == "prescribed":
        return term[4]
    return None


def classify(a):
    """原表操作符的检索分组，不据组名生成任何后件。"""
    if a[0] in MODES:
        return a[0]
    if a[0] in ("class", "patient_class", "assessment"):
        return "classification"
    if a[0] == "actual":
        if a[1] in ("diagnosis", "classification", "assessment", "named_as", "归属"):
            return "classification"
        if a[1] in ("mechanism", "cause", "causal_relation", "disease_site"):
            return "mechanism"
        if a[1] in ("treatment", "intervention", "intervention_relation"):
            return "treatment"
    return "other"


class Library(Corpus):
    def __init__(self, doc=None):
        doc = read_document() if doc is None else doc
        self.g = joined(doc["global"])
        self.p = self.g["program"]
        self.locations = sources(doc)
        self.readings = {r["id"]: r for r in doc["research"]["readings"]}
        self.links = {r["id"]: r for r in self.g["correspondences"]}
        versions.configure_document(doc)
        d = self.d = Diagnosis(self, "joint", "joint")
        self.givens = d.external | {-x for x in d.external if d.atoms[abs(x)][0] in SUPPLEMENT}
        scope, ids, opts, tags = package(self.g, "joint")
        require(ids == d.active and opts == list(d.options.values()) and
                {abs(x) for x in d.external} <= scope, "单诊与子句问题异域")
        self.complete = Complete(d.atoms, tags)
        self.books = {}
        for b in BOOKS:
            visible, ids, _, _ = package(self.g, "joint", b)
            self.books[b] = visible, set(ids)
        self.recipes = defaultdict(list)
        self.selectors = {}
        for i, rec in enumerate(self.g["recipes"]):
            line = rec["occurrences"][0]["locations"][1]
            v = versions.get_version(line[:2], self.locations[line]["line"])
            require(v["id"] == i and d.atoms[v["selector"]] == ["formulation", i]
                    and v["selector"] in d.external, ("制本选择号", i))
            key = self.selectors[v["selector"]] = norm(v["name"])
            self.recipes[key].append((v["book"], v["line"]))
        self.routes = defaultdict(list)
        alternatives = {o["trigger"]: (i, o) for i, o in d.options.items()}
        for j in d.active:
            body, head, kind, refs = d.laws[j]
            if not head or not formula_key(d.atoms[abs(head)]):
                continue
            require(set(body) <= d.external, ("用方律有内部前件，须另求有据补法", j))
            option, branches = None, [head]
            if head in alternatives:
                option, o = alternatives[head]
                branches = [x for x, _ in o["members"]]
            for x in branches:
                key = formula_key(d.atoms[abs(x)])
                require(key, ("析取中另有非方名", j))
                self.routes[key].append((j, x, option))
        self.keys = set(self.routes) | set(self.recipes)

    @cached_property
    def assessment(self):
        d = self.d
        observations = {x for x in d.external if d.atoms[abs(x)][0] in OBS}
        readings = {}
        levels = {"当诊", "病史", "判断", "处置", "背景", "待考"}
        related = defaultdict(set)
        for j in d.active:
            for x in d.laws[j][0]:
                if x in observations:
                    for ref, bits in d.laws[j][3].items():
                        if bits & d.mask:
                            related[x].update(self.origin(ref)["items"])
        with (TOOLS.parent / "application" / "observations.tsv").open(encoding="utf8") as f:
            reader = csv.reader(f, delimiter="\t")
            require(next(reader) == ["有号项", "分层", "原分项", "依据与限制"], "判读表头")
            for tag, level, source, why in reader:
                n = int(tag)
                require(n not in readings and n in observations and level in levels
                        and why.strip() and source in related[n], ("判读表", n, level, source))
                readings[n] = dict(分层=level, 原分项=source, 依据与限制=why,
                                   原文=self.item(source, "joint"))
        return readings

    def from_records(self, case, formula):
        """先按原观察逐条取证，再由明确标注的有号项构成全书查询。"""
        require(case.keys() <= {"records", "decision", "ask", "together"} and "decision" in case,
                "带号记录不能另混入未定位的观察或假设")
        row = records.collect(case)
        ids = defaultdict(list)
        labels = {}
        admissible = {"当诊": records.EXAMS, "病史": {"时相"}, "判断": {"病类"}, "处置": {"治法"}}
        for r in row["records"]:
            if not row["by_record"][r["id"]]:
                continue
            x = r.get("atom")
            require(type(x) is int and x in self.assessment, ("缺少已判读的有号项", r["id"]))
            level = self.assessment[x]["分层"]
            require(r["kind"] in admissible.get(level, set()), ("待考或记录来源不合", r["id"], level))
            term = r["fact"].removeprefix("!")
            require((x < 0) == r["fact"].startswith("!") and labels.setdefault(abs(x), term) == term,
                    ("同号方向或标签不合", r["id"]))
            a = self.d.atoms[abs(x)]
            if level == "当诊" and (a[0] == "pulse_feature" or a[1:] == ["floating_pulse"] or term in records.PULSE):
                require(r["kind"] == "切" and r.get("pulse"), ("须明给脉诊来源", r["id"]))
            ids[x].append(r["id"])
        raw = {t: case[t] for t in ("ask", "together") if t in case}
        out = self.query(dict(raw, observations=sorted(ids)), formula)
        out["normalized"] = out["case"]
        out["case"] = case
        out["evidence"] = dict(codes=dict(ids), sources={x: self.assessment[x] for x in ids},
                               excluded=row["excluded"], disputes=row["disputes"])
        return out

    def _books(self, facts, base):
        d = self.d
        result = {}
        for b, (scope, ids) in self.books.items():
            visible = {x for x in facts if abs(x) in scope}
            row = d.checked_row(visible, selected=ids)
            local, projected = family(d, row, scope), family(d, base, scope)
            result[b] = dict(own=row, family=local, projected=projected,
                             lost=outside(local, projected), added=outside(projected, local))
        return result

    def _key(self, j, x, option):
        d = self.d
        body, head, kind, refs = d.laws[j]
        live = [k for k, bits in refs.items() if bits & d.mask and k in self.g["citations"]]
        cited = []
        for k in live:
            f = self.g["parameters"].get(k, {}).get(
                "selected", self.g["formulae"][self.g["citations"][k]["formula"]])
            if f["predicate"] == "prescribed":
                require(norm(f["object"][1]) == formula_key(d.atoms[abs(head)]),
                        ("方名与原后件不合", j, k))
                cited.append(dict(id=k, **{t: f[t] for t in ("frame", "strength", "mode", "relation",
                                    "object", "when", "unless", "time")}, layer=self.item(k, "joint")["layer"]))
        require(cited, ("缺用方分项", j))
        m = d.atoms[abs(x)][0]
        role = ("negative" if x < 0 else "ban" if m == "forbidden" else
                "report" if m == "reports" else "other" if kind != "direct" else
                "statement" if m in ("actual", "stated_prescription")
                else "text" if any(c["layer"] == "正文" for c in cited) else "commentary")
        if role in ("text", "commentary"):
            require(m in ("advised", "permitted"), ("另有用方语气", j))
        return dict(law=j, target=x, option=option, role=role, basis=cited)

    def _check_rows(self, rows):
        """子句分支法复判可补性。所有正见证另按原规则整批回代。"""
        d = self.d
        # 按文字收集成立的列，复查每一条触发律，包括未出现在首次推导中的来源。
        inputs = [d.background | set(r["input"]) for r in rows]
        live, hits, _ = consequences(d.laws, d.active, inputs)
        fired = [set() for _ in rows]
        for j, cols in hits.items():
            for col in cols:
                fired[col].add(j)
        good = []
        for i, row in enumerate(rows):
            require(fired[i] == set(row["fired"]), ("正向分支不全", i))
            known = inputs[i] | {d.laws[j][1] for j in row["trace"]}
            require(known == inputs[i] | {d.laws[j][1] for j in fired[i] if d.laws[j][1]},
                    ("前向推导不合", i))
            choices = {k: [x for x, b in o["members"] if i not in live[b] and i not in live[-x]
                           and x not in row["omit"]] for k, o in d.options.items() if i in live[o["trigger"]]}
            require(choices == row["available"], ("析取分支不全", i))
            witness = self.complete.solve([var(x) for x in d.background | set(row["input"])],
                                          [var(x) for x in row["omit"]])
            require((witness is not None) == (row["status"] == "model"), ("同史判定不合", row))
            if witness is None:
                d.replay_conflict(row, None)
                continue
            m = set(row["model"])
            require(legal(d.atoms, m) and d.same_fixed(m) and m.isdisjoint(row["omit"]), "见证越域")
            good.append(row)
        _audit(d.p, d.active, dict(bad=[], model=[r["model"] for r in good],
               inputs=[sorted(set(r["input"]) | d.background) for r in good]))

    def query(self, case, formula=None):
        if isinstance(case, dict) and "records" in case:
            return self.from_records(case, formula)
        d = self.d
        case = parse(case, d.atoms)
        if case["readings"] != ["joint"]:
            raise InputError("此查询固定 joint 读法和规定共同量")
        if formula is not None and (type(formula) is not str or not formula.strip()):
            raise InputError("方名应为非空字符串")
        answer = d.answer(case)
        doc = dict(format="application.library/1", case=case, formula=formula, limit=LIMIT,
                   result=answer)
        if "base" not in answer:
            return doc
        base = answer["base"]
        facts = set(base["input"])
        answer["books"] = self._books(facts, base)
        answer["family"] = fam = family(d, base)
        if not fam:
            self._check_rows([base])
            doc["result"] = d.annotate(answer)
            return doc
        known = d.background | facts | {d.laws[j][1] for j in base["trace"]}
        fired = set(base["fired"])
        must, may = set(fam["must"]), set(fam["may"])
        groups = defaultdict(list)
        for x in sorted(known - facts - d.background):
            groups[classify(d.atoms[abs(x)])].append(x)
        answer["derived"] = dict(groups)
        names = {k for k, routes in self.routes.items() if any(j in fired for j, _, _ in routes)}
        names.update(self.selectors[x] for x in facts if x in self.selectors)
        names.update(d.atoms[x][1] for x in facts if x > 0 and d.atoms[x][0] == "selected_formula")
        if formula == "*":
            names = self.keys
        elif formula:
            names.add(norm(formula))
        tests, index = [], {}
        def trial(extra):
            ids = frozenset(extra - known)
            if ids not in index:
                index[ids] = len(tests)
                tests.append(d.trial(facts | ids))
            return index[ids]

        forms = {}
        for name in sorted(names):
            records = [versions.get_version(*pair) for pair in self.recipes.get(name, ())]
            routes = []
            for j, x, option in self.routes.get(name, ()):
                d.used.add(j)
                if option is not None:
                    d.used_options.add(option)
                row = self._key(j, x, option)
                missing = set(d.laws[j][0]) - known
                need = missing | ({x} if option is not None else set())
                t = trial(need)
                ok = tests[t]["status"] == "model"
                if ok:
                    require(j in tests[t]["fired"] and x in tests[t]["model"], ("未实际触发", j, x))
                state = ("blocked" if not ok else "missing" if missing else
                         "forced" if x in must else "optional")
                require(bool(missing) == (j not in fired) and
                        (missing or (ok == (x in may))), ("方证投影不合", j))
                routes.append(dict(row, missing=sorted(missing), opposed=sorted(i for i in missing if -i in known),
                                   trial=t, status=state,
                                   versions={v["id"]: trial(need | {v["selector"]}) for v in records}))
            book_tests = []
            for v in records:
                t = trial({v["selector"]})
                rec = {k: v[k] for k in ("book", "line", "name", "title", "id", "selector", "gaps")}
                rec.update(trial=t, links={a["id"]: a["link"] for a in v["conditions"]})
                if tests[t]["status"] == "model":
                    selected = family(d, tests[t])
                    review = versions.review_version(v["book"], v["line"], v["candidate"], selected["must"])
                    require(review["matches"], ("原制本回读不合", v["id"]))
                    rec["review"] = review
                    for rows in review["reference_checks"].values():
                        for part in rows:
                            if isinstance(part, dict):
                                d.used.add(part["law"])
                book_tests.append(rec)
            forms[name] = dict(indexed=name in self.keys, routes=routes, versions=book_tests)
        answer["forms"] = forms
        answer["trials"] = tests
        positive = [(k, r) for k, f in forms.items() for r in f["routes"]
                    if r["role"] == "text" and r["status"] in ("forced", "optional")]
        available = {r["target"] for k, r in positive}
        # 真析取可以使一个方名有据而具体语气未定。求交先从整组撤去该名的全部语气。
        def avoid(xs):
            left = may - xs
            return sorted(left) if must <= left and all(left.intersection(e) for e in fam["hit"].values()) else None
        any_names = sorted({k for k, r in positive})
        answer["textual"] = dict(
            possible=any_names,
            common=[k for k in any_names if avoid({r["target"] for n, r in positive if n == k}) is None],
            no_candidate=avoid(available))
        extra = [v for answer_row in answer["answers"] for v in answer_row["tests"].values()]
        extra.extend(r["result"] for r in answer["together"])
        self._check_rows([base, *extra, *tests])
        doc["result"] = d.annotate(answer)
        return doc

    def example(self, j):
        if j not in self.d.indices or not set(self.d.laws[j][0]) <= self.givens:
            raise InputError("该律未生效或有不能直接给入的内部前件")
        need = self.d.laws[j][0]
        return dict(observations=[x for x in need if x in self.d.external],
                    assumptions=[x for x in need if x not in self.d.external])

    def coverage(self):
        """按原律逐支取完整前件。同一输入只求一次，不把命中数当作病人数。"""
        d = self.d
        entries = defaultdict(list)
        for j in d.active:
            need, head, kind, refs = d.laws[j]
            if set(need) <= self.givens:
                entries[tuple(sorted(set(need) - {d.person}))].append(j)
        counts, by_book, blocked = Counter(), {b: Counter() for b in BOOKS}, []
        batch = []
        for need, js in entries.items():
            facts = set(need)
            if not legal(d.atoms, facts | d.background):
                outcome = "invalid_binding"
            else:
                row = d.solve(facts)
                require(set(js).issubset(row["fired"]), ("给齐未触发", js))
                outcome = row["status"]
                batch.append(row)
                if outcome != "model":
                    blocked.append(dict(laws=js, reasons=row["reasons"]))
                if len(batch) >= 4096:
                    self._check_rows(batch)
                    batch.clear()
            counts[outcome] += len(js)
            for book, (_, ids) in self.books.items():
                by_book[book][outcome] += sum(j in ids for j in js)
        self._check_rows(batch)
        return dict(distinct_inputs=len(entries), active=len(d.active), laws=counts, by_book=by_book,
                    supplementary=sum(len(js) for need, js in entries.items() if set(need) - d.external),
                    internal_premises=len(d.active)-sum(counts.values()), blocked=blocked)

    def check(self):
        d = self.d
        summary = self.coverage()
        reverse = self.query({}, "*")["result"]
        pairs = [(k, r) for k, f in reverse["forms"].items() for r in f["routes"]]
        versions_seen = [v["id"] for f in reverse["forms"].values() for v in f["versions"]]
        require(sorted(versions_seen) == list(range(524)), "制本范围")
        # 由分项谓词核对全部来源。嵌套的必要判断不充作第二条用方律。
        indexed = {r["law"] for _, r in pairs}
        prescribed = {k for k, cite in self.g["citations"].items()
                      if self.g["parameters"].get(k, {}).get(
                          "selected", self.g["formulae"][cite["formula"]])["predicate"] == "prescribed"}
        expected = {j for j in d.active if d.laws[j][2] != "embedded" and
                    any(k in prescribed and bits & d.mask for k, bits in d.laws[j][3].items())}
        require(indexed == expected, ("用方律遗漏或多出", indexed ^ expected))
        for k, row in pairs:
            trial = reverse["trials"][row["trial"]]
            require((trial["status"] == "model") == (row["status"] == "missing"), "空诊不能预置方证")
            for i, t in row["versions"].items():
                together = reverse["trials"][t]
                if together["status"] == "model":
                    require(row["target"] in together["model"] and
                            any(d.atoms[abs(x)] == ["formulation", i] and x > 0 for x in together["model"]),
                            ("试接有误", i, t))
        summary.update(formula_laws=len(indexed), routes=len(pairs), roles=Counter(r["role"] for _, r in pairs),
                       same_name=Counter(r["role"] for k, r in pairs if k in self.recipes),
                       names=len(self.routes), recipe_names=len(self.recipes), overlap=len(self.routes.keys() &
                       self.recipes.keys()), versions=len(versions_seen),
                       joint_tests=Counter(reverse["trials"][t]["status"] for k, r in pairs
                                           for t in r["versions"].values()),
                       blocked_routes=[(k, r["law"]) for k, r in pairs if r["status"] == "blocked"])
        require(reverse["textual"]["no_candidate"] is not None and
                not reverse["textual"]["possible"], "无方记录被筛掉")
        for b, j in zip(("SW", "LS", "NJ", "SH", "JG", "WB", "BC"),
                        (844, 17183, 53314, 24521, 29185, 36887, 47587)):
            r = self.query(self.example(j))["result"]
            require(j in r["base"]["fired"] and j in r["books"][b]["own"]["fired"] and
                    d.laws[j][1] in r["family"]["must"], ("分书与联合", b, j))
            if b == "JG":
                require(not r["textual"]["possible"] and any(
                    z["role"] == "statement" and z["status"] == "forced"
                    for z in r["forms"]["栝蒌桂枝汤"]["routes"]), "陈述成了许可")
            if b == "WB":
                require(r["textual"] == dict(possible=["安宫牛黄丸", "紫雪丹之属"],
                                              common=[], no_candidate=None), "析取被压成单方或可不选")
            if b == "SH":
                require(r["textual"]["common"] == [norm("桂枝汤")] and len(
                    r["forms"][norm("桂枝汤")]["versions"]) == 4, "同名制本未分开")
        absent = self.query({"observations": [721, 7549, 23872, 34120], "ask": [35114]},
                            "桂枝汤")["result"]
        require(not absent["textual"]["possible"] and "positive" in absent["answers"][0]["feasible"]
                and any(r["law"] == 24521 and r["missing"] == [34927] for r in
                        absent["forms"][norm("桂枝汤")]["routes"]), "可补不能充作已有依据")
        prescribed = self.query({"observations": [35121]})["result"]
        selected = prescribed["forms"][norm("桂枝汤")]["versions"]
        require(not prescribed["textual"]["possible"] and
                [v["selector"] for v in selected if prescribed["trials"][v["trial"]]["status"] == "model"]
                == [35121], "制本冒充指征或同一方次误合多本")
        conflict = self.query(self.example(38735))["result"]
        require(conflict["family"] is None and conflict["base"]["core"]["full"]["drop_input"]
                and "forms" not in conflict, "无解诊仍可选方")
        history = records.example_numbered()
        answer = self.query(history)
        require(answer["normalized"]["observations"] == [-6434, 3289, 38743] and
                set(answer["result"]["textual"]["common"]) ==
                {norm(n) for n in ("四逆辈", "麻黄汤", "桂枝汤")}, "当诊有号记录")
        history["records"][1]["known"] = 3
        later = self.query(history)
        require(later["normalized"]["observations"] == [3289, 38743] and
                norm("桂枝汤") not in later["result"]["textual"]["common"], "借用后来获知的不渴")
        summary["reviewed_inputs"] = len(self.assessment)
        return summary


def brief(doc):
    r = doc["result"]
    if r["status"] == "invalid_input":
        return r
    if r["status"] != "model":
        return dict(status=r["status"], reasons=r["base"]["reasons"],
                    minimal=r["base"]["core"]["full"]["proof"]["input"])
    forms = {}
    for name, f in r["forms"].items():
        rows = [dict(law=x["law"], target=x["target"], role=x["role"], status=x["status"],
                     missing=x["missing"]) for x in f["routes"] if x["status"] != "missing" or doc["formula"]]
        if rows or doc["formula"]:
            forms[name] = dict(indexed=f["indexed"], routes=rows, versions=[
                [v["book"], v["line"], r["trials"][v["trial"]]["status"]] for v in f["versions"]])
    view = dict(status=r["status"], derived={k: [[i, r["atoms"][abs(i)]] for i in ids]
                 for k, ids in r["derived"].items()}, textual=r["textual"],
                forms=forms, limit=LIMIT)
    if "evidence" in doc:
        view["evidence"] = doc["evidence"]
    return view


def decode(value):
    return json.loads(sys.stdin.read() if value == "-" else value, object_pairs_hook=unique)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    which = ap.add_mutually_exclusive_group()
    which.add_argument("--check", action="store_true", help="核对生效律中可直接给齐的前件、用方路径及制本")
    which.add_argument("--case", help="有号单诊或带来源记录的 JSON，减号从标准输入读")
    which.add_argument("--rule", type=int, help="用该生效律的全部外给前件作设例")
    ap.add_argument("--formula", help="追加指定方名的反查，* 查所有方证及制本")
    ap.add_argument("--brief", action="store_true", help="仅显示摘要，不作核对凭证")
    ap.add_argument("--verify", metavar="-", choices=["-"], help="由标准输入读完整结果并对照原问题核验")
    args = ap.parse_args()
    if args.check and (args.formula or args.verify or args.brief):
        ap.error("--check 单独使用")
    if args.verify and (args.case == "-" or args.brief):
        ap.error("核对时可另给 --case JSON 或 --rule，标准输入保留给待核结果")
    if not (args.check or args.case or args.formula or args.rule is not None or args.verify):
        ap.error("请用 --case、--rule、--formula、--verify 或 --check")
    proof = decode(args.verify) if args.verify else None
    if args.verify and (type(proof) is not dict or "case" not in proof or "formula" not in proof):
        raise ValueError("缺少查询原问题")
    lib = Library()
    if args.check:
        out = lib.check()
    else:
        case = (lib.example(args.rule) if args.rule is not None else decode(args.case) if args.case
                else proof["case"] if args.verify else {})
        name = args.formula if args.formula is not None or not args.verify else proof["formula"]
        out = lib.query(case, name)
        if args.verify:
            require(out["result"]["status"] != "invalid_input", "原问题不在输入域")
            # JSON 的对象键为字符串。保留数、布尔与数组顺序的区别。
            expected = json.loads(json.dumps(out, ensure_ascii=False))
            require(json.dumps(expected, sort_keys=True) == json.dumps(proof, sort_keys=True),
                    "与原题重建的结论、范围、见证或依据不合")
            out = dict(verified=True, status=out["result"]["status"], limit=LIMIT)
        elif args.brief:
            out = brief(out)
    print(json.dumps(out, ensure_ascii=False))


if __name__ == "__main__":
    try:
        main()
    except ValueError as exc:
        sys.exit(str(exc))
