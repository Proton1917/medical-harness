"""从既有本草分项、方文及用药解释反查。所有“入选”只针对所指文献问题。"""
import argparse
import json
import re
import sys
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
TOOLS = Path(__file__).resolve().parents[1]
if str(TOOLS) not in sys.path:
    sys.path.insert(0, str(TOOLS))


def require(test, message):
    if not test:
        raise ValueError(message)


@lru_cache(None)
def lines(book):
    return (ROOT / "corpus" / (book + ".txt")).read_text(encoding="utf8").splitlines()


# 第四条自注与方论。所指药位按原方从一计，合称不拆成单药。
def wu_roles():
    rows = []
    for recipe, line, method, formula, names, descriptions in (
        (0, 100, "辛温解肌", "桂枝汤", ("桂枝", "芍药", "炙甘草", "生姜", "大枣"), (
            (6, (1,), "解肌", "桂枝本為解肌，且桂枝芳香化濁，"),
            (7, (1,), "芳香化浊", "桂枝本為解肌，且桂枝芳香化濁，"),
            (8, (2,), "收阴敛液", "芍藥收陰斂液，"),
            (9, (3,), "败毒和中", "甘草敗毒和中、"),
            (10, (4, 5), "调和营卫", "薑、棗調和營衛，"))),
        (1, 103, "辛凉平剂", "银翘散",
         ("连翘", "银花", "苦桔梗", "薄荷", "竹叶", "生甘草", "芥穗", "淡豆豉", "牛蒡子"), (
            (84, (2, 7), "散热解毒", "加銀花辛涼，芥穗芳香，散熱解毒；"),
            (86, (9,), "润肺", "牛蒡子辛平潤肺，解熱散結，除風利咽；"),
            (87, (9,), "解热散结", "牛蒡子辛平潤肺，解熱散結，除風利咽；"),
            (88, (9,), "除风利咽", "牛蒡子辛平潤肺，解熱散結，除風利咽；"))),
    ):
        text = lines("温病条辨")
        slots = text[line - 1].split("　")
        origin, section = (98, 13) if recipe == 0 else (105, 20)
        require(len(names) == len(slots), formula)
        for i, positions, effect, quote in descriptions:
            require(quote in text[origin - 1], quote)
            rows.append(dict(method=method, formula=formula, recipe=recipe,
                             members=tuple(names[j-1] for j in positions), positions=positions,
                             slots=tuple(slots[j-1] for j in positions), effect=effect,
                             relation="目的" if i == 84 else "作用", line=origin, quote=quote,
                             source=f"WB01A.{section}@{i}", slot_line=line))
    return tuple(rows)


LEFT = ("甘草", "炙甘草", "生甘草", "甘草节")
RIGHT = ("甘遂", "大戟", "芫花", "海藻")


def screening(names):
    """只收同一主列的规范药目。未列的别名与异制品不进这个检索。"""
    return [dict(left=a, right=b, positions=(i, j), relation="相反",
                 evidence="《本草经集注》序录下甘草条与《本草备要》草部甘草条",
                 quote="反甘遂、大戟、芫花、海藻。", prohibition="BC000.8@27",
                 status="同列待核，部位、制法、剂量及禁令适用性未定")
            for i, a in enumerate(names, 1) if a in LEFT
            for j, b in enumerate(names, 1) if b in RIGHT]


def compatibility(kind, toxic=None, needs_control=None):
    """序录的有毒、宜制指本次合和前提。未记不能触发“不尔”。"""
    labels = ("单行", "相须", "相使", "相畏", "相恶", "相反", "相杀")
    refs = [15 + labels.index(kind)]
    if kind in ("相畏", "相杀"):
        other = int(kind == "相杀")
        for offset, value in enumerate((toxic, needs_control)):
            if value is False:
                refs.append(30 + 2 * other + offset)
        if len(refs) > 1:
            answer = "禁"
        elif toxic is True and needs_control is True:
            answer = "可"
            refs.append(28 + other)
        else:
            answer = "条件未齐"
    elif kind == "单行":
        answer = "列有"
    else:
        refs.append({"相须": 24, "相使": 25, "相恶": 26, "相反": 27}[kind])
        answer = "宜" if kind in ("相须", "相使") else "禁"
    return dict(relation=kind, status=answer, sources=[f"BC000.8@{i}" for i in refs],
                inputs={"有毒": toxic, "宜制": needs_control}, specified_pair=None)


INCLUDED = ("风温", "温热", "温疫", "冬温")
EXCEPT = ("温毒", "暑温", "湿温", "温疟")
WARM, COOL, WHITE, ORGAN = "辛温解肌", "辛凉平剂", "收阴", "温脏"
METHODS = (WARM, COOL, WHITE, ORGAN, "治热", "治寒")


def candidates(method, yes=(), no=()):
    """只在同一已对齐的决定上筛选。先筛方证，再核原方药位与条件变法。"""
    yes, no = set(yes), set(no)
    require(not (yes & no), f"同一输入正反相抵 {sorted(yes & no)}")
    require(method in (WARM, COOL, WHITE, ORGAN), method)
    need, rejected, refs = [], [], []
    if method in (WARM, COOL):
        if not yes.intersection(INCLUDED):
            (rejected if no.issuperset(INCLUDED) else need).append("风温、温热、温疫、冬温至少一项")
        need.extend("明确排除" + x for x in EXCEPT if x not in no and x not in yes)
        rejected.extend(x + "不在此例" for x in EXCEPT if x in yes)
        refs = [f"WB01A.12@{i}" for i in (4, 5, 6, 7)]
    result = []

    def add(members, role, conditions, evidence, *, blocked=(), detail=None):
        missing, contrary, sources = need[:], rejected[:], refs + list(evidence)
        for x in conditions:
            if x in no:
                contrary.append("明否" + x)
            elif x not in yes:
                missing.append(x)
        for reason, trigger, source in blocked:
            sources.append(source)
            if all(x in yes for x in trigger):
                contrary.append(reason)
            elif trigger != conditions and all(x not in no for x in trigger):
                missing.append("核实是否" + "且".join(trigger))
        if contrary:
            status = "排除"
        elif missing:
            status = "条件未齐"
        elif role is None:
            status = "作用资料不足"
        else:
            status = "有据入选"
        result.append(dict(method=method, members=members, effect=role, status=status,
                           required=conditions, missing=missing, contrary=contrary, sources=sources,
                           scope=detail, modern_identity=None, clinical_safety=None))

    if method == ORGAN:
        guards = ("自利", "腹满", "小便清长", "脉濡而小")
        refs = [f"WB02K.43@{i}" for i in (5, 6, 7, 8)] + [f"WB02K.44@{i}" for i in (1, 2, 3)]
        for i, name in enumerate(("人参", "甘草", "茯苓", "厚朴"), 4):
            drop = (("本条去甘守", guards, f"WB02K.44@{i}"),) if i < 6 else ()
            add((name,), "甘守" if drop else "通运", guards, () if drop else (f"WB02K.44@{i}",),
                blocked=drop, detail="中焦九十四条，从附子理中汤到加减附子理中汤，仅问此处去加。")
        return result
    if method == WHITE:
        add(("白芍",), "收阴", ("虚热",), ("WB05B.8@8",),
            blocked=(("虚寒不可用", ("虚寒",), "WB05B.8@5"),), detail="《产后不可用白芍辨》吴氏取舍")
        return result
    if method == WARM:
        guards = ("太阴", "初起", "恶风寒")
        refs += ["WB01A.12@1", "WB01A.13@22", "WB01A.13@23", "WB01A.13@4"]
    else:
        guards = ("太阴", "但热", "不恶寒", "渴")
        refs += ["WB01A.12@2", "WB01A.12@3"]
    for row in wu_roles():
        if row["method"] == method:
            exclude = (("衄去芥穗", ("衄",), "WB01A.19@19"),) if "芥穗" in row["members"] else ()
            add(row["members"], row["effect"], guards, (row["source"],), blocked=exclude, detail=row)
    if method == COOL:
        for members, role, extra, ids in (
            (("藿香", "郁金"), "护膻中", ("胸膈闷",), (15, 16)),
            (("杏仁",), "利肺气", ("咳",), (21,)),
            (("细生地", "麦冬"), "保津液", ("二三日", "病犹在肺", "热渐入里"), (22,)),
            (("知母", "黄芩", "栀子", "麦冬", "细生地"), "合化阴气",
             ("再不解或小便短", "承接麦地"), (23, 24)),
        ):
            exclude = (("初起去黄芩", ("初起",), "WB01A.20@80"),) if "黄芩" in members else ()
            add(members, role, guards + extra, [f"WB01A.19@{n}" for n in ids], blocked=exclude,
                detail="银翘散方后，另给该阶段仍属本方范围的前提。用量与同时加减另审。")
        for member, n in (("连翘", 1), ("苦桔梗", 5), ("薄荷", 7), ("竹叶", 9), ("生甘草", 11), ("淡豆豉", 15)):
            add((member,), None, guards, [f"WB01A.18@{n}"],
                detail="主列有此药位，本方论未单列其作用。衄去豆豉与淡豆豉的对应另核。")
    return result


class Materia:
    """以药条、主体范围和主体名为键。目录异名、附名、条末来源各列一栏。"""

    def __init__(self, doc=None):
        from lookup import drugs, read_document
        from unified_herb_action import records, selected
        from unified_recipes import catalogue
        if doc is None:
            doc = read_document()
        g = doc["global"]
        self.raw = drugs(doc)
        self.fields = records(doc, self.raw)
        self.forms, self.traits = catalogue(doc)
        self.recipes = g["recipes"]
        self.sources = {}
        self.declarations = {}
        self.entries = defaultdict(dict)
        self.endnotes = defaultdict(list)
        self.facts = {}
        self.index = defaultdict(list)
        self.readings = {r["id"]: r for r in doc["research"]["readings"]}
        directory = []
        for loc in doc["research"]["locations"]:
            book = loc["key"][:2]
            if book not in ("BC", "WB", "JG", "SH"):
                continue
            for i in loc["items"]:
                ref = i["id"]
                require(loc["text"][i["start"]:i["end"]] == i["quote"], ref)
                self.sources[ref] = (loc, i, g["citations"][ref])
                if book != "BC":
                    continue
                if i["relation"] == "目录所属":
                    directory.append(ref)
                if loc["role"] != "药文":
                    continue
                n = int(loc["clause"])
                f = selected(g, i)
                self.facts[ref] = f
                a = f["args"]
                if "dependent_scope" in a:
                    self.declarations[n, a["dependent_scope"], a["dependent"]] = ref
                if a["scope"] in ("source", "source_unspecified", "unresolved"):
                    self.endnotes[n].append(ref)
            if book == "BC" and loc["role"] in ("药文", "药名"):
                self.entries[int(loc["clause"])][loc["role"]] = loc
        self.main = {n: (n, s, b) for n, s, b in self.fields if s == "main"}
        self.directory = dict(enumerate(directory, 1))
        self.search_names = defaultdict(set)
        self.by_ref = defaultdict(set)
        self.keys_by_name = defaultdict(set)
        for key, items in self.fields.items():
            n, s, b = key
            self.keys_by_name[b].add(key)
            if s == "main":
                names = self.entries[n]["药名"]["items"]
                self.search_names[key].update((self.raw[n]["title"], self.raw[n]["display"],
                                               self.raw[n]["main"]["name"]))
                self.search_names[key].update(i["object"] for i in names if i["relation"] == "本条异称")
                for ref in [self.directory[n], *(i["id"] for i in names)]:
                    self.by_ref[ref].add(key)
            elif n != 216:
                dep = items[0][1]["args"]["dependent"]
                decl = self.declarations[n, s, dep]
                self.by_ref[decl].add(key)
                self.search_names[key].add(dep)
            for i, f in items:
                self.by_ref[i["id"]].add(key)
                if f["relation"] in ("原称", "别名"):
                    self.search_names[key].add(f["object"][1])
        for j, (_, slots) in enumerate(self.forms):
            for p, ((name, role), amounts, proc) in enumerate(slots, 1):
                self.index[name].append((j, p))

    def evidence(self, ref):
        loc, item, cite = self.sources[ref]
        row = dict(id=ref, book=loc["book"], chapter=loc["chapter"], clause=loc["clause"],
                   line=loc["line"], layer=item["layer"], quote=item["quote"],
                   relation=item["relation"], mode=item["mode"], subject=item["subject"],
                   object=item["object"], conditions=item["conditions"], unless=item["exceptions"],
                   time=item["time"], use=cite["use"], laws=cite.get("laws", []))
        if ref in self.facts:
            row["formal"] = self.facts[ref]
            if item["relation"] == "毒性":
                row["object"] = self.toxicity(self.facts[ref])
        return row

    @staticmethod
    def toxicity(f):
        a = f["args"]
        return f["object"][1] if a["positive"] else "无毒"

    def values(self, key, field):
        return [self.toxicity(f) if field == "毒性" else f["object"][1]
                for i, f in self.fields[key] if f["relation"] == field]

    def match(self, name=None, **criteria):
        for key in self.fields:
            if name and name not in {str(key[0]), key[2]} | self.search_names[key]:
                continue
            if all(not value or value in self.values(key, field) for field, value in criteria.items()):
                yield key

    def record(self, key, detail=True):
        n, s, b = key
        loc = self.entries[n]["药文"]
        out = dict(number=n, scope=s, bearer=b, line=loc["line"], chapter=loc["chapter"],
                   aliases=self.values(key, "别名"), title=self.raw[n]["title"],
                   search_terms=sorted(self.search_names[key] | {b}),
                   flavor=self.values(key, "味"), nature=self.values(key, "性"),
                   toxicity=self.values(key, "毒性") or None, habitat=self.values(key, "产地与环境"),
                   procedures=self.values(key, "制法与用法"), pairings=self.values(key, "配伍"),
                   effects=self.values(key, "功效"), indications=self.values(key, "主治"),
                   harvest=None, modern_identity=None, clinical_safety=None,
                   text_status="可用" if self.values(key, "功效") and self.values(key, "主治") else
                               "部分可用" if self.values(key, "功效") or self.values(key, "主治") else "待考",
                   scope_limit="按本主体功效与主治两栏计，缺栏不推否定。")
        if detail:
            out.update(text=loc["text"], title_text=self.entries[n]["药名"]["text"],
                       directory=self.evidence(self.directory[n]),
                       sources=[self.evidence(i["id"]) for i, f in self.fields[key]],
                       unattributed_to_subject=[self.evidence(ref) for ref in self.endnotes[n]],
                       readings=[self.readings[c] for c in loc["readings"]],
                       same_name_slots=self.index.get(b, ()))
            if s != "main" and n != 216:
                dep = self.fields[key][0][1]["args"]["dependent"]
                out["declaration"] = self.evidence(self.declarations[n, s, dep])
        return out

    def recipe(self, j):
        require(0 <= j < len(self.forms), "制本序号须在 0 至 523")
        name, slots = self.forms[j]
        raw = self.recipes[j]
        rows = []
        for p, ((herb, role), amounts, proc) in enumerate(slots, 1):
            matches = sorted(self.keys_by_name.get(herb, ()))
            rows.append(dict(position=p, term=raw["members"][p-1], name=herb, role=role,
                             amounts=amounts, processing=proc, same_name=matches,
                             textual_toxicity=[self.values(k, "毒性") or None for k in matches],
                             transfer=None, modern_identity=None, clinical_safety=None))
        warnings = screening([x["name"] if x["role"] == "member" else None for x in rows])
        refs = dict.fromkeys(raw["clauses"])
        if j == 221:
            refs["JG12A.25@15"] = None
        other = [self.evidence(ref) for ref in refs
                 if self.sources[ref][1]["relation"] in ("禁忌", "异读", "采期")]
        return dict(recipe=j, name=name, occurrences=raw["occurrences"], slots=rows,
                    pairing_review=warnings, annotations=other,
                    limit="只按同名定位。不同部位、辅料、方后禁忌与去药不并入主列，制品毒性未作转用。")

    def reverse(self, ref):
        require(ref in self.sources, f"没有分项 {ref}")
        loc, item, cite = self.sources[ref]
        records = sorted(self.by_ref[ref])
        if loc["key"].startswith("BC") and loc["role"] == "药文" and not records:
            require(ref in self.endnotes[int(loc["clause"])], ref)
        recipes = [j for j, r in enumerate(self.recipes) if ref in r["clauses"] or
                   any(loc["key"] in o["locations"] for o in r["occurrences"])]
        roles = [r for r in wu_roles() if ref == r["source"] or
                 (r["recipe"] in recipes and item["quote"] in r["slots"])]
        decisions = []
        for method in (WARM, COOL, WHITE, ORGAN):
            for r in candidates(method):
                if ref in r["sources"]:
                    decisions.append((method, r["members"], r["effect"]))
        if ref in ("BC000.13@1", "BC000.13@2"):
            decisions.append(("治寒" if ref.endswith("@1") else "治热", item["object"]))
        if ref == "BC000.8@27":
            decisions.append(("相反", "须另据后出本草核对药对"))
        return dict(evidence=self.evidence(ref), subjects=records, recipes=recipes, roles=roles,
                    related_decisions=decisions, source_text=loc["text"], readings=loc["readings"],
                    same_name_slots=[(k, self.index.get(k[2], ())) for k in records],
                    limit="决策列指涉及的文献路径，未断这些条件在本诊已满足。")

    def differential(self, a=5, b=70):
        from unified_herb_action import note, profile
        left, right = [self.fields[self.main[n]] for n in (a, b)]
        values = [{note(f): i["id"] for i, f in items if f["relation"] in ("主治", "功效")}
                  for items in (left, right)]
        da, db = [sorted(v[x] for x in v.keys() - w.keys()) for v, w in (values, values[::-1])]
        return dict(subjects=(self.main[a], self.main[b]), traits=(profile(left)[:3], profile(right)[:3]),
                    left_only=da, right_only=db,
                    extra_if_records_differ=1 if da or db else None,
                    two_sided_positive_minimum=2 if da and db else None,
                    limit="限定两主体，问主治或功效的完整分项是否有记载。未列不构成实际作用的反证。")

    def selection(self, method, yes, no, herb=None, broad=False):
        require(not set(yes).intersection(no), "同一输入正反相抵")
        if method in ("治热", "治寒"):
            cold = method == "治热"
            condition, standard = ("热", ["寒"]) if cold else ("寒", ["热"])
            if broad:
                standard += ["微寒", "小寒"] if cold else ["大热"]
            ref = "BC000.13@2" if cold else "BC000.13@1"
            rows = []
            for k in self.match(herb):
                cites = [i["id"] for i, f in self.fields[k]
                         if f["relation"] == "性" and f["args"]["quality"] in standard]
                if not cites and herb is None:
                    continue
                rows.append(dict(subject=k, sources=[ref, *cites], nature=self.values(k, "性"),
                                 status="排除该前件" if condition in no else
                                        "条件未齐" if condition not in yes else
                                        "药类假设入选" if cites else "缺少该归类依据",
                                 toxicity=self.values(k, "毒性") or None, modern_identity=None))
            return dict(standard=standard, rule=self.evidence(ref), rows=rows,
                        limit="仅试设药性与药类的对应。各随其宜的条件、制品与用药资格未定。")
        rows = [r for r in candidates(method, yes, no) if not herb or herb in r["members"]]
        for r in rows:
            r["citations"] = [self.evidence(ref) for ref in r["sources"]]
            r["same_name"] = {h: sorted(self.keys_by_name.get(h, ())) for h in r["members"]}
            r["materia_status"] = {h: "仅同名待考" if names else "本草同名资料不足"
                                   for h,names in r["same_name"].items()}
            r["remaining"] = ["同一制品与基原", "量比、制法和服法", "整方配伍及实际安全性"]
            if r["effect"] is None:
                r["remaining"].append("此药位的单独作用")
        return dict(method=method, rows=rows,
                    limit="范围限所列方论。单个药位只承担本项，主列未说明的作用不作推断。")


def pair_audit(m):
    """按主列重建外书三方。判定只对四个有外书明文的药对及本次指定的部位变式。"""
    lean = (ROOT / "formal/MedicalHarness/Unified/Materia.lean").read_text(encoding="utf8")

    def read(name):
        match = re.search(r"^def " + name + r" := (\[[^\]]*\])", lean, re.M)
        require(match, name)
        return json.loads(match[1])

    require(tuple(read("tao")) == RIGHT and set(read("wang")) == set(RIGHT), "两家相反药目")
    external = {}
    for k, name in (("jade", "海藻玉壶汤"), ("firm", "通气散坚丸"), ("amber", "琥珀黑龙丹")):
        terms = read(k)
        external[name] = dict(terms=terms, exact="甘草" in terms and "海藻" in terms,
                              review=screening(["甘草节" if t == "甘草節" else t for t in terms]))
    require([x["exact"] for x in external.values()] == [False, True, False], "方歌、主列与洗药")
    require(m.values(m.main[5], "毒性") == m.values(m.main[158], "毒性") == ["无毒"], "两味记无毒")
    found = [j for j in range(len(m.forms)) if m.recipe(j)["pairing_review"]]
    require(found == [221], found)
    half = m.recipe(221)
    require(half["annotations"][-1]["object"] == "一本作无" and
            ("preparation", "炙") in half["slots"][3]["processing"], "甘草异读")
    omitted = screening([s["name"] for s in half["slots"] if s["name"] != "甘草"])
    require(not omitted and not m.recipe(222)["pairing_review"], "去甘草读与十枣汤")
    # 同次处置下，许可与禁令分成两个命题。相斥只在显式加入时有效。
    labels = ("方证俱全", "方文作最终许可", "同剂主列", "相反明文", "勿用作最终禁止",
              "左端承接", "右端承接", "许可禁止相斥")
    losses, witnesses = [], {}
    for switches in product((False, True), repeat=len(labels)):
        models = [(p, f) for p, f in product((False, True), repeat=2)
                  if (p or not all(switches[:2])) and (f or not all(switches[2:7]))
                  and not (p and f and switches[7])]
        if not models:
            losses.append(switches)
        if sum(switches) == len(labels)-1:
            witnesses[labels[switches.index(False)]] = models[0]
    require(losses == [(True,) * len(labels)] and len(witnesses) == 8, "许可与禁止")
    return dict(scope="三书524处制本主列，另取《外科正宗》卷二瘿瘤论三方。",
                cited_pairs=RIGHT, hits=found, primary=half, omit_licorice=omitted,
                reference=m.evidence("BC000.8@27"), external=external,
                incompatible_assumptions=labels, switch_count=2**len(labels),
                withdrawn_witnesses_permission_and_prohibition=witnesses,
                limit="相反据两部后出本草。八项同取为强读法，任撤一项有相容见证。不从同列推安全。")


def check(m):
    from unified_herb_action import answers, profile
    require(len(m.directory) == len(m.main) == len(m.entries) == 365, "条目数")
    require(len(m.declarations) == 80 and len(m.fields) == 446, "附物数")
    covered = set()
    status, toxicity = defaultdict(Counter), defaultdict(Counter)
    for n, key in m.main.items():
        r = m.raw[n]
        require(m.entries[n]["药名"]["text"] == r["ordinal"] + "　" + r["title"] and
                m.entries[n]["药文"]["line"] == r["line"]+1 and
                m.sources[m.directory[n]][1]["subject"] == key[2], (n, "题名、目录、主体"))
        require(profile(m.fields[key])[:3] == m.traits[key[2]], key)
    for k in m.fields:
        row = m.record(k)
        group = "主药" if k[1] == "main" else "附属"
        status[group][row["text_status"]] += 1
        toxicity[group][(row["toxicity"] or ["未记"])[0]] += 1
        for item in row["sources"]:
            ref = item["id"]
            require(k in m.by_ref[ref] and ref not in covered, ref)
            covered.add(ref)
        require(row["modern_identity"] is None and row["clinical_safety"] is None, k)
    extra = {ref for rows in m.endnotes.values() for ref in rows}
    require(len(extra) == 43 and covered.isdisjoint(extra) and covered | extra == set(m.facts), "分项归属")
    require(toxicity["主药"] == {"无毒":277, "有毒":58, "有小毒":16, "有大毒":8, "未记":6}
            and toxicity["附属"] == {"无毒":10, "未记":71}, "毒性归属")
    require(status["主药"] == {"可用":288, "部分可用":77} and
            status["附属"] == {"可用":20, "部分可用":53, "待考":8}, "双栏覆盖")
    require(not m.values((53,"part","旋花的根"), "毒性") and
            m.values((121,"state","干姜的生者"), "性") == ["微温"] and
            m.values(m.main[121], "性") == ["温"], "部位与生制")
    require(m.evidence("BC079.4@20")["conditions"] == ["覆麻黄"] and
            set(m.match("小草")) == {(21, "part", "远志的叶")}, "合用条件及别名")
    ans, division = answers(m.fields)
    effect = set(m.match(功效="利小便"))
    symptom = set(m.match(主治="小便不利"))
    require(len(effect) == 14 and {k[0] for k in symptom} == {61,357} and effect.isdisjoint(symptom),
            "主治与功效")
    d = m.differential()
    same = [k for k in m.match(味="甘", 性="平", 毒性="无毒")
            if k[1] == "main" and profile(m.fields[k])[:3] == d["traits"][0]]
    require(len(same) == 43 and d["traits"][0] == d["traits"][1]
            and "BC001.11@13" in d["left_only"] and "BC064.14@16" in d["right_only"]
            and all(not (ans["合看"][x] <= ans["合看"][y]) for x in same for y in same if x != y),
            "甘平无毒同组鉴别")
    slots = [s for j in range(len(m.forms)) for s in m.recipe(j)["slots"]]
    roles = Counter(s["role"] for s in slots)
    linked = Counter(k[1] for s in slots if s["role"] == "member" for k in s["same_name"])
    require(roles == {"member":2749,"coating":1,"removed":1} and linked == {"main":1577,"associated":12},
            (roles, linked))
    require(all(s["transfer"] is None for s in slots) and
            sum(t == "harvest" for s in slots for t,v in s["processing"]) == 3, "采期与毒性")
    for r in wu_roles():
        e = m.evidence(r["source"])
        require((e["quote"],e["line"],e["relation"],e["object"]) ==
                (r["quote"],r["line"],r["relation"],r["effect"]), r)
        require(all(m.recipes[r["recipe"]]["members"][j-1] == term and
                    m.forms[r["recipe"]][1][j-1][0] == (name, "member")
                    for j,term,name in zip(r["positions"], r["slots"], r["members"])), r)
    for method, yes, no, count in (
        (WARM, ("太阴", "风温", "初起", "恶风寒"), EXCEPT, 5),
        (COOL, ("太阴", "风温", "但热", "不恶寒", "渴"), EXCEPT + ("衄",), 4),
        (WHITE, ("虚热",), ("虚寒",), 1),
        (ORGAN, ("自利", "腹满", "小便清长", "脉濡而小"), (), 2),
    ):
        test = m.selection(method, yes, no)["rows"]
        require(sum(r["status"] == "有据入选" for r in test) == count, method)
        for x in yes:
            require(not any(r["status"] == "有据入选" for r in candidates(method, set(yes)-{x},no)), x)
        if method == ORGAN:
            require({r["members"][0] for r in test if r["status"] == "有据入选"} ==
                    {s["name"] for s in m.recipe(454)["slots"]} & {"人参","甘草","茯苓","厚朴"}
                    == {"茯苓", "厚朴"}, "温脏加去")
        if method == COOL:
            require(candidates(method, (*yes, "衄"), EXCEPT)[0]["status"] == "排除"
                    and candidates(method, yes, EXCEPT)[0]["status"] == "条件未齐", "衄去芥穗")
        if method == WARM:
            for x in EXCEPT:
                require(all(r["status"] == "条件未齐" for r in candidates(method, yes, set(no)-{x}))
                        and all(r["status"] == "排除" for r in candidates(method, (*yes,x), set(no)-{x})), x)
    require(candidates(WHITE, ("虚寒",))[0]["status"] == "排除", "白芍虚寒")
    require(m.reverse("WB01A.13@9")["roles"][0]["members"] == ("炙甘草",) and
            m.reverse("BC001.11@13")["subjects"] == [m.main[5]] and
            m.reverse("JG12A.25@15")["recipes"] == [221], "分项反查")
    for method, strict, broad in (("治热",101,129), ("治寒",0,1)):
        require([len(m.selection(method, (method[-1],), (), broad=x)["rows"])
                 for x in (False, True)] == [strict,broad], method)
    # 从序录分项按条件与明否独立回读配伍判断。
    trials = 0
    for n in range(15,22):
        kind = m.evidence(f"BC000.8@{n}")["object"]
        for a,b in product((None,False,True), repeat=2):
            verdict = compatibility(kind,a,b)
            inputs = verdict["inputs"]
            triggers = [e for i in range(24,34) for e in [m.evidence(f"BC000.8@{i}")]
                        if e["object"] == kind and all(inputs[c] is True for c in e["conditions"])
                        and all(inputs[c] is False for c in e["unless"])]
            require([e["id"] for e in triggers] == verdict["sources"][1:] and
                    all(e["mode"] == verdict["status"] for e in triggers), verdict)
            trials += 1
    pairs = pair_audit(m)
    counts = Counter(f["relation"] for f in m.facts.values())
    return dict(subjects=len(m.fields), scopes=Counter(k[1] for k in m.fields), items=len(m.facts),
                source_only=len(extra), fields=counts, statuses=status, toxicity=toxicity, division=division,
                same_profile=len(same), differential=(len(d["left_only"]),len(d["right_only"])),
                roles=roles, linked=linked, wu_roles=len(wu_roles()), pairing_trials=trials,
                pairing_hits=pairs["hits"], switch_trials=pairs["switch_count"])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    group = p.add_mutually_exclusive_group()
    group.add_argument("--check", action="store_true", help="重算分母，核对分项、方文和撤项结果")
    group.add_argument("--source", help="按原分项标识回查")
    group.add_argument("--recipe", type=int, help="制本号，从 0 起")
    group.add_argument("--compare", type=int, nargs=2, metavar=("A", "B"), help="比较两条主药")
    group.add_argument("--method", choices=METHODS)
    group.add_argument("--pairing", choices=("单行","相须","相使","相畏","相恶","相反","相杀"))
    group.add_argument("--pairs", action="store_true", help="主列同用与禁例")
    p.add_argument("--yes", nargs="+", default=[], help="同次明确肯定的条件")
    p.add_argument("--no", nargs="+", default=[], help="同次明确否定的条件")
    p.add_argument("--broad", action="store_true", help="寒药再纳微寒小寒，热药再纳大热")
    p.add_argument("--herb", help="条号、原题、主体名或别名。配合治法时仅按所指药位名")
    p.add_argument("--brief", action="store_true", help="本草查询略去逐项证据")
    filters = dict(effect="功效", indication="主治", nature="性", flavor="味", toxicity="毒性",
                   habitat="产地与环境", procedure="制法与用法", pairing_text="配伍")
    for key, title in filters.items():
        p.add_argument("--"+key.replace("_","-"), help=title+"分项原有简体显示值")
    args = p.parse_args()
    criteria = {field: getattr(args, key) for key, field in filters.items() if getattr(args, key)}
    if (args.yes or args.no) and not (args.method or args.pairing):
        p.error("请指定治法或配伍关系")
    if args.broad and args.method not in ("治热", "治寒"):
        p.error("扩充归类仅用于治热、治寒")
    if criteria and args.method:
        p.error("本草分项检索与方论选药分别查询")
    if set(args.yes) & set(args.no):
        p.error("同一条件有相反输入")
    m = Materia()
    if args.check:
        result = check(m)
    elif args.source:
        result = m.reverse(args.source)
    elif args.recipe is not None:
        result = m.recipe(args.recipe)
    elif args.compare:
        require(all(x in m.main for x in args.compare), "主药条号为 1 至 365")
        result = m.differential(*args.compare)
    elif args.pairs:
        result = pair_audit(m)
    elif args.pairing:
        def sign(x):
            return True if x in args.yes else False if x in args.no else None
        result = compatibility(args.pairing, sign("有毒"), sign("宜制"))
        result["citations"] = [m.evidence(s) for s in result["sources"]]
    elif args.method:
        result = m.selection(args.method, args.yes, args.no, args.herb, args.broad)
    else:
        result = [m.record(k, not args.brief) for k in m.match(args.herb, **criteria)]
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
