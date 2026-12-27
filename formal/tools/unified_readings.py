"""只读核验。按同一赋值连接未决案、计量、方本和完整有据联合表。"""
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path

import global_document
import global_named
import global_witness
from global_ledger import require
from global_solver_trials import _solve

ROOT = Path(__file__).resolve().parents[2]
COORDS = ("BC.115.site1", "BC.215.word1", "JG.2428.reading", "JG.2947.reading",
          "JG.3247.reading", "NJ.249.1", "SWB.1161.b", "SWB.1395.b", "WBA.395.a", "WBA.409.a")
BOOKS = dict(SW="黄帝内经", NJ="难经", SH="伤寒杂病论", JG="伤寒杂病论", WB="温病条辨", BC="神农本草经")
# 23、120（总、一二日、三四日）、121、166、伤燥、杏子汤、胶姜汤。这九列另补受诊者。末列单核少阳不退位且甚。
EXTRA = (24651, 25983, 25984, 25986, 25991, 26532, 37947, 32695, 34333, 12950)


def columns(g):
    """原表和新增试验按实际前件生成。用倒排集合独立检验每条律及析取。"""
    p = g["program"]
    active = [j for j, law in enumerate(p["laws"]) if any(mask & 4 for mask in law[3].values())]
    ids, required, run = global_witness.expand(g, "joint")
    require(len(ids) == 10134 and len(active) == 53382 and active == run["active"], "完整表不符")
    old = g["joint_witness"]["profiles"]["joint"]["common_model"]
    require(old["columns"] == ids and old["chosen_laws"] == len(active), "共存范围")
    fixed = set(old["common"])
    patient = g["clinical"]["profiles"]["joint"]["topic"]
    require(p["atoms"][patient] == ["scope", "patient"], "受诊者")
    inputs = [sorted(fixed | ({patient} if j != 12950 else set()) | set(p["laws"][j][0])) for j in EXTRA]
    more = _solve(p, active, inputs)
    require(not more["bad"], more["bad"])
    for j, row in zip(EXTRA, more["model"]):
        require(p["laws"][j][1] in row, ("未触发", j))
    facts = defaultdict(set)
    observations = required["inputs"] + inputs
    models = run["model"] + more["model"]
    n = len(models)
    require(n == len(observations) == 10144, "扩展列数")
    for i, (seed, row) in enumerate(zip(observations, models)):
        truth = set(row)
        require(truth.issuperset(seed) and 0 not in truth and all(-a not in truth for a in row), i)
        for a in row:
            facts[a].add(i)
    for a in g["instantiation"]["shared_atoms"]:
        for t in (a, -a):
            require(len(facts[t]) == (n if t in fixed else 0), ("共同量", t))

    def fired(j):
        return set.intersection(*(facts[a] for a in p["laws"][j][0]))

    def verify(skip=None):
        for j in active:
            if j != skip:
                require(fired(j) <= facts[p["laws"][j][1]], ("规则失败", j))
        for x in p["options"]:
            if x["mask"] & 4 and x["operator"] == "any":
                witnesses = set().union(*(facts[a] - facts[b] for a, b in x["members"]))
                require(facts[x["trigger"]] <= witnesses, ("析取失败", x["source"]))

    verify()
    # 强读试验。只对题头回指中的相应分支施加同次禁吐。保留〔23〕原来的“再吐”。
    block, urge = 38702, 37738
    require(p["atoms"][block] == ["forbidden", "act", "吐"] and
            p["atoms"][urge] == ["advised", "act", "吐"] and
            p["laws"][53704][:2] == [[urge, block], 0] and 53704 in active and
            p["laws"][26532][1] == urge and p["laws"][24651][1] != block, "同次规范")
    # 试验只增加一个原有原子的取值。若再参与正向律前件，不能省略重新求闭包。
    require([j for j in active if block in p["laws"][j][0]] == [53704, 53705] and
            block not in g["instantiation"]["shared_atoms"], "禁吐传递范围")
    retained = facts[block].copy()
    # 乙组只计〔120〕的两段时日。甲组整计该条，另涵盖条首及〔166〕。
    for j in (24651, 25984, 25986, 25991):
        facts[block].update(fired(j))
    require(not facts[block] & facts[-block], "禁吐原子已有明否")
    verify()
    print("乙组新增禁吐列", len(facts[block] - retained))
    facts[block].update(fired(25983))
    verify()
    facts[block].update(fired(26532))
    require(not facts[block] & facts[-block] and fired(53704) == {len(ids) + 5},
            "〔166〕规范冲突范围")
    verify(skip=53704)
    # 撤去该试验列，其他所有列和题头传递保留。撤列后不声称该支仍可达。
    removed = len(ids) + 5
    for a in models[removed] + [block]:
        facts[a].discard(removed)
    verify()
    for a in models[removed]:
        facts[a].add(removed)
    facts[block] = retained
    verify()
    print("joint 生效律、规定输入、追加输入、共同实值", len(active), len(ids), len(inputs), len(fixed))
    return facts


def sources(g, research, cases):
    texts = {book: (ROOT / "corpus" / (book + ".txt")).read_text(encoding="utf-8").splitlines()
             for book in set(BOOKS.values())}
    loc = {r["key"]: r for r in research["locations"]}
    keys = {k for case in cases.values() for k in case["locations"]}
    keys.update(k.split("@")[0] for j in EXTRA for k in g["program"]["laws"][j][3])
    for idx in (25, 102, 128, 296, 377):
        keys.update(k.split("@")[0] for k in g["recipes"][idx]["clauses"])
    for k in keys:
        x = loc[k]
        require(x["text"] == texts[BOOKS[k[:2]]][x["line"] - 1], ("原文变动", k))
    require({x["id"] for x in research["readings"] if x["decision"] == "未决"} == set(cases)
            and len(cases) == 15, "未决案范围")
    require(len(g["unknowns"]) == 30 and set(g["unknowns"]) == {
        x["id"] for r in loc.values() for x in r["items"] if x["mode"] == "待考"}, "待考分项")
    for cid, case in cases.items():
        for i, k in enumerate(case["items"]):
            u = g["unknowns"][k]
            require((u["variable"], u["position"]) == (cid, i) and
                    not global_witness.branches(g, "joint", k), ("变量被断言或拆分", k))
    return loc


def open_probes(g, cases, loc, form, live):
    history = g["history"]["headers"]
    for cid, size in (("SH.1370.1", 31), ("SH.1373.1", 4), ("SH.1425.1", 48)):
        case = cases[cid]
        item, = case["items"]
        stem = item.split("@")[0]
        require(live(stem + "@1") and live(stem + "@2") and
                form(stem + "@1")["args"]["cardinality"] == size, cid)
        scope = history[item]["candidate_passages"]
        require(len(scope) == case["allowed"], cid)
        for side in ("yes", "no"):
            xs = case[side]
            require(len(xs) == size and all(k in scope and i >= 0 for k, i in xs) and
                    any(k == case["target"] for k, _ in xs) == (side == "yes"), (cid, side))
            if size == 4:
                actual = [(int(loc[k]["clause"]), i) for k, i in xs]
                require(actual == ([(23, 0), (120, 0), (121, 0), (166, 0)] if side == "yes"
                                   else [(23, 0), (120, 1), (120, 2), (121, 0)]), side)
    frag = cases["SWA.1079"]
    for i, cell in enumerate(frag["known"]):
        a, b = frag["yes"][i], frag["no"][i]
        require((a != b) == (i == frag["cell"]) and
                (cell["group"] is None or a == b == cell["group"]), cell)
    require(frag["known"][frag["cell"]]["number"] == 10 and frag["incompatible"] == [3], "残句")
    sun = cases["SWB.2130.a"]
    require(len(sun["known"]) == 5 and sun["cell"] == "太阳" and not sun["items"] and
            "太陽不退位" not in loc["SW73.13"]["text"] and sun["probe"] in sun["yes"] and
            sun["probe"] not in sun["no"], "太阳缺文")
    for rows in sun["known"].values():
        for k, value in rows:
            require(form(k)["object"][1] == value and live(k), k)


def links(g, facts, cases, loc):
    p = g["program"]

    def form(k):
        return g["formulae"][g["citations"][k]["formula"]]

    def live(k):
        j, = global_witness.branches(g, "joint", k)
        h = p["laws"][j][1]
        require(set.intersection(*(facts[a] for a in p["laws"][j][0])), ("未有见证", k, j))
        return p["atoms"][abs(h)]

    open_probes(g, cases, loc, form, live)
    refs = {k for k in g["citations"] if form(k)["args"].get("choice") in cases}
    active = {k for k in refs if global_witness.branches(g, "joint", k)}
    require(active == {"WB01I.13@1", "WB01I.14@1", "WB01I.14@2", "WB01I.27@33",
                       "WB01I.29@73", "WB01I.30@1"} and
            refs - active - set(g["unknowns"]) == {"WB01I.29@3"}, "共享的读法实参")
    require(-52503 in p["laws"][37947][0] and
            p["atoms"][52503] == ["observed_on", ["site", "$pain_site"], "痛"] and
            live("WB01I.13@1")[-1] == "桂枝汤小和" and
            [live("WB01I.14@" + i)[4] for i in "12"] == ["头痛", "身痛"], "伤燥")
    require(live("JG14B.20@6")[-1] == "杏子汤" and live("JG22.27@1")[4] == "胶姜汤", "缺方主句")

    def materials(idx):
        recipe = g["recipes"][idx]
        names = []
        for k in recipe["clauses"]:
            f = form(k)
            if f["relation"] not in ("列药", "组成", "入方"):
                continue
            a = live(k)
            require(a[:4] == ["ingredient", recipe["name"], len(names) + 1, f["args"]["material"]]
                    and f["recipe"] == idx, (idx, k))
            names.append(a[3])
        require(len(names) == len(recipe["members"]), idx)
        return names

    for i, idx in ((0, 25), (2, 128)):
        require(Counter(materials(idx)) == Counter(cases[COORDS[2]]["choices"][i]["value"]["materials"]), idx)
    require(live("WB01I.29@73")[3:5] == ["高米醋", "processing"] and "炼蜜" in live("WB01I.30@1")[4]
            and live("WB01I.27@33")[4] == "合醋蜜共三十六味", "制法及自述")
    listed, stated = len(materials(377)), form("WB01I.27@33")["args"]["cardinality"]
    require((listed, stated) == (35, 36), "化癥回生丹")
    wumei = []
    for idx, stem, honey in ((102, "SH12A.17", "@10"), (296, "JG19.22", "@11")):
        require(live(stem + "@1")[4] == "十味" and "苦酒" in live(stem + "@4")[4] and
                "蜜" in live(stem + honey)[4], idx)
        wumei.append((len(materials(idx)), form(stem + "@1")["args"]["cardinality"]))
    require(wumei == [(10, 10), (10, 10)], "乌梅丸")
    # 计量的另一端取四脏实际生效的铢数，不从待考项的正文原数推定已采纳。
    ledger = g["volumes"]
    v = ledger["profiles"]["joint"]
    mass = 0
    for name in ("heart", "spleen", "lung", "kidney"):
        k, = ledger["sources"][name]["sources"]
        q = dict(live(k)[6])
        require(q["unit"] == "zhu" and q["denominator"] == 1 and
                q["numerator"] == v["common"][name], k)
        mass += q["numerator"]
    require(mass == 115 * 24 and v["equalities"] == [["selected", "calculated"]], "四脏")
    for i, b in enumerate(v["branches"]):
        a = cases[COORDS[5]]["choices"][i]
        require(b["assignment"] == {COORDS[5]: i} and
                b["liver"] == a["value"]["amount"] * 24 == form("NJ42.4@1")["args"]["alternatives"][i]["numerator"]
                and b["five_mass"] == b["liver"] + mass == a["derived"]["total"] * 24 and
                b["selected"] == v["common"]["calculated"] == 22123, b)
    for i, a in enumerate(cases[COORDS[1]]["choices"]):
        for j, k in enumerate(("BC201.30@8", "BC201.30@9")):
            f = form(k)["args"]
            require(f["bearer"] == "麻蕡" and f["roles"][i] ==
                    {"主治": "indication", "功效": "effect"}[a["value"][j]], k)
    return listed, stated, wumei, v["branches"]


def enumerate_rows(cases, listed, stated, wumei, masses):
    choices = [cases[k]["choices"] for k in COORDS]
    require([len(c) for c in choices] == [2, 3, 3, 4, 5, 2, 3, 4, 8, 4], "候选范围")
    # 对照 Alternatives.switch_meaning，不能只核总数而错用另一行的开关。
    for col, keys in zip(choices[8:], (("person", "site", "time"), ("vinegar", "honey"))):
        require([c["value"] for c in col] ==
                [dict(zip(keys, bits)) for bits in product((False, True), repeat=len(keys))],
                ("开关编码", keys))
    roles = list(product((False, True), repeat=2))
    # 从候选内容独立求十个原问题的答案。两处矛盾读法不赋命题值。
    questions = (lambda x: x == "鸡白蠹", lambda x: x[0] == "功效",
                 lambda x: "石膏" in x["materials"],
                 lambda x: x.get("reference") == "胶艾汤" and x.get("change") == "none",
                 lambda x: "食芹" in x["targets"], lambda x: x["amount"] + 115 == 183,
                 lambda x: x == "失枕", lambda x: x == "霜雪",
                 lambda x: None if all(x.values()) else x["person"],
                 lambda x: x["vinegar"] if listed + x["vinegar"] + x["honey"] == stated else None)
    for query, options in zip(questions, choices):
        for i, option in enumerate(options):
            y = query(option["value"])
            require(option["option"] == i and y is option["goal"] and
                    (y is not None) == option["admissible"], option)
    # 每一制本分别满足自己的味数，之后才询问某一计数方式是否可跨方转移。
    old_roles = [[(u, k) for u, k in roles if n + u + k == total] for n, total in wumei]
    stats, targets, strong, shared = Counter(), Counter(), Counter(), Counter()
    for row in product(*(range(len(c)) for c in choices)):
        person = choices[8][row[8]]["value"]
        vinegar, honey = roles[row[9]]
        aligned = person["person"] and person["site"] and person["time"]
        mismatch = listed + vinegar + honey != stated
        stats[aligned, mismatch] += 1
        if aligned or mismatch:
            continue
        b = masses[row[5]]
        require(row[5] == b["assignment"][COORDS[5]], row)
        shared[b["five_mass"] // 24, vinegar, honey] += 1
        goals = tuple(c[i]["goal"] for c, i in zip(choices, row))
        require(all(type(y) is bool for y in goals) and goals[5] == (b["five_mass"] == 183 * 24)
                and goals[8:] == (person["person"], vinegar), row)
        targets[goals] += 1
        for proc, bind in roles:
            if all(any((not proc or vinegar == u) and (not bind or honey == k)
                       for u, k in available) for available in old_roles):
                strong[proc, bind] += 1
    total, kept = sum(stats.values()), stats[False, False]
    require(total == 276480 and kept == 120960 and
            len(targets) == 1024 and len(shared) == 4 and set(shared.values()) == {30240}
            and [strong[r] for r in roles] == [120960, 60480, 60480, 0], "联合枚举")
    print("十案候选、可扩充、不可扩充", total, kept, total - kept)
    print("同一性冲突、计数冲突", dict(stats))
    print("五脏两数、醋单计、蜜单计", dict(shared))
    print("目标真值向量及每向量的最少、最多见证行", len(targets), min(targets.values()), max(targets.values()))
    print("跨方同计依次为均撤、只蜜、只制药用液、两项均取", [strong[r] for r in roles])


def main():
    doc = global_document.load(ROOT / "data" / "medical-harness.json")
    g = global_named.joined(doc["global"])
    cases = g["open_models"]["cases"]
    family = g["open_models"]["product"]
    require(tuple(family["coordinates"]) == COORDS and family["allowed"] ==
            [[x["option"] for x in cases[k]["choices"] if x["admissible"]] for k in COORDS],
            "十案共同取值域")
    loc = sources(g, doc["research"], cases)
    facts = columns(g)
    enumerate_rows(cases, *links(g, facts, cases, loc))


if __name__ == "__main__":
    main()
