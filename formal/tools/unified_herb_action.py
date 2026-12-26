"""按正式分项重算性味、可恢复记载和处方加减的边界。只读，不更新语料或交付。"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import re

from global_closure import accepted
from global_conflicts import legal
from global_ledger import require
from global_math import freeze
from global_named import joined
from global_program import ordered_codes
from global_solver_trials import _solve, _audit
from lookup import drugs, read_document
from unified_recipes import catalogue, hidden, join
from unified_trees import replay

ROOT = Path(__file__).resolve().parents[2]
LEAN = ROOT / "formal/MedicalHarness/Unified/HerbAction.lean"
SCOPES = {"main": 365, "part": 44, "associated": 31, "state": 4, "collective": 2}


def selected(g, item):
    k = item["id"]
    return g["parameters"].get(k, {}).get("selected", g["formulae"][g["citations"][k]["formula"]])


def records(doc, raw):
    """按药号、范围和实际主体分组。核实全部附物及校读另辨出的一个主体。"""
    g = doc["global"]
    fields = defaultdict(list)
    by_line = {r["line"] + 1: n for n, r in raw.items()}
    declared, seen = set(), set()
    source = {code: (ROOT / ("corpus/" + name + ".txt")).read_text(encoding="utf-8").splitlines()
              for code, name in [("BC", "神农本草经"), ("SH", "伤寒杂病论"),
                                 ("JG", "伤寒杂病论"), ("WB", "温病条辨")]}
    total = 0
    for loc in doc["research"]["locations"]:
        code = loc["key"][:2]
        if code in source:
            require(source[code][loc["line"] - 1] == loc["text"], loc["key"])
        if code != "BC" or loc["line"] not in by_line:
            continue
        n = by_line[loc["line"]]
        for item in loc["items"]:
            require(item["layer"] == "正文", item["id"])
            f = selected(g, item)
            a = f["args"]
            s = a["scope"]
            total += 1
            if "dependent_scope" in a:
                declared.add((n, a["dependent_scope"], a["dependent"]))
            if s in SCOPES:
                fields[n, s, a["bearer"]].append((item, f))
                if s != "main":
                    seen.add((n, s, a["dependent"]))
            else:
                require(f["relation"] not in ("功效", "主治", "味", "性", "毒性"), item["id"])
    require(total == 5290 and len(raw) == 365 and len(declared) == 80
            and sum(len(r["others"]) for r in raw.values()) == 80
            and seen == declared | {(216, "associated", "石流青")}, (total, seen - declared))
    require(Counter(k[1] for k in fields) == SCOPES, "主体分布")
    return fields


def profile(items):
    def quality(role):
        return tuple(sorted(f["args"]["quality"] for _, f in items if f["relation"] == role))
    tox = [f["args"] for _, f in items if f["relation"] == "毒性"]
    return (quality("味"), quality("性"), tuple(a["positive"] for a in tox),
            tuple(a["degree"] for a in tox), items[0][1]["args"]["grade"], items[0][1]["args"]["scope"])


def note(f):
    # 沿用已绑定实参。主体是行键，另列投影。去掉旧对读程序的重复说明和备选读法。
    skip = {"material", "parent", "dependent", "part", "scope", "bearer", "grade",
            "observation_bearers", "members", "application", "referent_candidate", "guadi"}
    a = {k: v for k, v in f["args"].items() if k not in skip and v is not None}
    return (f["relation"], freeze(f["when"]), freeze(f["unless"]), f["mode"], freeze(f["time"]),
            f["quantifier"], f["strength"], freeze(a), f["object"][1])


def answers(fields, variant=None):
    result = {name: {} for name in ("动作", "宾语", "动宾", "功效", "主治", "合看")}
    division = Counter()
    for k, items in fields.items():
        sets = {name: set() for name in result}
        for _, f in items:
            a = f["args"]
            if variant is not None and a.get("choice") == "BC.215.word1":
                b = a["branches"][variant]
                verb, target = b["action"], b["target"]
                effect = b["role"] == "effect"
                a = dict(action=verb, target=target) if effect else dict(indication=target)
                a.update(direction="forward", guard_status="unmarked")
                f = dict(f, args=a, relation="功效" if effect else "主治", mode="陈述",
                         quantifier="instance", strength="actual", object=(None, (verb or "") + target))
            r = f["relation"]
            if r not in ("功效", "主治"):
                continue
            sets[r].add(note(f))
            if r == "功效":
                if "action" in a:
                    division["直接动宾"] += 1
                    sets["动作"].add(a["action"])
                    sets["宾语"].add(a["target"])
                    sets["动宾"].add((a["action"], a["target"]))
                elif "components" in a:
                    require(a["independent"] is False, k)
                    division["不可分的合语"] += 1
                else:
                    division["状态等"] += 1
        sets["合看"] = sets["功效"] | sets["主治"]
        for name, s in sets.items():
            result[name][k] = frozenset(s)
    return result, division


def cluster(keys, traits, length):
    groups = defaultdict(list)
    for k in keys:
        groups[traits[k][:length]].append(k)
    return groups


def minimal(rows):
    basis = {s for s in rows if not any(t < s for t in rows)}
    require(all(any(t <= s for t in basis) for s in rows), "遗漏整组回答")
    return basis


def summary(groups, ans):
    out = {}
    for name, values in ans.items():
        sets = [{values[k] for k in ks} for ks in groups.values()]
        shared = [(ks, frozenset.intersection(*ss)) for ks, ss in zip(groups.values(), sets)
                  if len(ks) > 1 and frozenset.intersection(*ss)]
        out[name] = (sum(len(ss) > 1 for ss in sets), sum(len(ss) for ss in sets),
                     sum(len(minimal(ss)) for ss in sets), sum(len(v) for _, v in shared))
    lost = []
    for ks in groups.values():
        d, e, z = (minimal({ans[name][k] for k in ks}) for name in ("主治", "功效", "合看"))
        exact = z == {u | v for u in d for v in e}
        # 另按逐对存在同一涵盖主体的判据复核，不能把两列各自有根据当作联合有据。
        check = all(any(w <= u | v for w in z) for u in d for v in e)
        require(check == exact, ks)
        if not exact:
            lost.append(ks)
    return out, (len(lost), sum(map(len, lost)))


def inspect_table(doc, fields, traits, ans, main, other):
    _, profile52 = catalogue(doc)
    require({k[2]: traits[k][:3] for k in main} == profile52, "与组合一章的主药底表不同")
    shape = Counter(tuple(map(bool, traits[k][:3])) for k in other)
    require(sorted(shape.values()) == [1, 2, 3, 7, 16, 52], shape)
    print("附物所记味、性、毒性", shape)
    for name, values in ans.items():
        print(name, "不同值、载有者、按主体去重后项数", len(set().union(*values.values())),
              sum(map(bool, values.values())), sum(map(len, values.values())))
    expected = {
        365: [(9, 3, 365, 364, 6), (31, 8, 365, 365, 23),
              (52, 20, 365, 365, 31), (100, 45, 365, 365, 53)],
        81: [(5, 1, 73, 11, 3), (14, 10, 73, 29, 2), (15, 10, 73, 29, 3), (31, 21, 77, 60, 6)],
        446: [(9, 3, 438, 373, 5), (36, 9, 438, 393, 25),
              (58, 20, 438, 393, 35), (131, 66, 442, 425, 59)]}
    for keys in (main, other, list(fields)):
        for j, length in enumerate((1, 2, 3, 6)):
            groups = cluster(keys, traits, length)
            out, loss = summary(groups, ans)
            result = (len(groups), sum(len(ks) == 1 for ks in groups.values()),
                      *out["合看"][1:3], loss[0])
            require(result == expected[len(keys)][j], (result, loss))
            print("主体、属性数、组数、单例、记录数、极小数、拆分损失", len(keys), length, result, loss)
            if length == 3:
                print("各项的异组、记录数、极小数、非单例共同项", out)
    total = list(fields)
    for keys in (main, total):
        full = [k for k in keys if all(traits[k][:3])]
        groups = cluster(full, traits, 3)
        out, loss = summary(groups, ans)
        require(len(groups) == 47 and len(full) == (359 if keys is main else 366), "齐记范围")
        shared = [(ks, frozenset.intersection(*(ans["合看"][k] for k in ks)))
                  for ks in groups.values() if len(ks) > 1]
        require([(sorted(k[0] for k in ks), sorted(x[-1] for x in vals))
                 for ks, vals in shared if vals] == [([219, 236], ["寒热", "无子"])], "共同项")
        print("三项齐记", len(full), out, "拆分损失", loss)
        # 每项有记时整组按值，未记则对该项不作限制。只问已见的47种齐记取值。
        possible = {z: [k for k in keys if all(not a or a == b for a, b in zip(traits[k][:3], z))]
                    for z in groups}
        counts = {name: sum(bool(frozenset.intersection(*(vals[k] for k in ks)))
                            for ks in possible.values()) for name, vals in ans.items()}
        print("缺项留作任值后有共同正项的组数", counts)
        require(counts["功效"] == 0 and counts["主治"] == (5 if keys is main else 0), counts)
    same = cluster(main, traits, 3)[(("甘",), ("平",), (False,))]
    require(len(same) == 43 and all(ans["合看"][k] for k in same)
            and all(any(not ans[r][k] for k in same) for r in ("主治", "功效"))
            and len(minimal({ans["合看"][k] for k in same})) == 43, "甘平无毒反例")
    for variant in range(3):
        changed, _ = answers(fields, variant)
        result, loss = summary(cluster(main, traits, 3), changed)
        require(sum(map(len, changed["合看"].values())) == 2852, "麻蕡未决分支")
        print("麻蕡分支", variant, result["合看"], loss)


def organs(fields, raw, ans):
    focus = ["肝气", "心气", "脾气", "肺气", "肾气", "肝胆气"]
    translated = ("肝氣", "心氣", "脾氣", "肺氣", "腎氣", "肝膽氣")
    corpus, typed = [], []
    for n, r in raw.items():
        for s in [r["main"], *r["others"], *r["unassigned"]]:
            for c in s["claims"]:
                if c["role"] == "功效" and c["term"] in translated:
                    require(not c["condition"], "脏气有另列条件")
                    taste, = [x["term"] for x in s["claims"] if x["role"] == "味"]
                    corpus.append((s["name"], taste, c["action"], c["term"]))
    text = LEAN.read_text(encoding="utf-8").split("def entries : List Occurrence := [")[1].split("]")[0]
    require(corpus == re.findall(r'⟨"([^"]+)","([^"]+)","([^"]+)","([^"]+)"⟩', text), "脏气原词")
    for k in fields:
        for action, target in ans["动宾"][k]:
            if target in focus:
                flavour, = profile(fields[k])[0]
                typed.append((k[2], flavour, action, target))
    require(len(corpus) == len(typed) == 16, "脏气记录")
    encoded = []
    for orig, curr in zip(corpus, typed):
        cname, taste, verb, target = curr
        c = "青赤黄白黑".find(cname[0])
        t, a, y = "酸苦甘辛咸".index(taste), "益养补安".index(verb), focus.index(target)
        require((cname == orig[0] or cname == orig[0].replace("黃", "黄").replace("參", "参"))
                and "酸苦甘辛鹹"[t] == orig[1] and "益養補安"[a] == orig[2]
                and translated[y] == orig[3], (orig, curr))
        encoded.append((c if c >= 0 else 5, t, a, y))
    for axis in (0, 1):
        rows = {(e[axis], e[2], e[3]) for e in encoded}
        require(len(rows) == 15 + axis and len(join(rows, 2) - rows) == (5, 8)[axis]
                and not hidden(rows, 2), "脏气投影")
        print("色或味、动作、宾语，二元错拼", axis, sorted(join(rows, 2) - rows))
    four = set(encoded)
    require(len(four) == 16 and len(join(four, 2) - four) == 14 and join(four, 3) == four
            and not hidden(four, 3), "三列恢复")
    print("色味动宾四列", len(four), "两两多出", len(join(four, 2) - four),
          "三列多出", len(join(four, 3) - four), "三列可删", len(hidden(four, 3)))


def cover_cost(rows):
    """每个待分辨对选一题。给出可行选题和同数的两两不交见证。"""
    if any(not row for row in rows):
        return None
    options = {x: frozenset(i for i, row in enumerate(rows) if x in row)
               for x in set().union(*rows)}
    supports = sorted(set(options.values()), key=lambda x: (-len(x), sorted(x)))
    maximal = [m for m in supports if not any(m < b for b in supports)]
    candidates = [[m for m in maximal if j in m] for j in range(len(rows))]
    overlap = [frozenset(i for i, v in enumerate(rows) if u & v) for u in rows]

    @lru_cache(None)
    def cover(left):
        if not left:
            return ()
        j = min(left, key=lambda i: (len(candidates[i]), i))
        return min(((m,) + cover(left - m) for m in candidates[j]), key=len)

    @lru_cache(None)
    def packing(left):
        if not left:
            return ()
        j = min(left, key=lambda i: (len(overlap[i] & left), i))
        return max((j,) + packing(left - overlap[j]), packing(left - {j}), key=len)

    domain = frozenset(range(len(rows)))
    selected, witnesses = cover(domain), packing(domain)
    tests = [min((p for p, m in options.items() if m == x), key=repr) for x in selected]
    require(all(any(t in row for t in tests) for row in rows)
            and len(tests) == len(witnesses)
            and all(not rows[i] & rows[j] for i, j in combinations(witnesses, 2)),
            "选题上下界不合")
    return tests, witnesses


def matching(doc, raw, main):
    """先以旧表材料实参定位，再逐字核验本草正文原称出现在本处引文。"""
    g = doc["global"]
    by_name = defaultdict(list)
    for k in main:
        by_name[k[2]].append(k)
    total, named = 0, 0
    kept, skipped = [], []
    for loc in doc["research"]["locations"]:
        if loc["key"][:2] not in ("WB", "JG", "SH"):
            continue
        for i in loc["items"]:
            if i["relation"] not in ("加药", "去药", "加味", "减味"):
                continue
            total += 1
            f = selected(g, i)
            a = f["args"]
            named += "material" in a
            options = by_name.get(a.get("material"), [])
            if len(options) != 1 or raw[options[0][0]]["main"]["name"] not in i["quote"]:
                continue
            add = i["relation"] in ("加药", "加味")
            if (i["mode"] not in ("陈述", "宜", "可") or "step_index" in a
                    or a.get("operation") not in ("add", "remove", "加药", "去药", "加味", "减味")):
                skipped.append(i["id"])
                continue
            require(add == (a["operation"] in ("add", "加药", "加味")), i)
            context = (loc["key"], i["subject"], freeze(f["when"]), freeze(f["unless"]), freeze(f["time"]))
            kept.append((i["id"], options[0], add, context))
    require((total, named, len(kept), len({k for _, k, _, _ in kept})) == (534, 512, 237, 50), total)
    require(set(skipped) == {"SH06D.4@8", "JG20.32@10", "JG21.24@8", "WB03F.63@15",
                             "WB03F.64@5", "WB04C.8@20"}, skipped)
    return kept


def edits(kept, traits, ans):
    added = [x for x in kept if x[2]]
    removed = [x for x in kept if not x[2]]
    pairs = [(i, j, x, y) for i, x, _, c in removed for j, y, _, d in added if c == d]
    both = {x for _, x, _, _ in added} & {y for _, y, _, _ in removed}
    identical = [(i, j) for i, x, _, c in removed for j, y, _, d in added
                 if x == y and c[2:] == d[2:] and c[2] != ("and",)]
    require(len(pairs) == 39 and len(both) == 15
            and identical == [("SH06A.31@11", "JG02B.18@10")], (len(pairs), identical))
    print("分书及加去", Counter((i[:2], add) for i, _, add, _ in kept))
    print("有加有去的主药", sorted(k[2] for k in both), "非空条件相同", identical)
    print("同文同条件去加对", len(pairs), "不同去加药对", len({(x, y) for _, _, x, y in pairs}))
    for i, j, x, y in pairs:
        if traits[x][:2] == traits[y][:2]:
            print("同味性", i, j, x[2], y[2])
    all_costs = []
    for size in range(4):
        trials = [(x, y) for _, _, x, y in pairs if traits[x][:size] == traits[y][:size]]
        if size == 2:
            require({(x[0], y[0]) for x, y in trials} == {(140, 130), (5, 70)}, trials)
        for label in ("主治", "功效", "合看"):
            table = ans[label]
            plus = [table[y] - table[x] for x, y in trials]
            minus = [table[x] - table[y] for x, y in trials]
            if size == 2 and label == "合看":
                require({(q[0], q[1], q[-1]) for q in frozenset.intersection(*plus)} ==
                        {("主治", ("and",), "寒热"), ("功效", ("and",), "利小便")}
                        and not frozenset.intersection(*minus), "两项检索")
            costs = []
            for d in ([p | m for p, m in zip(plus, minus)], plus, minus, plus + minus):
                sol = cover_cost(d)
                costs.append(len(sol[0]) if sol is not None else None)
                if sol and label == "合看" and len(d) == 2 * len(trials):
                    print("双向选题", size, [(s[0], s[1][1:], s[-1]) for s in sol[0]],
                          "下界", [("加" if i < len(trials) else "去", *(k[2] for k in trials[i % len(trials)]))
                                 for i in sol[1]])
            print("属性数、对数、题类、区分/加/去/双向", size, len(trials), label, costs)
            if label == "合看":
                all_costs.append(tuple(costs))
    require(all_costs == [(5, 10, 7, 12), (2, 2, 4, 5), (1, 1, 2, 3), (1, 1, 1, 2)], all_costs)
    urine = {k for k, row in ans["动宾"].items() if ("利", "小便") in row}
    symptom = {k for k, row in ans["主治"].items() if any(q[-1] == "小便不利" for q in row)}
    require(len(urine) == 14 and len(symptom) == 2 and not urine & symptom, "主治功效误接")
    print("利小便与小便不利", sorted(urine), sorted(symptom))
    print("有利小便记载的加去数", Counter(add for _, k, add, _ in kept if k in urine))


def check_run(p, active, inputs, common, shared):
    run = dict(_solve(p, active, inputs), inputs=inputs, active=active)
    _audit(p, active, run)
    for m in run["model"]:
        if m:
            require(shared.intersection(m) == common, "改变原共同量")
    return dict(p, inputs=inputs), run, None


def active_edits(g, p, active, common, shared, kept, traits, ans):
    """固定原有规则与共用量，分开明引、实送和撤一前件。正反目标仅作可满足性试探。"""
    on = set(active)
    atoms, laws = p["atoms"], p["laws"]
    materials = {a[1]: j for j, a in enumerate(atoms) if a and a[0] == "material"}
    live = []
    for ident, k, add, context in kept:
        ref = g["citations"][ident]
        hits = [j for j in ref.get("laws", ()) if j in on and laws[j][3].get(ident, 0) & 4]
        if not hits:
            require(ref["use"] == "quotation", ident)
            continue
        j, = hits
        body, head, role, _ = laws[j]
        term = atoms[head][1] if atoms[head][0] == "reports" else atoms[head]
        op = ("加药", "加味") if add else ("去药", "减味")
        require(role == "direct" and head > 0 and any(s in term for s in op), (ident, j, atoms[head]))
        live.append((ident, k, add, context, tuple(body), head))
    require(len(live) == 212 and len({k for _, k, *_ in live}) == 47, "生效加减")
    print("进入联合表的加减", Counter((i[:2], add) for i, _, add, *_ in live))
    opposed = [(x, y) for x in live for y in live if not x[2] and y[2]]
    same = [(x[1], y[1]) for x, y in opposed if x[4] == y[4]]
    require(len(same) == 34 and len(set(same)) == 27 and
            all((x[4] == y[4]) == (x[3] == y[3]) for x, y in opposed), "同一前件比较")
    results = []
    for length in range(4):
        pairs = [(x, y) for x, y in same if traits[x][:length] == traits[y][:length]]
        plus = [ans["合看"][y] - ans["合看"][x] for x, y in pairs]
        minus = [ans["合看"][x] - ans["合看"][y] for x, y in pairs]
        costs = [len(cover_cost(rows)[0]) for rows in
                 ([a | b for a, b in zip(plus, minus)], plus, minus, plus + minus)]
        results.append((len(pairs), *costs))
        if length in (1, 2):
            require({(q[0], q[1], q[-1]) for q in frozenset.intersection(*plus)} ==
                    {("主治", ("and",), "寒热"), ("功效", ("and",), "利小便")}, "同味加去分辨")
        print("同前件、已有属性数、对数和四种最少补项", length, results[-1])
    require(results == [(34, 4, 7, 7, 11), (6, 1, 1, 3, 4),
                        (3, 1, 1, 2, 3), (2, 1, 1, 1, 2)], results)
    inputs, expected = [], set()
    for ident, k, _, _, body, head in live:
        for drop in (0, *body):
            for mark in (None, materials[k[2]]):
                evidence = ((set(body) | {2503}) - {drop}) | ({mark} if mark else set())
                require(legal(atoms, evidence) and not {head, -head} & evidence, ident)
                for trial in ((), (head,), (-head,)):
                    if not drop and trial == (-head,):
                        expected.add(len(inputs))
                    inputs.append(ordered_codes(common | evidence | set(trial)))
    block = check_run(p, active, inputs, common, shared)
    require(len(inputs) == 4026 and {b["input"] for b in block[1]["bad"]} == expected
            and len(expected) == 424, "实送加减原文及撤项")
    print("全表加减、原列及逐撤，试验数、冲突数", len(inputs), len(expected))
    return block


def predicted(mask, bits):
    # 对应 Lean close。否定只由本次试验的明否输入提供，不能把未记按反面使用。
    heat, joint, with_both, loose, full = bits
    u = joint == 1 or bool(mask & 1 and loose == full == 1) or bool(mask & 8 and with_both == 1)
    c = with_both == 1 or bool(mask & 16 and u)
    d = loose == 1 or bool(mask & 2 and u)
    b = full == 1 or bool(mask & 4 and u)
    add, remove = heat == 1 and joint == -1, d and b
    clash = any(y and x == -1 for x, y in zip(bits[1:], (u, c, d, b)))
    clash |= bool(mask & 32 and add and remove)
    return clash, add, remove, c


def formula_guard(g, p, active, common, shared, block):
    """原文的合称、带兼字的合称、分项和用药语气。仅在当前试验副本上逐一加假设。"""
    axes = (36882, 52469, 52465, 52498, 1469)
    require([p["atoms"][j] for j in axes] == [["observed", w] for w in
            ("热甚", "泄泻腹满", "兼泄泻腹满", "泄泻", "腹满")], "杏苏散输入")
    fixed = {2503, 52448, 50037, 68265}
    require([p["atoms"][j] for j in (2503, 52448, 50037, 68265, 68273)] ==
            [["scope", "patient"], ["formulation", 375], ["scope", "杏苏散"], ["material", "黄芩"],
             ["actual", "indication", "主治", "黄芩", "泄利", None]], "杏苏散主体")
    for j, need, z, ref in [(37928, {52448, 52465}, 52464, "WB01I.11@4"),
                            (37930, {52448, 36882, -52469}, 52468, "WB01I.11@6"),
                            (37945, {50037, 52498, 1469}, 52497, "WB01I.12@15"),
                            (49920, {68265}, 68273, "BC121.41@9")]:
        xs, target, _, refs = p["laws"][j]
        require(j in active and refs.get(ref, 0) & 4 and need == set(xs) and target == z, ref)
    require(p["atoms"][52468][:2] == ["actual", "add_material"]
            and p["atoms"][52497][:2] == ["advised", "remove_material"], "加去语气")
    for ref in ("SH06A.31@14", "SH06A.31@15"):
        require(g["citations"][ref]["use"] == "quotation", ref)
    # 额外五条词义方向与一条相斥假设均限同一方次和黄芩决定。
    extra = [([52498, 1469], 52469), ([52469], 52498), ([52469], 1469),
             ([52465], 52469), ([52469], 52465), ([52468, 52497], 0)]
    masks = list(product((0, 1, -1), repeat=5))
    inputs = []
    for bits in masks:
        evidence = fixed | {s * a for s, a in zip(bits, axes) if s}
        require(legal(p["atoms"], evidence), bits)
        inputs.append(ordered_codes(common | evidence))
    counts, blocks = {}, [block]
    for mask in range(64):
        more = [[sorted([52448, 50037, *xs]), z, "trial", {}]
                for bit, (xs, z) in enumerate(extra) if mask & (1 << bit)]
        trial = dict(p, laws=p["laws"] + more)
        on = active + list(range(len(p["laws"]), len(trial["laws"])))
        checked = check_run(trial, on, inputs, common, shared)
        bad = {e["input"] for e in checked[1]["bad"]}
        tally = Counter()
        for j, (bits, model) in enumerate(zip(masks, checked[1]["model"])):
            fail, add, remove, with_both = predicted(mask, bits)
            require(fail == (j in bad), (mask, bits, "相容性"))
            if not fail:
                require(68273 in model and (52468 in model, 52497 in model, 52464 in model)
                        == (add, remove, with_both), (mask, bits, "闭包与实送不合"))
                tally[add, remove] += 1
        counts[mask] = (len(bad), tally[False, False], tally[True, False],
                        tally[False, True], tally[True, True])
        if mask in (0, 1, 6, 7, 8, 16, 24, 31, 32, 63):
            print("杏苏散开关、冲突、皆未触发、仅加、仅去、同触发", mask, counts[mask], flush=True)
        blocks.append(checked)
        if len(blocks) == 8:
            replay(blocks)
            blocks.clear()
    require(counts[0] == (0, 192, 24, 24, 3) and counts[32] == (3, 192, 24, 24, 0)
            and all((counts[m][4] == 0) == bool(m & 1 or m & 32) for m in counts),
            "黄芩判据变化")
    print("64 组可满足列、冲突列", sum(243 - x[0] for x in counts.values()),
          sum(x[0] for x in counts.values()))
    if blocks:
        replay(blocks)


def joint(doc, kept, traits, ans):
    g = joined(doc["global"])
    p = g["program"]
    active = list(accepted(p["laws"], "joint"))
    require(active == g["profiles"]["joint"]["active"] and len(active) == 53382, "有据联合范围")
    common = set(g["joint_witness"]["profiles"]["joint"]["common_model"]["common"])
    shared = set(g["instantiation"]["shared_atoms"])
    require(len(common) == 34 and len(shared) == 40, "共用量")
    shared |= {-a for a in shared}
    block = active_edits(g, p, active, common, shared, kept, traits, ans)
    formula_guard(g, p, active, common, shared, block)


def main():
    doc = read_document()
    raw = drugs(doc)
    fields = records(doc, raw)
    traits = {k: profile(items) for k, items in fields.items()}
    main = [k for k in fields if k[1] == "main"]
    other = [k for k in fields if k[1] != "main"]
    ans, division = answers(fields)
    require(division == {"直接动宾": 1162, "不可分的合语": 20, "状态等": 153}, division)
    print("功效分项", division)
    inspect_table(doc, fields, traits, ans, main, other)
    organs(fields, raw, ans)
    kept = matching(doc, raw, main)
    edits(kept, traits, ans)
    joint(doc, kept, traits, ans)


if __name__ == "__main__":
    main()
