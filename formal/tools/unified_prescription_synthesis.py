"""只读。重建方文与药位的有据联合投影，另验联合量、异读及换方条件。"""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import prod

from global_closure import accepted
from global_conflicts import legal
from global_ledger import require
from global_named import joined
from global_program import ordered_codes
from global_solver_trials import _solve, _audit
from global_witness import branches, expand
from lookup import read_document, drugs
from unified_formula_scale import compare, operand, EQUAL, EMPTY, SJ, JW, WULING
from unified_herb_action import records, answers, selected
from unified_process import check as check_process
from unified_recipes import catalogue, join
from unified_trees import check_models, replay


def extend_slots(g, forms, items, form, refs, show):
    """按同一制本、同一药位名称和原引区间，恢复显式记作另一类谓词的处理项。"""
    added, outside = {}, []
    p = g["program"]
    for i, r in enumerate(g["recipes"]):
        for k in r["clauses"]:
            it = items[k]
            f = selected(g, it)
            if k in refs or f["relation"] != "处理":
                continue
            name, row = forms[i]
            hit = [pos for pos, (d, _, _) in enumerate(row, 1)
                   if f["subject"][1] == it["subject"] == name + "中" + d[0]]
            if not hit:
                outside.append(k)
                continue
            pos, = hit
            root, = [items[t] for t in g["objects"]["index"]["recipes"][i][pos-1]
                     if g["citations"][t]["role"] == "member"]
            j, = branches(g, "joint", k)
            b, h = p["laws"][j][:2]
            require(f["subject"][0] == ("prescription" if k == "WB03F.34@9" else "condition") and
                    f["recipe"] == i and b == [form[i]] and
                    root["id"].split("@")[0] == k.split("@")[0] and
                    root["start"] <= it["start"] < it["end"] <= root["end"] and
                    f["time"] is None and f["object"] == ["action", it["object"]] and
                    f["mode"] == ("陈述" if h > 0 else "否定") and
                    p["atoms"][abs(h)] == ["actual", "intervention", "处理",
                                           f["subject"][1], it["object"], None], k)
            require((i, pos) not in added, ("同位须保序另验", k))
            added[i, pos] = ("preparation" if h > 0 else "negative", it["object"])
            if show:
                print("补接", k, i, pos, f["mode"], it["quote"], it["object"], j, h, sep="\t")
    require(outside == ["JG05.49@9", "JG07.61@8"] and len(added) == 99 and
            len({i for i, _ in added}) == 50 and
            [t for t in added if added[t][0] == "negative"] == [(210, 1)] and
            added[210, 1] == ("negative", "㕮咀") and
            added[488, 1][1] == "去心制" and added[488, 2][1] == "去皮制", ("独立处理项", outside, len(added),len({i for i, _ in added}), added.get((210,1)), added.get((488,2))))
    rich = [(n, tuple((d, q, tuple(sorted(c + ((added[i, pos],) if (i, pos) in added else ()))))
                      for pos, (d, q, c) in enumerate(row, 1))) for i, (n, row) in enumerate(forms)]
    def ties(data):
        return {(i, j) for i, j in combinations(range(len(data)), 2) if data[i] == data[j]}
    # 按项目的同药个枚对读与共同进率试验。全部药位的计量表达沿用既有接口。
    bags = [sorted(d for d, _, _ in slots) for _, slots in rich]
    same = ties(bags)
    good = set()
    for i, j in same:
        pair = []
        for x in (i, j):
            book = g["recipes"][x]["occurrences"][0]["locations"][0][:2]
            row = {d[0]: operand(book, q, True) for d, q, _ in rich[x][1] if d[1] == "member"}
            require(len(row) == len(rich[x][1]), ("药位对齐", x))
            pair.append(row)
        tag, gaps, _ = compare((i, j), pair)
        if not gaps and tag in (EQUAL, EMPTY, SJ, JW, WULING):
            good.add((i, j))
    def proc(data):
        return {(i, j) for i, j in good if
                {d: c for d, _, c in data[i][1]} == {d: c for d, _, c in data[j][1]}}
    require((len(forms), len(same), len(good)) == (524, 108, 50), "量比口径")
    for f, count in ((ties, 9), (proc, 17)):
        old, new = f(forms), f(rich)
        require(len(old) == len(new) == count and new - old == {(263, 492)} and
                old - new == {(92, 473)}, ("同数异对", old ^ new))
    for data in (forms, rich):
        slots = {row for _, sequence in data for row in sequence}
        print("具名药列、不同药位、药位三字段两两拼接多出", len(set(data)), len(slots), len(join(slots, 2)-slots))
    pairs = {(i, left, right) for i, (_, row) in enumerate(rich)
             for (left, role), _, _ in row if role == "member" and left in ("甘草", "炙甘草", "甘草节")
             for (right, role2), _, _ in row if role2 == "member" and right in ("甘遂", "大戟", "芫花", "海藻")}
    require(pairs == {(221, "甘草", "甘遂")} and ("preparation", "炙") in rich[221][1][3][2],
            ("主列相交", pairs))
    print("另接处理 99 项，50 个制本，等量比且同处理 17 对，移出 92/473，移入 263/492")
    print("两端在同一制本主列的记录", sorted(pairs))


def gaps(models, laws, targets, origins):
    """按原头原子反查来路。未给一个前件的正反值时，均不得读取相应来源。"""
    support = defaultdict(set)
    for i, row in enumerate(models):
        for a in row:
            support[a].add(i)
    seen, missing = 0, []
    for j in targets:
        b, h = laws[j][:2]
        for i in support[h]:
            seen += 1
            d = frozenset(b).difference(models[i])
            if d:
                require(any(set(laws[t][0]) <= set(models[i]) for t in origins[h]), ("无生效来路", i, h))
                missing.append((i, j, d))
    return seen, missing


def minimum(g, models, origins, targets, form, run, show):
    p = g["program"]
    laws, atoms = p["laws"], p["atoms"]
    chosen = set(form.values())
    seen, missing = gaps(models, laws, targets, origins)
    single = {a for _, _, d in missing if len(d) == 1 for a in d}
    pairs = {d for _, _, d in missing if not single & d}
    require((seen, len(missing), len(single), len(pairs)) == (34021, 1567, 74, 22)
            and all(len(d) == 2 for d in pairs) and len(set.union(*map(set, pairs))) == 44,
            "有限实例最小缺项组")
    print("有限列，见头、误读、必选、独立二选一、最少、极小方案",
          seen, len(missing), len(single), len(pairs), len(single)+len(pairs), 2**len(pairs))
    # 穷尽所有同头来路。不同制本时核对所查制本即可，其余情形查全部新增前件。
    W, seeds = set(), set()
    tested, diff = 0, 0
    for j in targets:
        b, h = laws[j][:2]
        x = set(b)
        a, = chosen & x
        for t in origins[h]:
            tested += 1
            y = set(laws[t][0])
            d = x - y
            if not d:
                continue
            diff += 1
            if y & chosen and a not in y:
                require(len(y & chosen) == 1, (j, t))
                need = {a}
            else:
                need = d
            W.update(need)
            for k in need:
                seeds.add(tuple(ordered_codes(y | (d - {k}))))
    require(diff == 559 and len(seeds) == 159 and len(W) == 102, (diff, len(seeds), len(W)))
    added = run(sorted(seeds))
    total, bad = gaps(added, laws, targets, origins)
    picks = {next(iter(d)): (i, j) for i, j, d in bad if len(d) == 1}
    require(set(picks) == W and all(W & d for _, _, d in missing + bad), "每项须有单缺见证")
    require(35481 in W - single and laws[24799][:2] == [[35481, 35503], 35502] and
            laws[28740][:2] == [[35503, 40365], 35502] and 28740 in origins[35502], "末卷回指")
    if show:
        for a, (i, j) in sorted(picks.items()):
            print("必选", a, atoms[abs(a)], "来源律", j, "见证输入", sorted(seeds)[i], sep="\t")
    print("比较同头有序对、非空差、反查输入、见头、误读", tested, diff, len(added), total, len(bad))
    print("任意有来路的单制本列，唯一最小复核集合", len(W), dict(Counter(atoms[abs(a)][0] for a in W)))


def trial_materials(doc, g, run, premises, same):
    """保留 16 条指定对应的全部前提。只归回本草主药条目，不转给制品。"""
    links = g["materials"]["links"]
    fields = records(doc, drugs(doc))
    table, _ = answers(fields)
    trial, records_at = [], []
    for link in links:
        js = [j for k in [*link["requires"], link["anchor"]] for j in branches(g, "joint", k)]
        require(len(js) == 1 + len(link["requires"]), link["source"])
        if link["selection"] == "主药":
            key = (link["number"], "main", link["material"])
            for it, f in fields[key]:
                if f["relation"] in ("功效", "主治", "毒性"):
                    js.extend(branches(g, "joint", it["id"]))
        records_at.append(js)
        # “有小毒”先肯定有毒，另由该结论接程度。不能把中间结论当成输入。
        trial.append(premises(*js) - {g["program"]["laws"][j][1] for j in js})
    out = run(trial)
    for js, row in zip(records_at, out):
        require(all(same(j, row) for j in js), "本草来源或药位缺项")
    require(len(links) == 16 and len(table["功效"][257, "main", "甘遂"]) == 3 and
            len(table["主治"][257, "main", "甘遂"]) == 5, "同一条的分项角色")
    print("本草原主体、既有材料对应、明确主药对应", len(fields), len(links),
          sum(l["selection"] == "主药" for l in links))


def trial_prescriptions(g, run, premises, same):
    laws, atoms = g["program"]["laws"], g["program"]["atoms"]
    # 这里的使能律有时是建议，有时为量或停止条件。对应到一个决定要另作解释。
    for j, k, body, h in (
        (26348, "SH07B.6@12", {37456, 37478, 37479}, 37477),
        (31944, "JG12B.5@13", {44188, -37478}, 44207),
        (47115, "BC000.12@2", {64862, 64864, 64866, 64867}, 64865),
        (47116, "BC000.12@3", {64862, 64864, 64869, 64870}, 64868),
        (24508, "SH05B.4@16", {35121, 35154, -35158}, 35157),
        (24506, "SH05B.4@14", {721, 35121, 35154, 35155}, 35153),
        (33502, "JG17B.17@18", {35790, 46127, 46147}, 46146),
        (36146, "WB01B.2@3", {49685, 49975}, 49974),
        (36142, "WB01B.1@1", {36559, 49685, 49965, 49966, 49967, 49968}, 49735),
    ):
        require(set(laws[j][0]) == body and laws[j][1] == h and j in branches(g, "joint", k),
                ("分支前后件", j))
    require(atoms[35158][0] == "observed_on" and atoms[721] == ["observed", "perspiration"]
            and atoms[37478] == ["response", "shizao", "purged"]
            and atoms[37479] == ["response", "shizao", "illness_persists"]
            and atoms[64864] == ["observed", "用毒药治病"], "原观察对象")
    require(not legal(atoms, {37456, 44188}), "不能一列选两个制本")
    def ten(which, down, persists, strong, governs):
        # 两个制本各一列。同一下否和未除证据在送入前固定。
        s = (26345 if strong else 26346) if which == 59 else (31941 if strong else 31942)
        given = premises(s, 51708, 51712, 51715, 51716)
        given |= {37478 if down else -37478, 37479 if persists else -37479}
        if governs:
            given |= premises(47116 if persists else 47115)
        return given
    cases = list(product((59, 222), (False, True), (False, True), (False, True), (False, True)))
    out = run([ten(*x) for x in cases])
    for (which, down, persists, strong, governs), row in zip(cases, out):
        require(same(26348, row) == (which == 59 and down and persists) and
                same(31944, row) == (which == 222 and not down) and
                same(47116, row) == (governs and persists) and
                same(47115, row) == (governs and not persists) and
                all(same(j, row) for j in (51708, 51712, 51715, 51716)), "十枣汤")
        require((64864 in row) == governs and
                same((26345 if strong else 26346) if which == 59 else (31941 if strong else 31942), row),
                "未给序录适用不可因毒性已见而自动转用")
    warm = [premises(24506, 24508), premises(24508, 36142, 36146),
            premises(36019, 36020, 36142, 36146), premises(33502),
            premises(24508, 36142), premises(31905, 31908, 31909, 31913)]
    found = run(warm)
    require(all(same(j, row) for js, row in zip(((24506, 24508), (24508, 36142, 36146),
                (36019, 36020, 36142, 36146), (33502,), (24508, 36142),
                (31905, 31908, 31909, 31913)), found) for j in js) and
            not same(36146, found[4]) and not same(24508, found[2]),
            "未加同指时保持两种恶寒记法和两方来源")
    print("十枣汤成对输入", len(out)//2, "桂枝汤及甘遂半夏汤单列", len(found))


def finite():
    """对照直接构造有量的下一服与消去量后的判据。两个数只代表相等、不等两种。"""
    truth = (False, True)
    opts = (None, *truth)
    count, kinds = 0, Counter()
    for e, p, little in product(opts, repeat=3):
        for narrow, bc, rx, ry, equal in product(truth, repeat=5):
            b = Fraction(1, 2)
            a = b if equal else 3*b
            before, after = set(), set()
            for d, y, l in product(truth, repeat=3):
                if any(x is not None and x != v for x, v in zip((e, p, little), (d, y, l))) or (l and not d):
                    continue
                s, j = d and y and (not narrow or l), not d
                for z in (None, 2*a, a+b, 3*(a+b)):
                    q = z == a+b
                    if bc and z != (2*a if y else None):
                        continue
                    if (s and not q) or (j and not q) or (rx and q and not s) or (ry and q and not j):
                        continue
                    before.add((s, j, q))
                for q in truth:
                    if bc and q != (y and equal):
                        continue
                    if (q and (not rx or s) and (not ry or j)) or (not q and not s and not j):
                        after.add((s, j, q))
            require(before == after, (e, p, little, narrow, bc, rx, ry, equal))
            count += 1
            kinds[len(before)] += 1
    print("十枣汤含缺项的读法对照", count, "触发与加量三项答案组数分布", dict(sorted(kinds.items())))
    # 第十坐标按原次序 0、1、2、3 试取。只变计数联系，不增补原味。
    for code, pr, binder, pre, mix, left, right in product(range(4), *([truth]*6)):
        brute = any(35+v+h == 36 and 10+u+j == 10 and (not pr or v == u) and
                    (not binder or h == j) and code == 2*v+h and 3+k+x == 4 and
                    not (pre and x) and (not mix or x == h) and not (k and left and right)
                    for v, h, u, j, k, x in product(truth, repeat=6))
        analytic = not (pre and left and right) and (
            (code == 1 and not binder and not (mix and pre)) or
            (code == 2 and not pr and not (mix and left and right)))
        require(brute == analytic, ("蜜位联系", code, pr, binder, pre, mix, left, right))
    print("蜜、禁配和第十坐标对照", 4*2**6)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--details", action="store_true", help="列出补接位置及逐撤见证")
    parser.add_argument("--lean", action="store_true", help="同时以项目 Lean 入口重放所有列")
    args = parser.parse_args()
    doc = read_document()
    g = joined(doc["global"])
    p = g["program"]
    laws, atoms = p["laws"], p["atoms"]
    active = list(accepted(laws, "joint"))
    ids, old, original = expand(g, "joint")
    base = g["joint_witness"]["profiles"]["joint"]["common_model"]
    common = set(base["common"])
    shared = set(g["instantiation"]["shared_atoms"])
    shared |= {-a for a in shared}
    require(active == original["active"] and len(active) == 53382 and len(ids) == 10134 and
            ids == base["columns"] and len(common) == 34, "完整有据联合表")
    _audit(p, active, dict(original, inputs=old["inputs"]))
    check_models(original["model"], shared, common)
    probes, answers_seen = [], []
    def run(inputs):
        require(all(legal(atoms, set(x)) for x in inputs), "不合法的试验输入")
        seeds = [list(ordered_codes(common | set(x))) for x in inputs]
        result = _solve(p, active, seeds)
        _audit(p, active, dict(result, inputs=seeds))
        require(not result["bad"], ("试验列冲突", result["bad"][:1]))
        check_models(result["model"], shared, common)
        require(all(legal(atoms, set(x)) for x in result["model"]), "见证中的多制本或时间相斥")
        probes.extend(seeds)
        answers_seen.extend(result["model"])
        return result["model"]

    def premises(*js):
        require(all(j in live for j in js), ("未生效", js))
        return {a for j in js for a in laws[j][0]}

    def same(j, row):
        return premises(j) <= set(row) and laws[j][1] in row

    live = set(active)
    forms, _ = catalogue(doc)
    check_process(doc)
    items = {it["id"]: it for loc in doc["research"]["locations"] for it in loc["items"]}
    form = {a[1]: i for i, a in enumerate(atoms) if a and a[0] == "formulation"}
    refs = {k for row in g["objects"]["index"]["recipes"] for group in row for k in group}
    clauses = {k: i for i, r in enumerate(g["recipes"]) for k in r["clauses"]}
    script = {j for k in clauses for j in branches(g, "joint", k)}
    targets = {j for k, i in clauses.items() for j in branches(g, "joint", k) if form[i] in laws[j][0]}
    require((len(forms), len(form), len(refs), len(clauses), len(script)) == (524, 524, 6089, 10574, 10258)
            and script - targets == {36022, 30904, 31035}, "制本、药位、分项和生效律范围")
    origins = defaultdict(list)
    for j in active:
        origins[laws[j][1]].append(j)
    require({t for j in targets for t in origins[laws[j][1]]} - targets == {28740}, "遗漏同头来路")
    print("完整律、规定列、制本、方文分项、直接带制本的律、不同结论",
          len(active), len(ids), len(forms), len(clauses), len(targets), len({laws[j][1] for j in targets}))
    extend_slots(g, forms, items, form, refs, args.details)
    seeds = sorted({tuple(ordered_codes(common | premises(j))) for j in script})
    fresh = run(seeds)
    by_seed = dict(zip(seeds, fresh))
    require(len(fresh) == 1321 and all(same(j, by_seed[tuple(ordered_codes(common | premises(j)))])
                                     for j in script), "方文前件的实际激活")
    minimum(g, original["model"]+fresh, origins, sorted(targets), form, run, args.details)
    trial_materials(doc, g, run, premises, same)
    trial_prescriptions(g, run, premises, same)
    allowed = g["open_models"]["product"]["allowed"]
    require(allowed[9] == [1, 2] and prod(map(len, allowed[:9])) == 60480, "未决十案")
    finite()
    print("追加列总计、其中不同输入", len(probes), len(set(map(tuple, probes))))
    if args.lean:
        replay([(old, original, None), (dict(p, inputs=probes),
            dict(active=active, model=answers_seen, bad=[]), None)])


if __name__ == "__main__":
    main()
