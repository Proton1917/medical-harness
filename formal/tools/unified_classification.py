"""三系同诊、补证和转属。只读正式表，候选对应及多诊表均在内存中构造。"""
import argparse
from collections import Counter
from io import StringIO
from itertools import product
import os
from pathlib import Path

from global_closure import accepted
from global_conflicts import legal
from global_document import load
from global_ledger import require
from global_math import freeze
from global_named import joined
from global_replay import emit, invoke
from global_solver_options import _options
from global_solver_trials import _solve, _audit
from global_state_space import _given
from global_witness import expand

DATA = Path(__file__).resolve().parents[2] / "data" / "medical-harness.json"
J, W, H, TOPIC, WARM = 38031, 53140, 32218, 2503, 48727
BOTH, FACE, PRESS = 53130, 2445, 32222
UP, MID, LATER_MID, LATER_LOW = 71938, 71933, 71936, 71937
TRIAD = {38037, 38038, 6933}
GRAIN = {38506}
WU = {WARM, -49493, -49494, -49497, -33774, *range(53130, 53138)}
CONTEXT = {32210, 32219}
SIGNS = {FACE, 19997, 23639, 23922, 32220, 32221, PRESS, 32223}
HEART = CONTEXT | SIGNS
REVIEW = {35965, 39671, 39672}
BASE = TRIAD | WU | (HEART - {FACE})
# 与 Lean 的 joint 对应，选择无食谷欲呕、非第384条复核、非不愈。
JOINT = BASE | {-38506, -39671, -39672, -35965}
NO_INTERIOR = JOINT - {38038} | {-38038}
END = NO_INTERIOR - {-x for x in REVIEW} | REVIEW
START = NO_INTERIOR - {BOTH} | {-BOTH, FACE}
# 后两项是第384条本次复核、顺传到下焦的试验标记；不占用旧表词号。
EXTRA = (("review_here",), ("site", "WB", "current", "下焦"))


def mapping(g, detail):
    p = g["program"]
    active = g["profiles"]["joint"]["active"]
    shared = g["instantiation"]["profiles"]["joint"]["shared"]
    fixed = set(shared["forced_or_selected"])
    require(shared["extension"] and fixed == set(g["clinical"]["profiles"]["joint"]["common"])
            and len(fixed) == 34 and len(active) == 53382
            and active == list(accepted(p["laws"], "joint")), "有据联合或共同量已变")
    require(_given(g) == BASE | {TOPIC}, "同诊分项已变")
    ids = {freeze(t): i for i, t in enumerate(p["atoms"]) if i}
    for i, term in ((J, ("class", "SH", "阳明")), (W, ("class", "WB", "阳明温病")),
                    (H, ("class", "NJ16", "心")), (38506, ("observed", "食谷欲呕")),
                    (PRESS, ("exam", "pressure", "脐上", "按之牢若痛")),
                    (32215, ("exam", "pressure", "脐左", "按之牢若痛")),
                    (34973, ("observed", "induced_sweating")), (3759, ("observed", "不治")),
                    (35965, ("observed", "不愈")), (39672, ("observed", "历经后")),
                    (34927, ("class", "SH", "太阳")), (52418, ("class", "WB", "上焦病")),
                    (50185, ("class", "WB", "中焦病")), (UP, ("site", "WB", "current", "上焦")),
                    (MID, ("site", "WB", "current", "中焦"))):
        require(ids[term] == i, ("观察错位", i, term))
    require(all(x not in ids for x in EXTRA), "试验标记已存在")
    def match(j, k, b, h):
        xs, y, _, refs = p["laws"][j]
        require(j in active and refs.get(k, 0) & 4 and set(xs) == b and h == y, (j, k))
        if detail:
            print("来源", j, k, xs, "→", h)
    match(26781, "SH08A.5@5", TRIAD | {TOPIC}, 38036)
    match(53293, "link/state.SH08A.5@5", {38036}, J)
    match(27122, "SH08E.11@1", GRAIN | {TOPIC}, 36553)
    match(53747, "link/state.name.SH08E.11@1", {36553}, J)
    match(28094, "SH13.5@13", REVIEW | {TOPIC}, -39670)
    match(38394, "WB02A.3@1", WU, 53129)
    match(38395, "WB02A.3@2", WU, 53138)
    match(53302, "link/state.WB02A.3@1", {53129}, MID)
    match(53303, "link/state.WB02A.3@2", {53138}, W)
    match(53313, "link/state.face", {BOTH}, FACE)
    match(53315, "link/state.pulse.心", HEART, H)
    match(22559, "NJ16.6@10", CONTEXT | {-x for x in SIGNS}, -H)
    match(36068, "WB01A.20@1", {WARM}, 33957)
    match(37047, "WB01D.17@8", {WARM, -49493, -49494}, 33957)
    match(25168, "SH06A.45@2", {TOPIC, 3289}, 34667)
    match(53688, "norms", {33957, 34667}, 0)
    match(35837, "WB01A.7@1", {WARM}, 49552)
    match(53300, "link/state.WB01A.7@1", {49552}, 71931)
    for i, k in enumerate((49493, 49494, 49497)):
        match((35796, 35797, 35800)[i], "WB01A.3@" + str(k - 49488), {k}, WARM)
    for j, k, h in ((26772, 2, 38032), (26775, 3, 38034), (26778, 4, 38035)):
        match(j, "SH08A.5@" + str(k), {34927, 34973}, h)
    for i, x in enumerate((52418, 50185)):
        key = "WB02A.5@" + str(24+i)
        match(38464+i, key, {3759, x}, 53240+i)
        match(53306+i, "link/state." + key, {53240+i}, LATER_MID+i)
    return fixed, set(g["instantiation"]["shared_atoms"])


def bridge(body, head, key):
    return [sorted(body, key=abs), head, "bridge", {"trial/" + key: 4}]


def extended(p):
    here = len(p["atoms"])
    laws = [bridge([W], WARM, "WB02A.3/warm"), bridge([W], MID, "WB02A.3/current"),
            bridge([here, -39670], -J, "SH13.5@13/current")]
    return dict(p, laws=p["laws"] + laws, atoms=p["atoms"] + list(EXTRA))


def run(p, fixed, shared, inputs, name):
    active = list(accepted(p["laws"], "joint"))
    rows = [sorted(x | fixed) for x in inputs]
    assignment = _solve(p, active, rows)
    _audit(p, active, dict(assignment, inputs=rows))
    for i, m in enumerate(assignment["model"]):
        if m:
            require({x for x in m if abs(x) in shared} == fixed, (name, i, "公共量改变"))
    opts = _options(p, "joint", active, None)[0]
    counts = Counter(o["trigger"] for o in opts.values())
    hits = sum(counts.get(x, 0) for m in assignment["model"] for x in m)
    print(name, "律", len(active), "真析取", len(opts), "触发", hits,
          "本批输入", len(rows), "冲突", len(assignment["bad"]), flush=True)
    return dict(p, inputs=rows), dict(assignment, active=active), None


class Tests:
    def __init__(self):
        self.index = {}
        self.labels = {}

    def add(self, facts):
        key = frozenset(facts)
        return self.index.setdefault(key, len(self.index))

    def ask(self, label, facts, queries):
        require(label not in self.labels, ("重复问题", label))
        self.labels[label] = [self.add(facts)] + [
            (self.add(facts | {x}), self.add(facts | {-x})) for x in queries]

    def read(self, block, detail):
        inputs = list(self.index)
        ans = {}
        run = block[1]
        bad = {x["input"]: x for x in run["bad"]}
        for label, (base, *pairs) in self.labels.items():
            if base in bad:
                require(all(y in bad and n in bad for y, n in pairs), label)
                ans[label] = "冲突"
            else:
                require(all(y not in bad or n not in bad for y, n in pairs), label)
                ans[label] = "".join("非" if y in bad else "是" if n in bad else "?" for y, n in pairs)
            if detail:
                print(label, ans[label], "原始证据", sorted(inputs[base]),
                      "反证", [(i, bad[i]["derivation"], bad[i]["reason"]) for i in
                              [base, *(v for pair in pairs for v in pair)] if i in bad])
        return ans


def static_cases(here):
    tests = Tests()
    records = {
        "同诊": JOINT, "非温病": JOINT - {WARM} | {-WARM},
        "湿温": JOINT - {-49494} | {49494}, "无内实": NO_INTERIOR,
        "历经复核": END | {here}, "前诊仍给三候": END - {-38038} | {38038},
        "同诊仍给三候": END - {-38038} | {38038, here},
        "只给病名": {W} | (HEART - {FACE}),
        "给面目俱赤": {BOTH} | (HEART - {FACE}),
        "给面赤": HEART, "按诊移位": JOINT - {PRESS} | {32215},
        "八项全无": TRIAD | CONTEXT | {-x for x in SIGNS},
        "明否上焦起病": TRIAD | {-71931}, "明否当前上焦": TRIAD | {-UP},
        "吴氏病名和中焦明否": {W, -MID},
        "太阳发汗": {34927, 34973}, "上焦未治": {3759, 52418}, "中焦未治": {3759, 50185},
    }
    for label, row in records.items():
        tests.ask(label, row | {TOPIC}, (J, W, H, MID, WARM, -39670, 38035, LATER_MID, LATER_LOW))
    for x in sorted(HEART - {FACE}):
        tests.ask("心例撤" + str(x), JOINT - {x} | {TOPIC}, (H,))
    return tests


def menus(tests):
    # 满足单调条件时，极大失败集的反例覆盖所有其子集。极小成功集的反证覆盖超集。
    plans = []
    for q, target, support in ((W, J, [TRIAD, GRAIN]), (J, W, [WU])):
        items = sorted(set().union(*support))
        all_sets = [frozenset(x for x, take in zip(items, m) if take)
                    for m in product((False, True), repeat=len(items))]
        failed = {s for s in all_sets if not any(s >= group for group in support)}
        maximal = [s for s in failed if all(s | {x} not in failed for x in set(items)-s)]
        for source in (set(), {q}):
            keys = {}
            for s in [*support, *sorted(maximal, key=sorted), set(items),
                      *(g - {x} for g in support for x in sorted(g))]:
                if frozenset(s) not in keys:
                    name = "补证" + str(len(tests.labels))
                    tests.ask(name, s | source | {TOPIC}, (target,))
                    keys[frozenset(s)] = name
            plans.append((target, source, all_sets, support, maximal, keys))
    return plans


def verify_menus(plans, results):
    for target, source, choices, minima, maximal, keys in plans:
        for s, key in keys.items():
            expected = "是" if any(g <= s for g in minima) else "?"
            require(results[key] == expected, (key, s, expected, results[key]))
        for s in choices:
            yes = any(g <= s and results[keys[frozenset(g)]] == "是" for g in minima)
            no = any(s <= m and results[keys[m]] == "?" for m in maximal)
            require(yes != no, ("覆盖有误", target, s))
        print("补证", sorted(source), "→", target, "覆盖", len(choices), "极小组", list(map(sorted, minima)),
              "极大不足组数", len(maximal))


def required(g, p, ext, fixed, shared, detail):
    cols, legacy, old = expand(g, "joint")
    rows = [set(r) for r in legacy["inputs"]]
    require(len(rows) == len(set(cols)) == 10134, "规定输入范围变动")
    origin = run(p, fixed, shared, rows, "T 规定列")[1]
    require(origin == old, "重建模型与原共同模型不同")
    revised = run(ext, fixed, shared, rows, "T+ 规定列")[1]
    require(not revised["bad"], "新对应排除了规定输入")
    changed = [(c, set(x), set(y)) for c, x, y in zip(cols, old["model"], revised["model"]) if x != y]
    require(len(changed) == 1, ("规定列变化数", len(changed)))
    col, x, y = changed[0]
    additions = y - x
    require(x < y and rows[cols.index(col)] - fixed == {W, TOPIC}
            and len(additions) == 31 and {WARM, MID, 33957} <= additions, "病名承接改变")
    print("规定列中仅", col, "改变，新增", len(additions), "项")
    # 每项都从具体前件重建，禁止只依据两个模型的差集把可选补值说成必然。
    known = set(x)
    while known != y:
        before = len(known)
        for j in revised["active"]:
            need, head, _, refs = ext["laws"][j]
            if head in additions and head not in known and known.issuperset(need):
                known.add(head)
                if detail:
                    print("新增", j, refs, need, "→", head, ext["atoms"][abs(head)])
        require(len(known) > before, "新增项无前向依据")


def sweat(p, ext, fixed, shared):
    from global_conflicts import relevant
    facts = {TOPIC, W, 3289}
    require(facts <= relevant(p["laws"], list(accepted(p["laws"], "joint")))[0]
            and legal(p["atoms"], facts), "脉浮例超出外给域")
    rules = (25168, len(p["laws"]), 36068, 53688)
    require([ext["laws"][j][:2] for j in rules] == [
        [[TOPIC, 3289], 34667], [[W], WARM], [[WARM], 33957], [[33957, 34667], 0]],
        "同次许可、禁令或同法对应改变")
    # 撤律只需为同一列构造见证，每次仍回代其余全表及析取。
    inputs = [facts] + [facts - {x} for x in sorted(facts)]
    original = run(p, fixed, shared, inputs, "汗法 T")
    revised = run(ext, fixed, shared, inputs, "汗法 T+")
    require(not original[1]["bad"] and revised[1]["bad"] == [
        {"input": 0, "derivation": list(rules[:3]), "reason": [["denial", rules[3]]]}],
        "发汗试验失配")
    for j in rules:
        active = [k for k in revised[1]["active"] if k != j]
        one = [revised[0]["inputs"][0]]
        test = _solve(ext, active, one)
        _audit(ext, active, dict(test, inputs=one))
        require(not test["bad"] and {a for a in test["model"][0] if abs(a) in shared} == fixed,
                ("撤律后仍无合格模型", j))
    print("新增相冲", sorted(facts), rules, "逐撤三项输入及四条律均有模型")


def sweat_scope(p, ext, fixed, shared):
    """方论仅及初受或仅及在上焦是试读。第二十五条注文另有独立禁令。"""
    initial = 53247
    require(dict(p["atoms"][initial][1]) == {"op": "phase", "phase": "初受", "scope": "course"},
            "初受阶段变化")
    base = {TOPIC, W, 3289}
    rows = [base, base | {initial}, base | {UP}, base | {-49493}, base | {-49494},
            base | {-49493, -49494}, {TOPIC, 3289, -UP, -initial} | WU]
    out = []
    for scope, fail in ((None, {6}), (WARM, set(range(7))),
                        (initial, {1, 5, 6}), (UP, {2, 5, 6})):
        program = p if scope is None else ext
        if scope in (initial, UP):
            rules = ext["laws"].copy()
            rules[36068] = [[WARM, scope], *rules[36068][1:]]
            program = dict(ext, laws=rules)
        test = run(program, fixed, shared, [*rows, {TOPIC, W}], "方论条件 " + str(scope))
        bad = {r["input"]: r["derivation"] for r in test[1]["bad"]}
        require(set(bad) == fail, ("方论适用条件", scope, bad))
        if scope in (initial, UP):
            require(37047 in bad[5] and 37047 in bad[6] and 36068 not in bad[6],
                    "漏检独立禁令")
        print("各列相冲依据", bad)
        out.append(test)
    return out


def replicate(ext, shared):
    """四个诊次各有整套有据联合。共同量沿原号，仅局部谓词改号。
    一条边的开关表示独立核准的同发作有序对应，不以终点答案定义。"""
    stride = len(ext["atoms"])
    atoms, laws, opts = ext["atoms"] * 4, [], []
    def at(n, x):
        if not x or abs(x) in shared:
            return x
        return x + (n * stride if x > 0 else -n * stride)
    # 核对 packed_visits 的同号条件。正号逐个核实，负号用相同编码取反。
    seen = set()
    for n in range(4):
        for a in range(1, stride):
            b = at(n, a)
            require((b in seen) == (n > 0 and a in shared) and b > 0 and at(n, -a) == -b
                    and (b if b in shared else b % stride) == a, (n, a, b))
            seen.add(b)
        offset = len(laws)
        for b, h, role, sources in ext["laws"]:
            laws.append([[at(n, a) for a in b], at(n, h), role, sources])
        for option in ext["options"]:
            entry = dict(option, trigger=at(n, option["trigger"]),
                         members=[[at(n, a), at(n, b)] for a, b in option["members"]])
            if entry["operator"] == "any":
                entry["denial"] += offset
            opts.append(entry)
    controls = []
    for n in range(3):
        marker = len(atoms)
        atoms.append(("linked_next", n))
        controls.append(marker)
        for source, target in ((38035, J), (LATER_MID, MID), (LATER_LOW, stride - 1)):
            laws.append(bridge([marker, at(n, source)], at(n+1, target), "next/" + str(n)))
    return dict(ext, laws=laws, atoms=atoms, options=opts), at, controls


def trajectories(ext, fixed, shared, detail):
    p, at, links = replicate(ext, shared)
    tests = Tests()
    here = len(ext["atoms"]) - 2
    low = here + 1
    def add(n, values):
        return {at(n, v) for v in values}
    def gates(events):
        return {k for k, a, b in zip(links, events, events[1:])
                if a[:-1] == b[:-1] and a[-1] < b[-1]}
    standard = [(1, 1, 1, n) for n in range(4)]
    require(gates(standard) == set(links), "同次发作先后失配")
    # 上焦病、中焦病是所选设例另给的背景。未由病位自动倒推病类。
    def path(first_j):
        rows = [START, START if first_j else NO_INTERIOR, NO_INTERIOR, END | {here}]
        tagged = []
        for i, r in enumerate(rows):
            loc = {UP if i < 3 else -UP, -low if i < 3 else low}
            middle = i >= 2 or (i == 1 and not first_j)
            loc.add(MID if middle else -MID)
            if i < 3:
                loc.add(52418)
                if middle:
                    loc.add(50185)
                if i == (0 if first_j else 1):
                    loc |= {34927, 34973, -3759}
                else:
                    loc |= {3759, -34973, -38033, -33831}
            tagged.append(add(i, r | {TOPIC} | loc))
        return set().union(*tagged)
    selection = {}
    for first_j in (True, False):
        base = path(first_j)
        for aligned in (True, False):
            facts = base | (set(links) if aligned else set())
            # 不给答案时单问每一诊。另查所有八个肯否的联合答案。
            tests.ask(("病程", first_j, aligned), facts, [at(n, x) for n in range(4) for x in (J, W, H)])
            for bits in product((False, True), repeat=8):
                signs = {at(i//2, (J, W)[i % 2] * (1 if v else -1)) for i, v in enumerate(bits)}
                selection[first_j, aligned, bits] = tests.add(facts | signs)
    # 逐一撤去终点病位，核对是真的由顺传所限，还是本诊自己已给足。
    for first_j in (True, False):
        base = path(first_j) - {at(3, low), at(3, MID)}
        for aligned in (True, False):
            tests.ask(("病位", first_j, aligned), base | (set(links) if aligned else set()),
                      (at(3, low), at(3, MID), at(3, W)))
    # 不用首条症候，或不借下一诊所见，隔离三种正向边各自的贡献。
    # 有关证据按身份进入各自列，绝不把他人的面赤或不同诊次的按诊移入本次。
    actions = [
        ("六经", {34927, 34973}, J), ("上中", {3759, 52418}, MID), ("中下", {3759, 50185}, low)]
    keys = {
        "有序": (1, 1, 1, 1), "换人": (2, 1, 1, 1), "换病程": (1, 2, 1, 1),
        "换发作": (1, 1, 2, 1), "同时": (1, 1, 1, 0), "倒序": (1, 1, 1, -1)}
    for kind, start, target in actions:
        for desc, event in keys.items():
            facts = add(0, start | {TOPIC}) | add(1, {TOPIC}) | gates([standard[0], event])
            tests.ask((kind, desc), facts, [at(1, target)])
    for i, loc in enumerate((BOTH, PRESS)):
        home = (HEART - {FACE} | {BOTH, TOPIC}) - {loc}
        for desc, other in (("同诊", standard[0]), ("换人", keys["换人"]), ("错时", standard[1])):
            dest = int(other != standard[0])
            tests.ask(("心例", i, desc), add(0, home) | add(dest, {TOPIC, loc}), [at(0, H)])
    for aligned in (True, False):
        facts = add(0, {TOPIC, 34927, 34973}) | add(1, REVIEW | {TOPIC, here})
        tests.ask(("复核", aligned), facts | ({links[0]} if aligned else set()), [at(1, J)])
    block = run(p, fixed, shared, list(tests.index), "四诊联合")
    results = tests.read(block, detail)
    for kind, _, _ in actions:
        for desc in keys:
            require(results[kind, desc] == ("是" if desc == "有序" else "?"), (kind, desc))
    for i in range(2):
        for desc in ("同诊", "换人", "错时"):
            require(results["心例", i, desc] == ("是" if desc == "同诊" else "?"), ("心例", i, desc))
    require(results["复核", True] == "冲突" and results["复核", False] == "非", "复核错接")
    for first_j, aligned in product((True, False), repeat=2):
        winner = (False, False, first_j, not first_j, True, True, False, True)
        feasible = set()
        for bits in product((False, True), repeat=8):
            # 首条给出 W，当次明否中焦排除 W。J 的转属只落在所指后诊。
            expected = bits[1::2] == winner[1::2] and not bits[6] and (
                not aligned or bits[2 if first_j else 4])
            observed = bool(block[1]["model"][selection[first_j, aligned, bits]])
            require(expected == observed, ("八项联合答案失配", first_j, aligned, bits, observed))
            if observed:
                feasible.add(bits)
        require(winner in feasible, ("构造病程不可达", winner))
        sites = results["病位", first_j, aligned]
        require(sites == ("是是是" if aligned else "?是是"), ("传变终点", sites))
        print("先给仲景转属", first_j, "跨诊对应", aligned, "JW联合补全", len(feasible),
              "四诊JWH", results["病程", first_j, aligned], "末诊下中W", sites)
    return block


def replay(blocks):
    # 解释执行，不在本任务内构建可执行文件。
    os.environ["MEDICAL_HARNESS_REPLAY"] = "interpreted"
    print(invoke(["--run", "Replay.lean"], emit(blocks), len(blocks)), flush=True)
    buf = StringIO()
    def write(values):
        buf.write(" ".join(map(str, values)) + "\n")
    write([len(blocks)])
    for p, run0, _ in blocks:
        active = run0["active"]
        options = _options(p, "joint", active, None)[0]
        good = [(xs, m) for xs, m in zip(p["inputs"], run0["model"]) if m]
        pos = {k: i for i, k in enumerate(active)}
        write([len(active), len(options), len(good)])
        for j in active:
            need, head = p["laws"][j][:2]
            write([head, *need])
        for opt in options.values():
            write([opt["trigger"], pos[opt["denial"]], *(v for pair in opt["members"] for v in pair)])
        write(sorted({x for row in p["inputs"] for x in row}))
        for xs, model in good:
            write(xs)
            write(model)
    print(invoke(["--run", "ReplayOptions.lean"], buf.getvalue(), len(blocks)), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--detail", action="store_true", help="列出对应、输入与冲突推导")
    parser.add_argument("--replay", action="store_true", help="另在 Lean 解释器逐表重放专题输入")
    args = parser.parse_args()
    g = joined(load(DATA)["global"])
    fixed, shared = mapping(g, args.detail)
    p = g["program"]
    ext = extended(p)
    required(g, p, ext, fixed, shared, args.detail)
    sweat(p, ext, fixed, shared)
    scope_blocks = sweat_scope(p, ext, fixed, shared)
    tests = static_cases(len(p["atoms"]))
    plans = menus(tests)
    for facts in ({TOPIC, W, 3289}, {TOPIC, W}, {TOPIC, 3289}, {W, 3289}):
        tests.add(facts)
    blocks = []
    for label, program in (("T", dict(p, atoms=ext["atoms"])), ("T+", ext)):
        block = run(program, fixed, shared, list(tests.index), label)
        blocks.append(block)
        ans = tests.read(block, args.detail)
        verify_menus(plans, ans)
        for key in ("同诊", "非温病", "湿温", "无内实", "历经复核", "前诊仍给三候", "同诊仍给三候",
                    "只给病名", "给面目俱赤", "给面赤", "按诊移位", "八项全无", "明否上焦起病", "明否当前上焦",
                    "吴氏病名和中焦明否", "太阳发汗", "上焦未治", "中焦未治"):
            print(label, key, ans[key])
        require(all(ans["心例撤"+str(x)] == "?" for x in HEART - {FACE}), "缺心例条件仍强制归心")
        expected = ("是?是", "?是是", "是是是", "是??", "?是?") if label == "T" else (
            "是非是", "非是是", "冲突", "是非?", "冲突")
        checks = ["非温病", "历经复核", "同诊仍给三候", "明否上焦起病", "吴氏病名和中焦明否"]
        require(tuple(ans[k][:3] for k in checks) == expected, label)
        require(ans["同诊"][:3] == "是是是" and ans["湿温"][:3] == "是?是" and
                ans["无内实"][:3] == "?是是" and ans["前诊仍给三候"][:3] == "是是是" and
                ans["只给病名"][2] == "?" and ans["给面目俱赤"][2] == ans["给面赤"][2] == "是" and
                ans["按诊移位"][2] == "?" and ans["八项全无"][2] == "非" and
                ans["明否当前上焦"][1] == "?" and ans["太阳发汗"][6] == "是" and
                ans["上焦未治"][7] == "是" and ans["中焦未治"][8] == "是", label)
    strong = dict(ext, laws=ext["laws"] + [bridge([W], BOTH, "WB02A.3/face")])
    alt = Tests()
    alt.ask("倒推首条面目俱赤", HEART - {FACE} | {TOPIC, W}, (H,))
    alt.ask("反例", HEART - {FACE} | {TOPIC, W, -FACE, -BOTH}, (H,))
    for program, expected in ((ext, ("?", "?")), (strong, ("是", "冲突"))):
        block = run(program, fixed, shared, list(alt.index), "反向读法")
        results = alt.read(block, args.detail)
        require(tuple(results.values()) == expected, results)
        blocks.append(block)
    blocks.extend(scope_blocks)
    blocks.append(trajectories(ext, fixed, shared, args.detail))
    if args.replay:
        replay(blocks)


if __name__ == "__main__":
    main()
