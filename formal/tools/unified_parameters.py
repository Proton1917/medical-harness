"""规定共存列的全部共享取值和各列真析取投影。读取完整表，在内存中逐组试加严格律。"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import prod
from pathlib import Path

from global_clinical import _eligible
from global_closure import accepted, consequences
from global_document import load
from global_instantiation import _boundary
from global_ledger import require
from global_named import joined
from global_program import TOPIC
from global_solver_options import _options
from global_solver_trials import _audit

DATA = Path(__file__).resolve().parents[2] / "data" / "medical-harness.json"
WET = {53458, 53459, 53460}
TRIALS = {53319: (34623, 14111), 53458: (16561, 10331)}
PAIRS = {
    "SW35.27@2": (6230, 6231), "WB01A.10@2": (49686, 49687),
    "WB03A.3@7": (57600, 57601), "WB03E.23@2": (59104, 59105), "WB04A.3@16": (61584, 61585)
}


def subsets(xs):
    values = sorted(xs)
    for size in range(len(values)+1):
        yield from map(frozenset, combinations(values, size))


def shape(p, active, strict, shared, inputs):
    """与 Lean 的 Shape 对照。任何中间表都保留成员与阻挡项的相斥律。"""
    laws = p["laws"]
    opts, each, blocks = _options(p, "joint", active, None)
    require((opts, each, blocks) == _options(p, "strict", strict, None), "真析取清单发生变化")
    triggers = {o["trigger"] for o in opts.values()}
    visible = triggers | set(blocks)
    require(len(opts) == len(triggers) and triggers.isdisjoint(blocks)
            and all(a > 0 for a in visible) and visible.isdisjoint(shared)
            and all(b not in visible and abs(b) not in shared for b in blocks.values()),
            "析取读数、共享位或阻挡重合")
    require(not any(-a in visible for xs in inputs for a in xs), "输入直接给出候选反面")
    denials = {frozenset(laws[j][0]) for j in active if not laws[j][1]}
    guards = {o["denial"] for o in opts.values()}
    require(all(b == -a or {a, b} in denials for a, b in blocks.items()), "成员与阻挡可以同取")
    border = set()
    for j in strict:
        body, y = laws[j][:2]
        require(body and -y not in visible, ("空前件或可推出候选反面", j))
        if any(abs(a) in shared for a in body):
            require(all(abs(a) in shared for a in body) and (not y or abs(y) in shared),
                    ("共享量可触发局部后件", j))
            border.add(j)
        if visible.intersection(body):
            require(j in guards or any(x in blocks and blocks[x] in body for x in body),
                    ("新增读数可触发其他约束", j))
    return opts, blocks, border


def components(opts):
    """共用一个成员时，不能把两个触发式的计数相乘。"""
    groups = []
    for o in opts.values():
        members = {x for x, _ in o["members"]}
        linked = {o["trigger"]: members}
        keys = set(members)
        keep = []
        for old, rows in groups:
            if keys & old:
                linked.update(rows)
                keys.update(old)
            else:
                keep.append((old, rows))
        groups = keep + [(keys, linked)]
    require(sum(len(m) for m, _ in groups) == len(set().union(*(m for m, _ in groups))),
            "分量之间仍共用成员")
    return groups


def factor_count(rows, members, must, banned):
    """枚举同列这一分量的全部正面成员集合。其余已具成员的触发位可以另取。"""
    required = must & rows.keys()
    n = 0
    for chosen in subsets(members - must - banned):
        marked = chosen | (members & must)
        possible = {t for t, m in rows.items() if m & marked}
        if possible >= required:
            n += 2 ** len(possible - required)
    return n


def option_projection(ids, opts, blocks, facts, details):
    """在每列比较所有触发位、所有正面成员的联合回答。另列只看强制触发处的较小问题。"""
    groups = components(opts)
    require((len(opts), len(blocks), len(groups)) == (111, 256, 107), "析取连接结构变化")
    at = defaultdict(set)
    denied = defaultdict(set)
    for x, i in facts:
        at[i].add(x)
    for a, b in blocks.items():
        for i in at:
            if b in at[i]:
                denied[i].add(a)
    count = Counter()
    for members, rows in groups:
        ordinary = factor_count(rows, members, set(), set())
        count[ordinary] += len(ids)
        for i, have in at.items():
            if have & (members | rows.keys()) or denied[i] & members:
                require(not have & denied[i] and all(m - denied[i] for m in rows.values()),
                        ("相斥或所有候选均受阻", i))
                n = factor_count(rows, members, have, denied[i])
                require(n, ("析取分量不能组合", i, rows))
                count[ordinary] -= 1
                count[n] += 1
    hits = [(i, z) for i in at for z, o in opts.items() if o["trigger"] in at[i]]
    width = Counter(len(opts[z]["members"]) for i, z in hits)
    terms = [(i, a) for i, z in hits for a, _ in opts[z]["members"]]
    require(len(set(terms)) == len(terms) and all(a not in at[i] | denied[i] for i, a in terms),
            "强制触发处有既定、重用或不可取的成员")
    if details:
        for i, z in sorted(hits):
            print("触发", i, opts[z]["source"], [a for a, _ in opts[z]["members"]])
        print("强制成员", sorted((i, x) for x, i in facts if x in blocks))
        print("排除成员", sorted((i, x) for i in denied for x in denied[i]))
    print("强制触发 列、式、次数、成员位", len({i for i, _ in hits}), len({z for _, z in hits}),
          len(hits), len(terms), "宽度", dict(sorted(width.items())))
    print("每次只取一项、允许非空子集",
          prod(k**n for k, n in width.items()), prod((2**k - 1)**n for k, n in width.items()))
    print("全部正面读数 必取、排除、未定", len(hits)+sum(x in blocks for x, _ in facts),
          sum(map(len, denied.values())),
          len(ids)*(len(opts)+len(blocks))-len(hits)-sum(x in blocks for x, _ in facts)
          -sum(map(len, denied.values())))
    print("联合投影数", " × ".join(f"{k}^{n}" for k, n in sorted(count.items()) if n))
    return +count


def check_assignments(p, active, inputs, live, shared, fixed, opts, blocks, cfg="joint"):
    """两个端点按原验收器逐条回代。中间赋值由投影定理及逐分量枚举覆盖。"""
    local = [set() for _ in inputs]
    for a, cols in live.items():
        if abs(a) not in shared:
            for i in cols:
                local[i].add(a)
    for full in (False, True):
        models = []
        for v in local:
            w = v | fixed
            if full:
                w.update(x for x, b in blocks.items() if b not in v)
                w.update(o["trigger"] for o in opts.values() if any(a in w for a, _ in o["members"]))
            else:
                for o in opts.values():
                    if o["trigger"] in v:
                        w.add(next(a for a, b in o["members"] if b not in v))
            models.append(sorted(w))
        _audit(p, sorted(active), dict(model=models, inputs=inputs, bad=[]), cfg)
        if not full:
            small = models
    return small


def windows(p, active, ids, inputs, model, opts, facts):
    """只对五处指定的二选提问另验同一观察窗。逐个构造全部四处强制触发时的成员组合。"""
    targets = []
    for o in opts.values():
        if o["source"] not in PAIRS:
            continue
        pair = PAIRS[o["source"]]
        require(o["members"] == [[a, -a] for a in pair]
                and all(sum((a, -a) in map(tuple, v["members"]) for v in opts.values()) == 1
                        for a in pair)
                and not any(abs(x) in pair for x, _ in facts), "对读位置有共享或既定成员")
        for t, i in sorted(facts):
            if t == o["trigger"]:
                targets.append((ids.index(i), pair))
    require([ids[j] for j, _ in targets] == [14463, 16630, 16631, 16998],
            "五处二选的强制触发位置变化")
    tests, expanded, totals = [], [], Counter()
    for take in product((1, 2, 3), repeat=len(targets)):
        for (j, pair), mask in zip(targets, take):
            row = set(model[j]).difference(pair)
            row.update(a for n, a in enumerate(pair) if mask & (1 << n))
            tests.append(inputs[j])
            expanded.append(sorted(row))
        totals["原表"] += 1
        if 3 in take:
            continue
        totals["各自互斥"] += 1
        totals["同起点先后"] += int(take[1] != 1 or take[2] == 1)
        totals["同一窗口"] += int(take[1] == take[2])
    _audit(p, sorted(active), dict(model=expanded, inputs=tests, bad=[]))
    require(list(totals.values()) == [81, 16, 12, 8], "同窗与累计病史计数变化")
    print("五处二选中四个强制位置", dict(totals), "另外可触发的位置", len(PAIRS)*len(ids)-len(targets))


def silent(p, active, inputs, opts, shared, fixed):
    """在保留同一张 40 位对照表的前提下，验证未取位能否任意替换。"""
    free = shared - set(map(abs, fixed))
    for j in active:
        body, y = p["laws"][j][:2]
        require(abs(y) not in free and all(abs(a) not in free for a in body), ("空位有生效律", j))
    require(all(abs(a) not in free for row in inputs for a in row) and
            all(abs(o["trigger"]) not in free and all(abs(a) not in free and abs(b) not in free
                for a, b in o["members"]) for o in opts.values()), "空位涉及输入或析取")
    return free


def baseline(g, cfg, shared):
    p = g["program"]
    ids = sorted(set(g["profiles"][cfg]["mandatory"].values()))
    patients = set(_eligible(g, cfg)[0]) & set(ids)
    topic = p["atoms"].index(list(TOPIC))
    inputs = [sorted(set(p["inputs"][i]) | ({topic} if i in patients else set())) for i in ids]
    active = set(accepted(p["laws"], cfg))
    live, _, bad = consequences(p["laws"], sorted(active), inputs)
    require(not bad, ("基础列受阻", cfg))
    fixed = {x for x in live if abs(x) in shared and live[x]}
    require(fixed == set(g["instantiation"]["profiles"][cfg]["shared"]["forced_or_selected"]),
            ("档案中有非必然选值或缺值", cfg))
    opts, _, blocks = _options(p, cfg, active, None)
    free = silent(p, active, inputs, opts, shared, fixed)
    small = check_assignments(p, active, inputs, live, shared, fixed, opts, blocks, cfg)
    if cfg == "joint":
        observed = set(blocks) | set(blocks.values()) | {o["trigger"] for o in opts.values()}
        windows(p, active, ids, inputs, small, opts, {(x, ids[i]) for x in observed for i in live[x]})
    print(cfg, "规则、规定列、同人列、固定项、空位、向量数", len(active), len(ids), len(patients),
          len(fixed), len(free), 3**len(free))
    return ids, patients, inputs, live, fixed


def shared_space(p, border, active, shared, fixed, details):
    """各坐标均从未记、肯定、明否三态开始。旧规则在每份候选上逐条验算。"""
    laws = p["laws"]
    free = shared - set(map(abs, fixed))
    require(free == set(range(71963, 71969)) and len(fixed) == 34 and
            not any(-x in fixed for x in fixed), "共同量的支持变化")
    masks = defaultdict(dict)
    single = set()
    for j in sorted(border - active):
        body, y = laws[j][:2]
        require(fixed.issuperset(body), ("新增前件尚未确定", j))
        if y:
            require(abs(y) in free, ("新后件并非空位", j))
            masks[abs(y)][j] = y
        else:
            single.add(j)
    require(single == {53658, 53659} and set(masks) == free, "五走或经量范围变化")
    hist = Counter()
    originals = set()
    for signs in product((0, -1, 1), repeat=len(free)):
        candidate = fixed | {a*s for a, s in zip(sorted(free), signs) if s}
        require(all(not candidate.issuperset(laws[j][0]) or laws[j][1] in candidate
                    for j in border & active), ("共同取值不能回代", signs))
        hist[len(candidate) - len(fixed)] += 1
        originals.add(frozenset(candidate))
        if details:
            print("共享补入", sorted(candidate-fixed))
    require(len(originals) == 3**6, "重复计入共同取值")
    print("必取", sorted(fixed), "可补位数分布", dict(sorted(hist.items())))
    # 对每个坐标枚举三条取值要求。不同坐标的开关互不重合，另两条五走约束都不能开。
    by_size = Counter({(0, 0): 1})
    maximal = Counter({0: 1})
    pairs, images = [], 1
    for a, required in sorted(masks.items()):
        good = {}
        for mask in subsets(required):
            forced = {required[j] for j in mask}
            if len(forced) <= 1:
                good[mask] = int(not mask)
            elif len(mask) == 2:
                pairs.append(sorted(mask))
        tops = [k for k in good if not any(k < other for other in good)]
        images *= len({frozenset(required[j] for j in k) for k in good})
        print("坐标", a, p["atoms"][a][1:], required, "相容", len(good),
              "极大", [sorted(x) for x in tops])
        updated = Counter()
        for (n, u), count in by_size.items():
            for k, empty in good.items():
                updated[n+len(k), u+empty] += count
        by_size = updated
        updated = Counter()
        for n, count in maximal.items():
            for k in tops:
                updated[n+len(k)] += count
        maximal = updated
    print("共享量极小阻断", sorted(single), pairs)
    require(sum(by_size.values()) == 40000 and sum(maximal.values()) == 16
            and len(pairs) == 8, "共享开关分布变化")
    return by_size, maximal, images


def solve(g, details):
    p = g["program"]
    laws = p["laws"]
    active, strict = (set(accepted(laws, cfg)) for cfg in ("joint", "strict"))
    require(active < strict and (len(active), len(strict)) == (53382, 53417), "生效律变化")
    shared = _boundary(p)
    other = [baseline(g, c, shared)[-1] for c in ("original", "adopted")]
    ids, patients, inputs, live, fixed = baseline(g, "joint", shared)
    require(other[0] == other[1] < fixed and len(other[0]) == 28, "原读或采用固定值变化")
    require(ids == sorted(set(g["profiles"]["strict"]["mandatory"].values()))
            and patients == set(_eligible(g, "strict")[0]) & set(ids)
            and (len(ids), len(patients)) == (10134, 3960), "规定输入或受诊者范围变化")
    opts, blocks, border = shape(p, active, strict, shared, inputs)
    observed = set(blocks) | set(blocks.values()) | {o["trigger"] for o in opts.values()}
    print("完整表 规定列、同人列、共享原子、共享前件律", len(ids), len(patients), len(shared), len(border & active))
    require(all(len(live[x]) == 1 for x in fixed), "共享量由多列重复强制")
    sources = Counter(ids[i] for x in fixed for i in live[x])
    for k in sources:
        left = {x for x in fixed if ids.index(k) not in live[x]}
        require(all(not left.issuperset(laws[j][0]) or laws[j][1] in left for j in border & active),
                ("删去本列后仍有其他强制依据", k))
    print("必要列与撤列后失去的固定项数", sorted(sources.items()))
    if details:
        for a in sorted(fixed):
            print(a, p["atoms"][abs(a)], [ids[i] for i in sorted(live[a])])
    distribution, maxima, images = shared_space(p, border, active, shared, fixed, details)
    facts = {(x, ids[i]) for x in observed for i in live[x]}

    # 只改变附加约束，固定每列输入。分别求相容、触发和阻挡三个单调问题的上下边界。
    local = strict - active - border
    cuts = [WET, {53665}, {53666}]
    require(len(local) == 15 and all(c <= local for c in cuts), "局部开关范围变化")
    for c in cuts:
        _, _, bad = consequences(laws, sorted(active | c), inputs)
        require(bad, ("缺少局部反证", c))
        print("局部极小阻断", sorted(c), {ids[i]: v for i, v in bad.items()})
    classes = defaultdict(list)
    for xs in subsets(local):
        if not any(c <= xs for c in cuts):
            classes[xs.intersection(TRIALS)].append(xs)
    admissible = set().union(*classes.values())
    projections = {}
    sizes, top = Counter(), Counter()
    for include, cases in classes.items():
        print("影响析取的开关", sorted(include), "相容局部组合", len(cases))
        expected = facts | {TRIALS[x] for x in include}
        choices = set(cases)
        upper = [x for x in cases if not any(x | {j} in choices for j in local-x)]
        require(include in choices and all(any(x <= y for y in upper) for x in choices), "局部组合覆盖不全")
        for xs in [include, *upper]:
            result, _, err = consequences(laws, sorted(active | xs), inputs)
            require(not err and {(x, ids[i]) for x in observed for i in result[x]} == expected and
                    all(result[x] == live[x] for a in shared for x in (a, -a)),
                    ("局部开关引入额外变化", sorted(xs)))
            if xs in upper:
                check_assignments(p, active | xs, inputs, result, shared, fixed, opts, blocks)
        sizes.update((len(x), 53319 in x, 53458 in x) for x in cases)
        projections[tuple(sorted(include))] = option_projection(ids, opts, blocks, expected, details and not include)
        top.update(len(x) for x in upper if not any(x | {j} in admissible for j in local-x))
    reference = projections[()]
    for keys, counts in projections.items():
        delta = Counter({7: int(53319 in keys)-int(53458 in keys), 15: -int(53319 in keys),
                         3: int(53458 in keys)})
        require(all(counts[k]-reference[k] == delta[k] for k in counts.keys() | reference.keys() | delta.keys()),
                ("析取变化因子不符", keys))
    combined = Counter()
    for (n, u), cnt in distribution.items():
        for (m, t, b), total in sizes.items():
            combined[n+m, u, t, b] += cnt*total
    max_sizes = Counter()
    for n, cnt in maxima.items():
        for m, total in top.items():
            max_sizes[n+m] += cnt*total
    total = sum(combined.values())
    pairs = sum(3**u * cnt for (_, u, _, _), cnt in combined.items())
    ratio = sum(3**u * cnt * Fraction(7, 15)**t * Fraction(3, 7)**b
                for (_, u, t, b), cnt in combined.items())
    distinct = images * len({tuple(sorted(c.items())) for c in projections.values()})
    print("不同非空联合投影", distinct, "开关、向量、各列正面读数三元组数相对基础析取数", ratio)
    keep = local - TRIALS.keys() - {53665, 53666}
    require(keep in classes[frozenset()] and all(x <= keep for x in classes[frozenset()]),
            "不能完整保留旧投影")
    print("完整保留旧投影的最大组", sorted(keep))
    print("全部", 2**len(strict-active), "相容", total, "开关与共享向量对", pairs,
          "包含极大组按大小", dict(sorted(max_sizes.items())))
    print("补入自由度", [(u, max(n for n, k, _, _ in combined if k == u), 3**u) for u in range(6,-1,-1)])
    require(distinct == 1296 and ratio == Fraction(2859028480, 3)
            and total == 286720000 and pairs == 7168 * 10**2 * 7**4
            and sum(max_sizes.values()) == 48 and max_sizes[26] == 3, "强统一部分范围变化")
    # 合回共享律，按完整生效表直接检验达到上界的三组，而非只比较两部分的计数。
    for j in sorted(WET):
        omitted = {53665, 53666, 53658, 53659, 53640, 53641, 53632, 53633, j}
        group = strict - omitted
        full, _, errors = consequences(laws, sorted(group), inputs)
        values = {x for x in full if abs(x) in shared and full[x]}
        require(active < group and len(group - active) == 26 and len(values) == 40 and not errors,
                ("上界见证失败", j))
        check_assignments(p, group, inputs, full, shared, values, opts, blocks)
        print("上界回代", len(group), "未启用", sorted(omitted))
    return combined


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--details", action="store_true", help="逐列列出强制触发处，列出每份可补向量")
    args = parser.parse_args()
    solve(joined(load(DATA)["global"]), args.details)
