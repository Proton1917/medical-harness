"""有限解释域上，求作出一项共同决定所需的最少采集操作。"""

from __future__ import annotations

import argparse
import json
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path


def _minimal(sets):
    """保留按包含关系极小的集合。"""
    keep = []
    for s in sorted(set(sets), key=lambda s: (len(s), sorted(s))):
        if not any(t < s for t in keep):
            keep.append(s)
    return keep


def _hits(edges):
    """逐条加约束。已满足的集合不动，其余以本条中的单项扩充。"""
    hits = [frozenset()]
    for edge in _minimal(edges):
        hits = _minimal(
            candidate
            for h in hits
            for candidate in ([h] if h & edge else [h | {i} for i in edge])
        )
    return hits


def _display(value):
    """分组用原可哈希值。输出中另有分支号，显示相同不合并。"""
    try:
        json.dumps(value, allow_nan=False)
        return value
    except (TypeError, ValueError):
        return repr(value)


def solve(rows, actions, questions):
    """questions[操作名][解释号] 是确定读数。同采分量可用元组作为一个读数。"""
    rows = tuple(rows)
    reports = {x: [{q: col[x] for q, col in questions.items()}] for x in rows}
    return solve_reports(rows, actions, reports)


def solve_reports(rows, actions, reports):
    """reports[x] 枚举解释 x 下可能的完整报告，每项为 操作名 -> 读数。

    同一次决策沿用同一份报告。空解释域、单行缺方案、全问仍有冲突分别处理。
    """
    rows = tuple(rows)
    if len(set(rows)) != len(rows):
        raise ValueError("解释号重复")
    output = dict(status="empty_domain", possible=[], common=[], obstructions=[],
                  unsupported=[], unresolved=[], minimal_sets=[], static_sets=[],
                  static_cost=None, adaptive_cost=None, tree=None, adaptive_roots=[])
    if not rows:
        return output
    if any(isinstance(actions[x], str) for x in rows):
        raise TypeError("每行须传入字符串方案集")
    choices = tuple(frozenset(actions[x]) for x in rows)
    union = frozenset.union(*choices)
    if any(not isinstance(a, str) or not a.strip() for a in union):
        raise ValueError("方案标识须为非空字符串")
    indices = range(len(rows))
    names = None
    worlds = []
    by_row = [[] for _ in rows]
    for i, x in enumerate(rows):
        for report in reports[x]:
            if names is None:
                names = tuple(report)
            if set(names) != set(report):
                raise ValueError("须逐份列出完整的同一套采集操作")
            values = tuple(report[q] for q in names)
            by_row[i].append(len(worlds))
            worlds.append((i, values))
        if not by_row[i]:
            raise ValueError(f"解释 {x} 没有可达报告")
    fields = range(len(names))
    # 方案 a 必须在组内至少被一行排除。无任何方案时仍须保留非空组。
    blocks = _hits([frozenset(indices)] + [
        frozenset(i for i in indices if a not in choices[i]) for a in sorted(union)
    ])

    def ids(group):
        return [_display(rows[i]) for i in sorted(group)]

    def labels(group):
        return [_display(names[j]) for j in sorted(group)]

    output.update(possible=sorted(union), common=sorted(frozenset.intersection(*choices)),
                  obstructions=[ids(b) for b in blocks],
                  unsupported=ids(i for i in indices if not choices[i]))

    # 每行各取一份完整报告。此处不能将同一行各列做笛卡尔积。
    edges = set()
    for block in blocks:
        for first, *rest in product(*(by_row[i] for i in sorted(block))):
            edge = frozenset(j for j in fields if any(
                worlds[w][1][j] != worlds[first][1][j] for w in rest))
            if not edge:
                output["unresolved"].append(ids(block))
                break
            edges.add(edge)
    if output["unresolved"]:
        output["status"] = "unsupported" if output["unsupported"] else "inseparable"
        return output

    minimal = _hits(edges)
    cost = len(minimal[0])
    output.update(status="solved", static_cost=cost, minimal_sets=list(map(labels, minimal)),
                  static_sets=[labels(s) for s in minimal if len(s) == cost])

    @lru_cache(None)
    def optimum(state):
        common = frozenset.intersection(*(choices[worlds[w][0]] for w in state))
        if common:
            return 0, {"common": sorted(common), "rows": ids({worlds[w][0] for w in state})}, []
        best, tree, roots = len(names) + 1, None, []
        for j, name in enumerate(names):
            groups = {}
            for w in state:
                groups.setdefault(worlds[w][1][j], []).append(w)
            if len(groups) == 1:
                continue
            branches, worst = [], 0
            for v, part in groups.items():
                depth, child, _ = optimum(tuple(part))
                worst = max(worst, depth + 1)
                if worst > best:
                    break
                branches.append({"index": len(branches), "reading": _display(v), "next": child})
            if worst < best:
                best, roots = worst, []
                tree = {"question": _display(name), "branches": branches}
            if worst == best:
                roots.append(_display(name))
        if tree is None:
            raise RuntimeError("整组可分性与逐次询问结果不符")
        return best, tree, roots

    depth, tree, roots = optimum(tuple(range(len(worlds))))
    optimum.cache_clear()
    output.update(adaptive_cost=depth, tree=tree, adaptive_roots=roots)
    return output


def _require(test, message):
    if not test:
        raise ValueError(message)


def verify_reports(rows, actions, reports, answer):
    """小表独立回代。枚举解释子集、操作子集，逐预算排除更浅的树。"""
    rows = tuple(rows)
    if not rows:
        _require(answer["status"] == "empty_domain" and answer["tree"] is None
                 and answer["static_cost"] is answer["adaptive_cost"] is None, "空域")
        return
    worlds = tuple((x, r) for x in rows for r in reports[x])
    names = tuple(worlds[0][1])
    all_rows = set(rows)

    def powerset(seq):
        for k in range(len(seq) + 1):
            yield from combinations(seq, k)

    def shared(group):
        return set.intersection(*(set(actions[x]) for x in group))

    def partition(state, qs):
        buckets = {}
        for i in state:
            key = tuple(worlds[i][1][q] for q in qs)
            buckets.setdefault(key, []).append(i)
        return [tuple(g) for g in buckets.values()]

    initial = tuple(range(len(worlds)))

    def group(state):
        return {worlds[i][0] for i in state}

    def decode(value):
        return [list(s) for s in value]

    _require(sorted(shared(rows)) == answer["common"] and
             sorted(set().union(*(actions[x] for x in rows))) == answer["possible"], "并交集")
    blocked = [b for b in powerset(rows) if b and not shared(b)
               and all(len(b) == 1 or shared(set(b) - {x}) for x in b)]
    _require(decode(blocked) == answer["obstructions"], "极小无共同方案组")
    missing = [x for x in rows if not actions[x]]
    full = [group(s) for s in partition(initial, names)]
    unresolved = [b for b in blocked if any(set(b) <= g for g in full)]
    _require(missing == answer["unsupported"] and decode(unresolved) == answer["unresolved"],
             "不可分组")
    status = "unsupported" if missing else "inseparable" if unresolved else "solved"
    _require(answer["status"] == status, "可行性")
    good = [qs for qs in powerset(names) if all(shared(group(s)) for s in partition(initial, qs))]
    minimal = [qs for qs in good if not any(set(t) < set(qs) for t in good)]
    cost = len(good[0]) if good else None
    _require(answer["minimal_sets"] == decode(minimal) and answer["static_cost"] == cost and
             answer["static_sets"] == decode(qs for qs in good if len(qs) == cost), "静态代价")
    if not good:
        _require(answer["tree"] is answer["adaptive_cost"] is None
                 and not answer["adaptive_roots"], "不可行仍有树")
        return

    def check_tree(node, state, remaining):
        if "common" in node:
            xs = group(state)
            _require(node["common"] and node["common"] == sorted(shared(xs))
                     and node["rows"] == [x for x in rows if x in xs], "叶证据")
            return 0
        q = node["question"]
        _require(q in remaining, "操作无效或重复")
        parts = partition(state, [q])
        _require(len(parts) == len(node["branches"]), "缺少分支")
        depths = []
        for i, (part, branch) in enumerate(zip(parts, node["branches"])):
            _require(branch["index"] == i and branch["reading"] == _display(worlds[part[0]][1][q]),
                     "分支读数")
            depths.append(check_tree(branch["next"], part, remaining - {q}))
        return 1 + max(depths)

    @lru_cache(None)
    def feasible(state, n):
        if shared(group(state)):
            return True
        return n > 0 and any(all(feasible(s, n - 1) for s in partition(state, [q])) for q in names)

    depth = check_tree(answer["tree"], initial, set(names))
    _require(all_rows == group(initial) and depth == answer["adaptive_cost"] and
             (depth == 0 or not feasible(initial, depth - 1)), "适应代价")
    roots = [q for q in names if depth and all(
        feasible(s, depth - 1) for s in partition(initial, [q]))]
    _require(roots == answer["adaptive_roots"], "最优首问")


def _examples():
    corpus = Path(__file__).resolve().parents[3] / "corpus"
    sh = (corpus / "伤寒杂病论.txt").read_text(encoding="utf-8").splitlines()
    wb = (corpus / "温病条辨.txt").read_text(encoding="utf-8").splitlines()
    _require(sh[192].startswith("〔12〕") and
             "若一服汗出病差，停後服，不必盡劑。若不汗，更服依前法。又不汗，後服小促其間，半日許令三服盡。" in sh[195],
             "《伤寒论》〔12〕")
    _require(wb[96].startswith("四、") and
             "胸膈悶者，加藿香三錢、鬱金三錢：護膻中；渴甚者，加花粉；項腫咽痛者，加馬勃、元參" in wb[103],
             "《温病条辨·上焦篇》第四条银翘散方后")
    _require(sh[654].startswith("〔152〕") and "若下後病不除者，明日更服加半錢" in sh[657]
             and sh[2216].startswith("〔12.22〕") and "不下者，明日更加半錢。" in sh[2219],
             "《伤寒论》〔152〕与《金匮要略》〔12.22〕")

    keys = ("本服汗出", "再服", "病差")
    rows = ("甲", "乙", "丙", "丁")
    reports = {x: [dict(zip(keys, bits))] for x, bits in zip(rows, (
        (True, False, True), (True, False, False), (False, False, False), (False, True, False)))}
    orders = {}
    for x in rows:
        sweat, again, resolved = reports[x][0].values()
        orders[x] = {s for s, trigger in (
            ("停后服", not again and sweat and resolved),
            ("更服依前法", not again and not sweat),
            ("后服小促其间，半日许三服尽", again and not sweat),
        ) if trigger}
    targets = {x: orders[x] or {"三支均未触发"} for x in rows}
    yield "桂枝汤三支触发", rows, targets, reports
    yield "桂枝汤三支取一项", rows, orders, reports
    together = {x: [{"核本服汗与病差": (r[keys[0]], r[keys[2]]), "再服": r[keys[1]]}]
                for x in rows for r in reports[x]}
    yield "桂枝汤同采", rows, targets, together

    # 只问能指出哪一条加减依据，不判定三条可以合用。
    conditions = ("胸膈闷", "渴甚", "项肿咽痛")
    notes = ("加藿香郁金", "加花粉", "加马勃元参")
    for size in (2, None):
        reports, actions = {}, {}
        for bits in product((0, 1), repeat=3):
            if size is not None and sum(bits) != size:
                continue
            x = "".join(map(str, bits))
            reports[x] = [dict(zip(conditions, bits))]
            actions[x] = {s for s, b in zip(notes, bits) if b}
        yield "银翘散两项成立" if size else "银翘散全部组合", tuple(reports), actions, reports

    rows = ("已下病仍在", "未下病仍在")
    reports = {x: [{"下否": i == 0}] for i, x in enumerate(rows)}
    yield "十枣汤分方后语", rows, dict(zip(rows, ({"伤寒论〔152〕"}, {"金匮要略〔12.22〕"}))), reports
    yield "十枣汤只问是否有加量文据", rows, {x: {"有加量文据"} for x in rows}, reports

    # 纯数学对照。单列边际相同，而整份读数的允许集合不相交。
    actions = {"甲": {"A"}, "乙": {"B"}}
    reports = {x: [{"一": v, "二": v ^ i} for v in (0, 1)] for i, x in enumerate(actions)}
    yield "相关报告", tuple(actions), actions, reports
    yield "报告重叠", tuple(actions), actions, {**reports, "乙": reports["乙"] + [reports["甲"][0]]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="独立回代实表和边界例")
    args = parser.parse_args()
    results = {}
    for name, rows, actions, reports in _examples():
        result = solve_reports(rows, actions, reports)
        results[name] = result
        if args.check:
            verify_reports(rows, actions, reports, result)
            if name == "银翘散两项成立":
                targets = {x: {"、".join(sorted(actions[x]))} for x in rows}
                full = solve_reports(rows, targets, reports)
                verify_reports(rows, targets, reports, full)
                _require(full["static_cost"] == full["adaptive_cost"] == 2
                         and len(full["static_sets"]) == 3, "银翘散完整触发表")
            if all(len(reports[x]) == 1 for x in rows):
                columns = {q: {x: reports[x][0][q] for x in rows} for q in reports[rows[0]][0]}
                _require(result == solve(rows, actions, columns), name)
    if not args.check:
        print(json.dumps(results, ensure_ascii=False, indent=2))
        return
    _require([(r["static_cost"], r["adaptive_cost"]) for r in results.values()] ==
             [(3, 2), (None, None), (2, 2), (1, 1), (None, None), (1, 1), (0, 0), (2, 2), (None, None)],
             "原文实例与报告边界")
    verify_reports([], {}, {}, solve([], {}, {}))
    # 三行、两方案、两项二值采集，穷尽各行候选集及确定报告。
    count = 0
    rows = (0, 1, 2)
    for subsets in product((set(), {"A"}, {"B"}, {"A", "B"}), repeat=3):
        actions = dict(zip(rows, subsets))
        for bits in product((0, 1), repeat=6):
            questions = {q: {x: bits[3 * i + x] for x in rows} for i, q in enumerate("XY")}
            reports = {x: [{q: col[x] for q, col in questions.items()}] for x in rows}
            verify_reports(rows, actions, reports, solve(rows, actions, questions))
            count += 1
    print(f"共同决策与补证核验通过，{len(results)} 张实例表、空解释域及 {count} 张穷举小表。")


if __name__ == "__main__":
    main()
