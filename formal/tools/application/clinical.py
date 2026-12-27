"""按试验分组回代人数，复算风险差及疗效、退出和事件的联合界。"""
import argparse
from fractions import Fraction
from itertools import product
import json
from math import erfc, hypot, sqrt
from pathlib import Path
from statistics import NormalDist

ROOT = Path(__file__).resolve().parents[3]
SOURCE = ROOT / "formal/application/clinical.json"
REPORT = ROOT / "docs/应用研究/临床比较结果.md"


def require(test, context):
    if not test:
        raise ValueError(context)


def compatible(n, percent):
    """保留原报小数位，百分数四舍五入取左闭右开。"""
    value = Fraction(percent)
    error = Fraction(1, 2 * 10 ** len(percent.partition(".")[2]))
    return [k for k in range(n + 1) if value - error <= Fraction(100*k, n) < value + error]


def wilson(k, n):
    require(0 <= k <= n and n > 0, (k, n))
    z = NormalDist().inv_cdf(0.975)
    p = k/n
    center = (k + z*z/2)/(n + z*z)
    half = z*sqrt(n*p*(1-p) + z*z/4)/(n + z*z)
    return center-half, center+half


def contrast(a, n, b, m):
    p, q = a/n, b/m
    l1, u1 = wilson(a, n)
    l2, u2 = wilson(b, m)
    return p-q, p-q-hypot(p-l1, u2-q), p-q+hypot(u1-p, q-l2)


def rows(name, labels, counts, sizes, pairs):
    for i, j in pairs:
        a, n, b, m = counts[i], sizes[i], counts[j], sizes[j]
        d, lo, hi = contrast(a, n, b, m)
        yield (f"| {name} | {labels[i]} − {labels[j]} | {a}/{n} | {b}/{m} "
               f"| {100*d:.2f} | {100*lo:.2f} 至 {100*hi:.2f} |")


def overlap(n, a, b):
    """求两个二值项同时为真的人数，逐一回填四格。"""
    cells = [(t, a-t, b-t, n-a-b+t) for t in range(n+1)]
    return {c[0] for c in cells if min(c) >= 0}


def joint(n, r, d, e, w, fixed=None):
    """未完成与报告事件重合 t 人。每份见证先回填四格应答人数，再改未完成者的结局。"""
    answers = {}
    for t in range(w, min(d, e)+1):
        if fixed is not None and fixed != t:
            continue
        # 依次为完成无报告、完成有报告、未完成无报告、未完成有报告。
        cells = n-d-e+t, e-t, d-t, t
        if min(cells) < 0:
            continue
        values = set()
        for y, z, v in product(*(range(c+1) for c in cells[1:])):
            x = r-y-z-v
            if not 0 <= x <= cells[0]:
                continue
            for corrected in range(cells[2]+1):
                values.add(x+corrected)
                answers.setdefault(x+corrected, (cells, (x, y, z, v), corrected))
        lo, hi = max(0, r-d-e+t), min(r, cells[0])+d-t
        require(values == set(range(lo, hi+1)), (cells, lo, hi))
    require(answers, (n, r, d, e, w))
    return answers


def diff(left, right):
    return {a-b for a in left for b in right}


def run():
    data = json.loads(SOURCE.read_text(encoding="utf-8"))
    ibs, cheng, zhong = [data[k] for k in ("Bensoussan1998", "NCT00741936", "NCT01695850")]
    table = []
    sizes = ibs["n"]
    require(sum(sizes) == 116, sizes)
    for key, label in [("1.1", "IBS 患者"), ("1.2", "IBS 医师")]:
        counts = ibs[key]
        for i in (0, 1):
            rr = Fraction(counts[i]*sizes[2], counts[2]*sizes[i])
            require(abs(rr - Fraction(ibs["RR"+key][i])) < Fraction(1, 200), rr)
        table.extend(rows(label, ibs["arms"], counts, sizes, [(0, 1), (0, 2), (1, 2)]))
    a, b, _ = ibs["1.1"]
    n, m, _ = sizes
    changes = [(x+y, x, y) for x in range(n-a+1) for y in range(b+1)
               if (a+x)*m > (b-y)*n]
    require(min(changes)[0] == 8, "IBS 变号")
    lost = [i-j for i, j in zip(sizes, ibs["1.14_end_n"])]
    require(lost == [9, 5, 3] and sum(ibs["1.14_follow_n"]) == 77, lost)
    print(f"IBS 变号至少 {min(changes)[0]} 人，若量表缺测者均按未改善计后再补，"
          f"差为 {100*(a/n-(b+lost[1])/m):.2f} 至 {100*((a+lost[0])/n-b/m):.2f} 个百分点")
    arms = cheng["arms"]
    sizes = cheng["flow"]["STARTED"]
    drops = cheng["flow"]["NOT COMPLETED"]
    withdrawals = cheng["withdrawals"]
    adverse_exit = withdrawals["Adverse Event"]
    require(sizes == [60, 60] and cheng["screened"] == 456, sizes)
    for i in (0, 1):
        require(sum(v[i] for v in withdrawals.values()) == drops[i] ==
                sizes[i]-cheng["flow"]["COMPLETED"][i], withdrawals)
    end, follow = [cheng["responder"][k] for k in ("End of treatment (wk10)", "End of follow up (wk18)")]
    for label, record, perc in zip(["Cheng 治疗", "Cheng 随访"], [end, follow], cheng["percent"]):
        for n, yes, no, pct in zip(sizes, record["Responder"], record["Non-responder"], perc):
            require(yes+no == n and compatible(n, pct) == [yes], record)
        table.extend(rows(label, arms, record["Responder"], sizes, [(0, 1)]))
    a, b = follow["Responder"]
    p = (a+b)/sum(sizes)
    z = (a-b)/sqrt(2*sizes[0]*p*(1-p))
    require(round(erfc(abs(z)/sqrt(2)), 4) == 0.0491, "随访期卡方")
    safety = cheng["safety"]
    other = safety["otherNumAffected"]
    require(safety["otherNumAtRisk"] == safety["seriousNumAtRisk"] == sizes, safety)
    require(safety["seriousNumAffected"] == [0, 0], safety)
    for label, nums in (("Cheng 其他事件", other), ("Cheng 严重事件", safety["seriousNumAffected"]),
                        ("Cheng 因事件退出", adverse_exit)):
        table.extend(rows(label, arms, nums, sizes, [(0, 1)]))
    events = [sum(column) for column in zip(*cheng["events"].values())]
    require(events == [16, 10], events)
    limit = 1 - 0.05**(1/sizes[0])
    need = next(k for k in range(1, 1000) if Fraction(99, 100)**k <= Fraction(1, 20))
    require(need == 299 and round(100*limit, 2) == 4.87, "零事件上限")
    print(f"零严重事件的条件性单侧上限 {100*limit:.2f}%，压到 1% 需至少 {need} 人")
    for label, record in [("治疗", end), ("随访", follow)]:
        for kind, d, e, w, expect in [
            ("仅改未完成", drops, [0, 0], [0, 0], (4, 35) if label=="治疗" else (-8, 26)),
            ("只扣事件", [0, 0], other, [0, 0], (10, 26) if label=="治疗" else (-2, 16)),
            ("同时改变", drops, other, adverse_exit, (0, 32) if label=="治疗" else (-12, 24)),
            ("撤去退出对应", drops, other, [0, 0], (-7, 35) if label=="治疗" else (-17, 27)),
        ]:
            left, right = [joint(*item) for item in zip(sizes, record["Responder"], d, e, w)]
            values = diff(left, right)
            print(label, kind, (min(left), max(left)), (min(right), max(right)), (min(values), max(values)))
            require(values == set(range(expect[0], expect[1]+1)), expect)
            if kind == "同时改变" and label == "治疗":
                print("最小差见证", left[min(left)], right[max(right)])
                by_arm = [{t:joint(n, r, d0, e0, w0, t) for t in range(w0, min(d0, e0)+1)}
                          for n, r, d0, e0, w0 in zip(sizes, record["Responder"], d, e, w)]
                for (s, first), (t, second) in product(*(a.items() for a in by_arm)):
                    require(min(first)-max(second) == s+t-7, (s, t))
    sizes = zhong["planned_n"]
    require(sum(sizes) == zhong["randomized"], sizes)
    inferred = []
    for label, perc in zip(["Zhong 治疗", "Zhong 随访"], zhong["percent"]):
        candidates = [compatible(n, pct) for n, pct in zip(sizes, perc)]
        require(all(len(c)==1 for c in candidates), candidates)
        counts = [c[0] for c in candidates]
        inferred.append(counts)
        table.extend(rows(label, zhong["arms"], counts, sizes, [(0, 2), (0, 1), (1, 2)]))
    bounds = []
    for arm, n, perc, a, b in zip(zhong["arms"], sizes, zip(*zhong["percent"]), *inferred):
        possible = [k for k in range(1, n+1) if all(compatible(k, p) for p in perc)]
        require(possible == ([19, 38, 57, 76, 78, 95, 97] if arm == "麻子仁丸" else [97]), arm)
        both = overlap(n, a, b)
        bounds.append((min(both), max(both)))
        print(arm, "可兼容两期的分母", possible, "按计划分母的两期均应答人数", min(both), max(both))
    require(bounds == [(15, 46), (0, 20), (0, 17)], bounds)
    raw = {k:Fraction(v) for k,v in zhong["raw_g_sachet"].items()}
    require(raw["枳实"] == raw["白芍"] == raw["大黄"]/2, raw)
    book = (ROOT/"corpus/伤寒杂病论.txt").read_text(encoding="utf-8").splitlines()
    require("枳實（半斤，炙）" in book[924] and "枳實（一斤）" in book[2149], "麻子仁丸")
    return "\n".join(table)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="与报告的风险差表逐行比对")
    args = parser.parse_args()
    output = run()
    if args.check:
        require(output in REPORT.read_text(encoding="utf-8"), "报告风险差表不一致")
        print("临床比较复算通过")
    else:
        print(output)
