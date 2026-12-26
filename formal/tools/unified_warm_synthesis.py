"""温病共同史的有限交叉检验。标准库离线运行，逐条枚举与闭式判据分开。"""
from itertools import product
from pathlib import Path


BITS = (False, True)


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def source_check():
    root = Path(__file__).resolve().parents[2]
    lines = (root / "corpus/温病条辨.txt").read_text(encoding="utf-8").splitlines()
    checks = {
        153: "今反不渴者，熱在營中也",
        444: "傳至中焦，陽明溫病也",
        445: "已無肺證",
        446: "中焦病不治，即傳下焦",
        497: "下後無汗脈浮者，銀翹湯主之",
        498: "知不在裡而在表",
        515: "脈下甚沉，或沉而無力",
    }
    for line, fragment in checks.items():
        require(fragment in lines[line - 1], (line, fragment))
    zhang = (root / "corpus/伤寒杂病论.txt").read_text(encoding="utf-8").splitlines()
    nan = (root / "corpus/难经.txt").read_text(encoding="utf-8").splitlines()
    require("齊上有動氣，按之牢若痛" in nan[102], "十六难")
    require("動氣在上，不可發汗" in zhang[1346], "辨不可發汗")
    require("動氣在上，不可下" in zhang[1387], "辨不可下")


def subsets(rows):
    """列出各限制组合及其直接保留的轨迹集合。表中每一位对应一条完整轨迹。"""
    all_rows = (1 << len(rows)) - 1
    combinations = [(0, all_rows)]
    for bit, column in enumerate(zip(*rows)):
        keep = sum(1 << i for i, value in enumerate(column) if value)
        combinations += [(code | (1 << bit), active & keep) for code, active in combinations]
    return combinations


def paths():
    """0、1、2 三时点中实际枚举肺、胃、包络、下部湿阻、瘀滞五个集合。"""
    times = range(3)
    occurrences = [{t for t in times if v & (1 << t)} for v in range(8)]
    for code in product(range(8), repeat=5):
        lung, stomach, sac, damp, clot = (occurrences[i] for i in code)
        upper, lower = lung | sac, damp | clot
        qi = (lung - {0}) | stomach | damp
        if 0 not in lung or 0 in stomach or 0 in sac:
            continue
        if any(not any(i < t for i in stomach) for t in lower):
            continue
        absent = [t not in slot for slot in (upper, stomach, qi, sac) for t in (1, 2)]
        absent += [2 not in lower, 2 not in clot]
        moves = [t not in upper or any(i > t for i in stomach) for t in times]
        moves += [t not in stomach or any(i > t for i in lower) for t in (1, 2)]
        moves += [t in upper and t in stomach for t in (1, 2)]
        moves += [any(i > t for i in sac) for t in (0, 1)]
        yield code, absent, moves


def before(x):
    return (x >> 1) | (x >> 2)


def after(x):
    return ((x << 1) | (x << 2)) & 7


def ceiling(deny, conditions):
    # 独立按最大史公式计算，不查询已经枚举出的路径。
    upper, middle, qi, ying, lower, blood = deny
    untreated_upper, untreated_middle, urgent, reverse = conditions
    low = 7 & ~lower & (~qi | ~blood)
    stomach = 6 & ~middle & ~qi & (~untreated_middle | before(low))
    up = 7 & ~upper & (~untreated_upper | before(stomach))
    lung = up & (1 | ~qi)
    sac = 6 & up & ~ying
    if not lung & 1 or urgent & ~((lung | sac) & stomach) or reverse & ~before(sac):
        return None
    lower_room = after(stomach) & ~lower
    return lung, stomach, sac, lower_room & ~qi, lower_room & ~blood


def finite_histories():
    raw, negatives, moves = zip(*paths())
    # 三时点下，另有四个单独即阻断的选项和十个恒不限制的选项。
    denials = [
        ((2 * (code & 3), 2 * ((code >> 2) & 3), 2 * ((code >> 4) & 3),
          2 * ((code >> 6) & 3), (code >> 6) & 4, (code >> 7) & 4), possible)
        for code, possible in subsets(negatives)
    ]
    rules = [
        ((code & 7, (code >> 2) & 6, (code >> 4) & 6, (code >> 7) & 3), possible)
        for code, possible in subsets(moves)
    ]
    # 对每个实际可行集直接逐分量取并。只有该并仍属可行集才有最大元。
    maxima = {0: None}
    count = 0
    for deny, allowed in denials:
        for conditions, applicable in rules:
            active = allowed & applicable
            if active not in maxima:
                joined = [0] * 5
                for i, path in enumerate(raw):
                    if active & (1 << i):
                        for j, mask in enumerate(path):
                            joined[j] |= mask
                result = tuple(joined)
                require(result in raw and active & (1 << raw.index(result)), (deny, conditions))
                maxima[active] = result
            require(maxima[active] == ceiling(deny, conditions), (deny, conditions))
            count += bool(active)
    print(f"三时点 {len(raw)} 条基础史，{count}/{len(denials)*len(rules)} 组有解，"
          f"{len(maxima)-1} 个不同非空解集逐一核对最大元。")


def attribution():
    # 第2时点气分可由肺、胃或下部湿阻供给，包络另给。对每个早期限制各撤一次。
    results = []
    for earlier, current in product(BITS, repeat=2):
        options = set()
        for lung, stomach1, stomach2, damp in product(BITS, repeat=4):
            if earlier and stomach1 or current and stomach2 or damp and not stomach1:
                continue
            if lung or stomach2 or damp:
                options.add(lung)
        require(options == ({True} if earlier and current else set(BITS)), (earlier, current))
        results.append(len(options))
    print(f"分别切换前次与当次未归胃证据，肺事件可行真值数依次为 {results}。")


def follow_up():
    # 只看3、4、5的子问题。3已明给里证、沉数有力和首条条件，4已施下无汗，5沉且下证复现。
    # 联立两个胃位、标签、脉候和整个许可集。两读、两深度、两力度分别给值。
    decisions = (set(), {"其他"}, {"承气"}, {"承气", "其他"})
    checks = feasible = rectangles = pairs = 0
    for elapsed, literal, very, strong, narrow, surface in product(range(5), *([BITS] * 5)):
        band = elapsed in (2, 3)
        ban = literal == very or not strong
        accepted = set()
        for w4, w5, floating in product(BITS, repeat=3):
            for m4, m5 in product(BITS, repeat=2):
                for permit in decisions:
                    # 直接回放。只由实际给定的复诊链条产生吴有性的复聚，绝不由胃位反推。
                    day = {3: 3, 4: 4, 5: 4 + elapsed}
                    same_window = any(day[4] + n == day[5] for n in (2, 3))
                    relapse = day[3] <= day[4] and floating and same_window
                    violation = [
                        w4 and not m4, w5 and not m5, surface and floating and m4,
                        relapse and not m5, relapse and not permit,
                        relapse and narrow and "承气" not in permit,
                        w5 and same_window and ban and "承气" in permit,
                    ]
                    ok = not any(violation)
                    formula = (
                        (not w4 or m4) and not (surface and floating and m4)
                        and (not (w5 or band and floating) or m5)
                        and (not (band and floating) or bool(permit))
                        and (not (band and floating and narrow) or "承气" in permit)
                        and (not (band and w5 and ban) or "承气" not in permit)
                    )
                    require(ok == formula, (violation, elapsed, w4, w5, m4, m5, permit))
                    checks += 1
                    if ok:
                        feasible += 1
                        accepted.add((w4, w5, floating))
        # 消去两个胃位及许可之后，独立检查联合像和两个单列投影。
        expected = {(a, b, f) for a, b, f in product(BITS, repeat=3)
                    if not (a and f and surface) and not (b and f and band and narrow and ban)}
        require(accepted == expected, (accepted, expected))
        require({(a, b) for a, b, _ in accepted} == set(product(BITS, repeat=2)), accepted)
        require({f for _, _, f in accepted} == set(BITS), accepted)
        rectangles += len(accepted) == 8
        pairs += 1
    print(f"三诊子问题 {feasible}/{checks} 个完整组合相容。固定解释及日差的 {pairs} 组中，"
          f"分类与浮脉各自均可全恢复，{rectangles} 组可任意配对。")


def abdominal_readings():
    # 变量次序和 cheng_boundary 一致。直接尝试四种许可集，不先决定冲突来自哪一对。
    bad = set()
    for mask in range(1 << 13):
        (deep, reach, rapid, sign, branch, scope, decision, method, context, rooted,
         direct, borrowed, final) = (bool(mask & 1 << i) for i in range(13))
        motion = sign and branch and scope and decision and method
        belly = context and rooted and (direct or borrowed) and final
        allowed = []
        for cheng, other in product(BITS, repeat=2):
            if deep and not cheng:
                continue
            if reach and rapid and (cheng or other):
                continue
            if belly and not (cheng or other):
                continue
            if motion and (cheng or other):
                continue
            allowed.append((cheng, other))
        require(bool(allowed) == (not ((deep or belly) and (reach and rapid or motion))), mask)
        if not allowed:
            bad.add(mask)
    minima = [m for m in bad if all(m ^ (1 << i) not in bad for i in range(13) if m & 1 << i)]
    require(all(any(m & k == k for k in minima) for m in bad), minima)
    sizes = sorted(bin(m).count("1") for m in minima)
    print(f"动气、脉数与两路下法肯定合用，{len(bad)}/8192 组相抵，"
          f"极小阻断组 {len(minima)} 个，分别需 {sizes} 项。")


if __name__ == "__main__":
    source_check()
    finite_histories()
    attribution()
    follow_up()
    abdominal_readings()
