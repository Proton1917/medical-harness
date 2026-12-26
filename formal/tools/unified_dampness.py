"""按局部证据独立枚举病候组合、读法、处置和撤项。无需联网或全库重建。"""
from itertools import product
from pathlib import Path
import json
import re


ROOT = Path(__file__).resolve().parents[2]


def bits(size):
    return product((False, True), repeat=size)


def require(test, detail):
    if not test:
        raise ValueError(detail)


def rows(study):
    path = ROOT / f"formal/MedicalHarness/Studies/{study}.lean"
    result = {}
    for match in re.finditer(r'^  ⟨(\d+), (\[.*?\]), (\[.*?\])⟩', path.read_text(encoding="utf8"), re.M):
        number, needs, options = match.groups()
        result.setdefault(int(number), []).append((set(json.loads(needs)), json.loads(options)))
    return result


def branch_sets():
    """直接用中焦篇五方的条件协同触发。"""
    wb = rows("WB02H")
    group = [wb[line][0] for line in (738, 744, 749, 754, 759)]
    require([q for _, q in group] == [[x + "加减正气散"] for x in "一二三四五"], group)
    kept = []
    for pattern in bits(5):
        known = {item for (key, _), use in zip(group, pattern) if use for item in key}
        require(tuple(key <= known for key, _ in group) == pattern, pattern)
        if "舌黄脘闷" in known and {"舌白", "舌白滑"} & known:
            continue
        kept.append(pattern)
    require(len(kept) == 20, kept)
    print(f"五方原槽可实现 32 组，附加舌色限制后 {len(kept)} 组")


def joint_answers():
    """按原有组分先生成观察，再对照六问的反向扩充条件。"""
    for short in (False, True):
        image = set()
        for family, head, extension, pain_fever, later, summer, heat, predominates, wu43 in bits(9):
            cold = head and (short or (family and extension))
            wind = (family or pain_fever) and later
            image.add((family, cold, wind, summer, heat or summer, (summer and predominates) or wu43))
        goal = {a for a in bits(6) if (short or not a[1] or a[0]) and (not a[3] or a[4])}
        require(image == goal, image ^ goal)
        for i in range(6):
            require(any(a[:i] + (not a[i],) + a[i+1:] in image for a in image), i)
        print(("脉经省文" if short else "金匮正文") + f"可实现 {len(image)} 组六问答案")


def fits(k, signal, answer):
    """固定九个全局开关，直接检查单例五个未知判断的一个赋值。"""
    title, no_heat, local, no_split, cold, month, not_summer, mixed, heading = signal
    current, cls, summer, dual, warm = answer
    return not any((
        no_heat and current, no_split and dual, cold and not cls, not_summer and summer,
        "A" in k and title and not current, "B" in k and month and not summer,
        "C" in k and mixed and not summer, "D" in k and cls and summer,
        "E" in k and title and local and not cls, "F" in k and title and cls and not dual,
        "G" in k and heading and not warm, "H" in k and cls and warm,
        "I" in k and summer and not warm,
    ))


def candidates():
    cases = [(1,1,0,0,0,0,0,0,0), (1,0,1,1,0,0,0,0,0),
             (0,0,0,0,1,1,1,0,0), (0,0,0,0,1,0,0,1,1)]
    masks = [frozenset(i for i, on in zip("ABCDEFGHI", switches) if on) for switches in bits(9)]
    # 各例的未知量可独立取值，九项读法全组相同。
    feasible = {k for k in masks if all(any(fits(k, case, a) for a in bits(5)) for case in cases)}
    cores = {k for k in masks if k not in feasible and all(k - {i} in feasible for i in k)}
    maximal = {k for k in feasible if not any(k < q for q in feasible)}
    require(cores == {frozenset(s) for s in ("A", "B", "CD", "EF", "GH", "CHI")}, cores)
    require(len(feasible) == 51 and len(maximal) == 8, maximal)
    for k in masks:
        require((k in feasible) == (not any(c <= k for c in cores)) == any(k <= a for a in maximal), k)
    print(f"四例共用读法 {len(feasible)} / {len(masks)} 种相容")
    for group, name in ((cores, "极小冲突"), (maximal, "极大保留")):
        print(name, *sorted(''.join(sorted(mask)) for mask in group))

    fifth = (0,0,0,0,1,0,0,0,0)
    enriched = {k for k in feasible if any(a[2] and fits(k, fifth, a) for a in bits(5))}
    cores = {k for k in masks if k not in enriched and all(k - {i} in enriched for i in k)}
    maximal = {k for k in enriched if not any(k < q for q in enriched)}
    require(cores == {frozenset(s) for s in ("A", "B", "D", "EF", "GH", "HI")}, cores)
    require(len(enriched) == 30 and len(maximal) == 4, maximal)
    for k in masks:
        require((k in enriched) == (not any(c <= k for c in cores)) == any(k <= a for a in maximal), k)
    print(f"加入中暍兼寒湿后 {len(enriched)} / {len(masks)} 种相容")
    for group, name in ((cores, "极小冲突"), (maximal, "极大保留")):
        print(name, *sorted(''.join(sorted(mask)) for mask in group))


def histories():
    for independent, count_prior in bits(2):
        opposed = []
        for previous, current, black in bits(3):
            advice = current or (black and (independent or previous))
            ban = not (current or (count_prior and black and previous))
            if advice and ban:
                opposed.append(tuple(map(int, (previous, current, black))))
        require((not opposed) == (not independent and count_prior), opposed)
        print(f"转黑可独立 {int(independent)}，注文认前段 {int(count_prior)}，冲突的此前曾见、本次具备、转黑", opposed)


if __name__ == "__main__":
    joint_answers()
    branch_sets()
    candidates()
    histories()
