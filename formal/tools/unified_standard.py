"""只读联合表，按《伤寒论》1、3、6条检验与现代证候描述共用的观察投影。"""
from collections import Counter
from itertools import product
from pathlib import Path
import os

from global_closure import accepted
from global_conflicts import legal
from global_document import load
from global_ledger import require
from global_named import joined
from global_program import ordered_codes
from global_replay import emit, invoke
from global_solver_trials import _solve, _audit

ROOT = Path(__file__).resolve().parents[2]
PATIENT, TAIYANG, CLASS_CHILL = 2503, 34927, 35033
COLD, WARM = 35035, 35050
AXES = (34120, 33774, 6434, 35036, 35037, 35038, 35039)
# 前三位是本次发热、恶寒、渴。第四位是本次发作迄今是否已发热。
# 本次有热则已发，现已无热仍可有发热史。
MASKS = tuple(v for v in product((-1, 1), repeat=7) if v[0] < 0 or v[3] > 0)
PROBES = ((), *product((-COLD, COLD), (-WARM, WARM)))
VECTORS = ((), *((i,) for i in range(1, 16)), (11, 13))


def sources(doc, p, active):
    text = (ROOT / "corpus/伤寒杂病论.txt").read_text(encoding="utf-8").splitlines()
    rows = {x["key"]: x for x in doc["research"]["locations"]}
    for key, line in (("SH05A.2", 171), ("SH05A.4", 175), ("SH05A.7", 181)):
        require(rows[key]["line"] == line and rows[key]["text"] == text[line-1], key)
    atoms = p["atoms"]
    names = ("fever", "aversion_cold", "thirst", "已发热", "体痛", "呕逆", "脉阴阳俱紧")
    for x, name in zip(AXES, names):
        require(atoms[x] == ["observed", name], (x, name))
    for x, term in (
        (TAIYANG, ["class", "SH", "太阳"]), (PATIENT, ["scope", "patient"]),
        (CLASS_CHILL, ["actual", "表现", "太阳病", "aversion_cold", None]),
        (COLD, ["actual", "named_as", "命名", "太阳病", "伤寒", None]),
        (WARM, ["actual", "named_as", "命名", "太阳病", "warm_disease", None]),
    ):
        require(atoms[x] == term, ("位置变动", x))
    for j, key, need, head in (
        (24435, "SH05A.2@3", {TAIYANG}, CLASS_CHILL),
        (24437, "SH05A.4@1", {TAIYANG, 33774, 35036, 35037, 35038, 35039}, COLD),
        (24438, "SH05A.4@1", {TAIYANG, 33774, -35036, 35037, 35038, 35039}, COLD),
        (24444, "SH05A.7@1", {TAIYANG, 34120, -33774, 6434}, WARM),
    ):
        body, result, _, refs = p["laws"][j]
        require(j in active and set(body) == need and head == result and refs.get(key, 0) & 4,
                ("条文对应改变", j, key))


def enters(row, v, wind_cold):
    # 按文稿序号 1 至 15 复写共享三列，私有各列可实现性由 Standard.realize 给出。
    fever, chill, thirst = (a > 0 for a in v[:3])
    return ((row not in (1, 2, 3, 4, 6, 7, 8, 14, 15) or fever)
            and (row != 15 or chill)
            and (row != 4 or not wind_cold or chill)
            and (row not in (8, 12) or thirst))


def check(p, fixed, shared, force_chill):
    if force_chill:
        bridge = [[CLASS_CHILL], 33774, "bridge", {"trial/SH05A.2@3": 4}]
        p = dict(p, laws=p["laws"] + [bridge])
    active = list(accepted(p["laws"], "joint"))
    require(len(active) == 53382 + force_chill, "生效表改变")
    inputs = []
    for v in MASKS:
        seed = {PATIENT, TAIYANG} | {a*b for a, b in zip(AXES, v)}
        require(legal(p["atoms"], seed), ("输入不合法", v))
        for pair in PROBES:
            inputs.append(list(ordered_codes(fixed | seed | set(pair))))
    plan = dict(_solve(p, active, inputs), active=active, inputs=inputs)
    _audit(p, active, plan)
    for m in plan["model"]:
        if m:
            require({x for x in m if abs(x) in shared} == fixed, "共同取值漂移")
    bad = {x["input"] for x in plan["bad"]}
    counts = Counter()
    support = [set(), set()]
    for i, v in enumerate(MASKS):
        f, k, t, _, a, b, d = (x > 0 for x in v)
        start = len(PROBES)*i
        conflict = force_chill and not k
        require((start in bad) == conflict, ("基本列冲突不符", v))
        c, w = k and a and b and d, f and not k and t
        for n, (cold, warm) in enumerate(PROBES[1:], 1):
            # 两条命名均只单向触发。前件不齐时另给命名肯定也可满足。
            require(((start+n) in bad) == (conflict or (c and cold < 0) or (w and warm < 0)),
                    ("命名联合回答改变", v, cold, warm))
        if conflict:
            counts["冲突"] += 1
            continue
        m = plan["model"][start]
        require(CLASS_CHILL in m and (COLD in m) == c and (WARM in m) == w, ("见证改变", v))
        counts["伤寒" if c else "温病" if w else "均未触发"] += 1
        for wind in (False, True):
            # 合并不同观察后的配对总数无法检出漏项。第 7 行不能用既往发热代替本诊发热。
            require(enters(7, v, wind) == f, ("疫毒闭肺证的本诊发热条件不符", v))
            for vec in VECTORS:
                if all(enters(row, v, wind) for row in vec):
                    support[wind].add((vec, c, w))
    for wind, pairs in enumerate(support):
        expected = {(vec, c, w) for vec in VECTORS for c, w in product((False, True), repeat=2)
                    if not (c and w) and not (w and (force_chill or 15 in vec or wind and 4 in vec))}
        require(pairs == expected, ("联合像改变", wind, pairs ^ expected))
    print("生效律", len(active), "基本列", dict(counts), "附加命名试验与基本列合计",
          len(inputs), "无解", len(bad), "两读联合像", [len(s) for s in support], flush=True)
    return dict(p, inputs=inputs), plan, None


def main():
    doc = load(ROOT / "data/medical-harness.json")
    g = joined(doc["global"])
    p = g["program"]
    active = list(accepted(p["laws"], "joint"))
    require(active == g["profiles"]["joint"]["active"], "与正式生效律不符")
    sources(doc, p, active)
    shared = set(g["instantiation"]["shared_atoms"])
    fixed = set(g["instantiation"]["profiles"]["joint"]["shared"]["forced_or_selected"])
    require(len(shared) == 40 and len(fixed) == 34 and
            fixed == set(g["joint_witness"]["profiles"]["joint"]["common_model"]["common"]),
            "共同量变化")
    blocks = [check(p, fixed, shared, switch) for switch in (False, True)]
    os.environ["MEDICAL_HARNESS_REPLAY"] = "interpreted"
    print(invoke(["--run", "Replay.lean"], emit(blocks), len(blocks)))


if __name__ == "__main__":
    main()
