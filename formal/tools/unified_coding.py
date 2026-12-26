"""复算《伤寒论》两条“名中风”与 WHO 描述的联合像、补证下界和第 38 条。
只读本地数据。可用 --who-text 指定从 WHO 原版提取的逐行文字，另核条目范围。
"""
from argparse import ArgumentParser
from itertools import product
from pathlib import Path
import os
import re

from global_closure import accepted
from global_conflicts import legal
from global_document import load
from global_ledger import require
from global_named import joined
from global_program import ordered_codes
from global_replay import emit, invoke
from global_solver_trials import _solve, _audit

ROOT = Path(__file__).resolve().parents[2]
# 正式表已有观察。浮脉先取本书原称，与 WHO 的对应另列假设。
AXES = (34120, 721, 7549, 33774, 26541, 3289, 5839)
LABELS = (35034, 38075, 38076)
READINGS = tuple(product((False, True), repeat=3))
NAMES = tuple(product((False, True), repeat=3))


def who(path):
    """WGM2 544–2249。按逐行文字查词，英文字段内的空白不作为词义证据。"""
    text = path.read_text(encoding="utf-8")
    require("978-92-4-004232-2" in text, "不是所选电子版")
    rows = [(int(m[1]), m.start()) for m in re.finditer(r"(?m)^\s*(\d{3,4})\s+", text)
            if 544 <= int(m[1]) <= 2250]
    rows = rows[:next(index for index, (i, _) in enumerate(rows) if i == 2250) + 1]
    require([i for i, _ in rows] == list(range(544, 2251)), "逐行提取未保持第 2 章条号")
    terms = {i: "".join(text[lo:hi].split()) for (i, lo), (_, hi) in zip(rows, rows[1:])}
    found = {i: s.count("中风") for i, s in terms.items() if "中风" in s}
    require(found == {1399: 1, 1758: 2}, ("中文命中变化", found))
    same = [i for i, s in terms.items() if s.startswith(str(i) + "Hemiplegia")]
    require(same == [803, 1761], ("英文主名变化", same))
    for i, clues in (
        (546, ("Symptom", "subjective feelings", "症状")),
        (547, ("Sign", "objectively measured", "体征")),
        (548, ("Pattern", "in a certain stage", "证候")),
        (549, ("Disease", "The whole process", "病")),
        (803, ("Hemiplegia", "one side of the body", "半身不遂")),
        (889, ("Floating pulse", "Superficial", "浮脉")),
        (891, ("Slow pulse", "less than 4 beats", "迟脉")),
        (907, ("Slowdown pulse", "about 4 beats", "缓脉")),
        (988, ("2.4 Patterns", "证候")),
        (1399, ("Taiyang wind attack pattern", "fever, aversion to cold/wind and sweating.",
                "The pulse is superficial and delayed.", "太阳中风证")),
        (1434, ("2.5 Disorders", "疾病")),
        (1758, ("Wind stroke", "sudden fainting, hemiplegia or deviation of the eyes and mouth corner.",
                "中风病", "中风；卒中")),
        (1761, ("Hemiplegia", "Post-stroke disability", "post-stroke tongue stiffness and",
                "disuse muscle atrophy", "风痱")),
    ):
        for phrase in clues:
            require("".join(phrase.split()) in terms[i], ("文字或提取顺序变化", i, phrase))
    print("WHO 第 2 章含分类标题", len(terms), "条，中文“中风”命中", found, "Hemiplegia 主名", same)


def other_clauses(lines, raw):
    """只核有条号的行首正文。第 2、190 条用于建式，其余按出现中风的首段对读。"""
    chapters = [(int(m[1]), n) for n, s in enumerate(lines[:1492], 1)
                if (m := re.match("〔([0-9]+)〕", s))]
    require([i for i, _ in chapters] == list(range(1, 399)), "条号变化")
    hits = {i: n for i, n in chapters if "中風" in lines[n-1]}
    require(list(hits) == [2, 12, 38, 74, 96, 101, 111, 143, 144, 152, 158,
                           189, 190, 231, 264, 274, 290, 327], "中风条目变化")
    # 这里只标注有据且与所问首段同次的投影。后文汗出、施汗、潮热等不逆填。
    yes = {12: ("汗自出", "FSWC"), 38: ("不汗出而煩躁", "FC"), 74: ("中風發熱", "F"),
           143: ("發熱惡寒", "FC"), 189: ("發熱惡寒", "FC"), 231: ("不得汗", "")}
    for i, (s, _) in yes.items():
        require(s in lines[hits[i]-1], ("分句变化", i))
    local = {v["line"]: v["text"] for k, v in raw.items() if k.startswith("SH")}
    require(all(local[n] == lines[n-1] for n in hits.values()), "原文读回变化")
    for take in (False, True):
        blocked = []
        for i in hits.keys() - {2, 190}:
            wanted = yes.get(i, ("", ""))[1]
            no_sweat = i == 38 or (i == 231 and take)
            allowed = set()
            for bits in product((False, True), repeat=9):
                f, s, w, c, u, q, x, y, z = bits
                if (no_sweat and s) or any(not bits["FSWC".index(k)] for k in wanted):
                    continue
                allowed.add((f and s and (w or c) and u and q, x or y or z))
            require({d for _, d in allowed} == {False, True}, ("病描述变化", i))
            if {p for p, _ in allowed} == {False}:
                blocked.append(i)
            else:
                require(len(allowed) == 4, ("联合像不全", i))
        require(sorted(blocked) == ([38, 231] if take else [38]), "撤读变化")
        print("其余 16 条，不得汗并入无汗", take, "不能齐备证描述", sorted(blocked))


def sources(doc, p, active):
    lines = (ROOT / "corpus/伤寒杂病论.txt").read_text(encoding="utf-8").splitlines()
    raw = {r["key"]: r for r in doc["research"]["locations"]}
    other_clauses(lines, raw)
    hits = [n for n, text in enumerate(lines[:1492], 1) if re.search("名(?:為)?中風", text)]
    require(hits == [173, 787], ("显式命名范围变化", hits))
    for k, n in (("SH05A.2", 171), ("SH05A.3", 173), ("SH06A.22", 303),
                 ("SH08B.5", 787), ("JG05.2", 1732), ("JG05.35", 1775)):
        require(raw[k]["line"] == n and raw[k]["text"] == lines[n-1], ("原文变化", k))
    other = (ROOT / "corpus/黄帝内经.txt").read_text(encoding="utf-8").splitlines()
    require(raw["LS19.36"]["line"] == 2415 and raw["LS19.36"]["text"] == other[2414], "灵枢位置")
    for i, name in zip(AXES, ("fever", "perspiration", "恶风", "aversion_cold",
                              "脉缓", "floating_pulse", "能食")):
        require(p["atoms"][i] == ["observed", name], ("观察原子变化", i))
    for i, term in (
        (2503, ["scope", "patient"]), (34927, ["class", "SH", "太阳"]),
        (38031, ["class", "SH", "阳明"]), (35110, ["scope", "太阳中风"]),
        (38072, ["scope", "阳明中风"]),
        (35031, ["actual", "表现", "太阳病", "floating_pulse", None]),
        (35034, ["actual", "named_as", "命名", "太阳病", "中风", None]),
        (38075, ["actual", "named_as", "命名", "yangming_disease", "中风", None]),
        (38076, ["actual", "named_as", "命名", "yangming_disease", "中寒", None]),
        (41809, ["actual", "property", "常见", "风病", "半身不遂", None]),
    ):
        require(p["atoms"][i] == term, ("语境或命名变化", i))
    for j, k, body, head in (
        (24433, "SH05A.2@1", {34927}, 35031),
        (24436, "SH05A.3@1", {721, 7549, 26541, 34120, 34927}, 35034),
        (24989, "SH06A.22@1", {-721, 33774, 33806, 34120, 35110, 35600, 35714}, 35747),
        (26802, "SH08B.5@1", {5839, 38031}, 38075),
        (26803, "SH08B.5@2", {-5839, 38031}, 38076),
        (29983, "JG05.2@1", {8412}, 41809),
        (29984, "JG05.2@2", {2503, 41811}, 41810),
        (29987, "JG05.2@5", {33716, 33845, 41813}, 41815),
        (53744, "link/state.name.SH05A.3@1", {35034}, 35110),
        (53746, "link/state.name.SH08B.5@1", {38075}, 38072),
    ):
        b, h, _, refs = p["laws"][j]
        require(j in active and refs.get(k, 0) & 4 and set(b) == body and h == head,
                ("正式规则变化", j, k))


def signed(keys, bits):
    return {i if b else -i for i, b in zip(keys, bits)}


def table(p, shared, fixed, supplied, strict=False):
    if supplied:
        bridge = [[35031], 3289, "bridge", {"trial/SH05A.2@1": 4}]
        p = dict(p, laws=p["laws"] + [bridge])
    if strict:
        # 同诊、同义、范围必投到 1399 且 1399 必有汗时的必要后果。
        bridge = [[35110], 721, "bridge", {"trial/SH06A.22@1": 4}]
        p = dict(p, laws=p["laws"] + [bridge])
    active = list(accepted(p["laws"], "joint"))
    require(len(active) == 53382 + supplied + strict, "生效数变化")
    probes = [set()] + [signed(LABELS, bits) for bits in NAMES]
    rows = list(product((False, True), repeat=len(AXES)))
    inputs = []
    for bits in rows:
        evidence = {2503, 34927, 38031} | signed(AXES, bits)
        inputs.extend(evidence | extra for extra in probes)
    controls = (24989, 29983, 29984, 29987)
    inputs.extend({2503, *p["laws"][j][0]} for j in controls)
    require(all(legal(p["atoms"], s) for s in inputs), "出现不合法输入")
    inputs = [list(ordered_codes(s | fixed)) for s in inputs]
    plan = dict(_solve(p, active, inputs), inputs=inputs, active=active)
    _audit(p, active, plan)
    for m in plan["model"]:
        if m:
            require({v for v in m if abs(v) in shared} == fixed, "共同量变化")
    passed = {}
    for n, row in enumerate(rows):
        f, s, w, _, h, u, e = row
        a = f and s and w and h
        candidate = plan["model"][9*n:9*n+9]
        require(bool(candidate[0]) == (u or not supplied), ("基础见证变化", row))
        possible = {name for name, model in zip(NAMES, candidate[1:]) if model}
        expected = {(t, y, c) for t, y, c in NAMES if (u or not supplied) and (not strict or not t or s)
                    and (not a or t) and (not e or y) and (e or c)}
        require(possible == expected, ("单向命名边界变化", row, possible, expected))
        if candidate[0]:
            require(tuple(i in candidate[0] for i in (*LABELS, 35110, 38072))
                    == (a, e, not e, a, e), ("见证的命名续接变化", row))
            passed[row] = ((a, e), possible)
    for j, m in zip(controls, plan["model"][-4:]):
        if strict and j == 24989:
            require(not m, "第 38 条应受阻")
            continue
        require(p["laws"][j][1] in m and 35034 not in m, ("原例变化", j))
    print("生效律", len(active), "强投汗", strict, "基本列有解", len(passed), "命名组合有解",
          sum(len(m) for _, m in passed.values()), "对照有解", len(controls) - strict, "无解", len(plan["bad"]))
    return (dict(p, inputs=inputs), plan, None), passed


def minimum(rows, forward):
    """按单栏改变找必要项，再只用这些栏重读全部目标，核对充分性。"""
    def values(x):
        a, b = rows[x]
        return (a, b) if forward else (b, a)
    required = set()
    for x in rows:
        a, b = values(x)
        for j in range(len(x)):
            y = x[:j] + (not x[j],) + x[j+1:]
            if y in rows and values(y)[0] == a and values(y)[1] != b:
                required.add(j)
    check = {}
    for x in rows:
        a, b = values(x)
        key = a, tuple(x[j] for j in sorted(required))
        require(check.setdefault(key, b) == b, "必要栏未达到充分")
    return "".join("FSWCHUEQXYZIJK"[j] for j in sorted(required))


def combine(passed, supplied, linked, both):
    rows, image, names = {}, set(), set()
    for row, (old, codes) in passed.items():
        f, s, w, c, h, u, _ = row
        for q, x, y, z in product((False, True), repeat=4):
            if linked and q:
                continue  # 合读后不设重复的询问栏，实际 delayed 取脉缓
            p = f and s and (w and c if both else w or c) and u and (h if linked else q)
            d = x or y or z
            rows[row + (q, x, y, z)] = old, (p, d)
            image.add((*old, p, d, y))
            names.update((*code, p, d, y) for code in codes)
    expected = {(a, e, p, d, y) for a, e, p, d, y in product((False, True), repeat=5)
                if (not y or d) and (not (linked and both and p) or a)
                and (not (linked and supplied and not both and a) or p)}
    require(expected == image, "前件联合像变化")
    expected_names = {(t, j, k, p, d, y) for t, j, k, p, d, y in product((False, True), repeat=6)
                      if (j or k) and (not y or d) and (not (linked and both and p) or t)}
    require(expected_names == names, "命名联合像变化")
    fw, bw = (minimum(rows, f) for f in (True, False))
    require(set(fw) == set("CXYZ" + ("" if linked and both else "FS")
                           + ("" if supplied else "U") + (("" if both else "H") if linked else "WQ")),
            ("正向补证变化", fw))
    require(set(bw) == set("WE" + ("" if supplied and linked and not both else "FSH")),
            ("反向补证变化", bw))
    alt = {}
    disagree = set()
    for k, (old, (p, d)) in rows.items():
        x, y, z = k[-3:]
        for history in product((False, True), repeat=3):
            other = x or all(history) or z
            alt[k + history] = old, (p, other)
            if d != other:
                disagree.add((x, y, z, *history))
    require(len(disagree) == 8 and sum(t[1] for t in disagree) == 7, "同名异义边界变化")
    require(minimum(alt, True) == fw.replace("Y", "") + "IJK" and minimum(alt, False) == bw,
            "改用风痱条件后的补证变化")
    print("".join(str(int(i)) for i in (supplied, linked, both)),
          len(rows), len(image), len(names), fw, bw, "两读分歧", len(disagree), "/ 64")


def main():
    arg = ArgumentParser()
    arg.add_argument("--who-text", type=Path)
    path = arg.parse_args().who_text
    if path:
        who(path)
    doc = load(ROOT / "data/medical-harness.json")
    g = joined(doc["global"])
    p = g["program"]
    active = list(accepted(p["laws"], "joint"))
    require(active == g["profiles"]["joint"]["active"], "生效表不符")
    sources(doc, p, active)
    shared = set(g["instantiation"]["shared_atoms"])
    fixed = set(g["instantiation"]["profiles"]["joint"]["shared"]["forced_or_selected"])
    require(len(shared) == 40 and len(fixed) == 34 and
            fixed == set(g["joint_witness"]["profiles"]["joint"]["common_model"]["common"]),
            "固定共同量不符")
    blocks, tables = zip(*(table(p, shared, fixed, u, strict)
                           for strict, u in product((False, True), repeat=2)))
    print("浮、缓、斜线开关，记录数，前件联合像，命名联合像，正向栏，反向栏")
    for supplied, linked, both in READINGS:
        combine(tables[supplied], supplied, linked, both)
    os.environ["MEDICAL_HARNESS_REPLAY"] = "interpreted"
    print(invoke(["--run", "Replay.lean"], emit(blocks), len(blocks)))


if __name__ == "__main__":
    main()
