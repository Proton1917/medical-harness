"""逐点检查脉书候选的举按分层和跨语境转用。默认仅用十一列，加 --joint 重取联合表。"""
import argparse
from collections import Counter
from itertools import product

import unified_pulse as u


def layers():
    # 顺序为 F、N、T、B、C。举取与按取各自允许两个特征有无。
    preimages = Counter()
    for f, nl, nd, tl, td in product((False, True), repeat=5):
        preimages[f, nl or nd, tl or td, f and nl, f and tl] += 1
    for f, n, t, b, c in product((False, True), repeat=5):
        possible = (not b or f and n) and (not c or f and t)
        u.check(bool(preimages[f, n, t, b, c]) == possible, "分层投影不符")
    print("举按合计", sum(preimages.values()), "投影", len(preimages),
          "FNT 齐时各 BC 的原像数",
          [preimages[True, True, True, b, c] for b, c in product((False, True), repeat=2)])


def projections():
    import unified_pulse_joint as j
    g = j.joined(j.load(j.DATA)["global"])
    active = g["profiles"]["joint"]["active"]
    fixed = set(g["joint_witness"]["profiles"]["joint"]["common_model"]["common"])
    shared = set(g["instantiation"]["shared_atoms"])
    required = j.expand(g, "joint")
    u.check((len(active), len(fixed), len(shared), len(required[0])) == (53382, 34, 40, 10134),
            "本版联合表变动")
    pools = {}
    for pair, direct in product(j.BINDINGS, (True, False)):
        table = j.projection(g, pair, direct, active, required, fixed, shared)
        j.exact_phase_masks(pair, direct, table)
        pools[pair, direct] = table
    return pools


# 三条假设独立。BT 与 CN 各要一个点，不能强迫二者指同例。分层异读只在另采明排浮数时要求 FN 非 B。
TESTS = {
    "基线": {},
    "BT": {"BT": u.B & u.T},
    "CN": {"CN": u.C & u.N},
    "两例": {"BT": u.B & u.T, "CN": u.C & u.N},
    "兼用独称排除": {"BT": u.B & u.T, "CN": u.C & u.N, "非单浮": u.C & ~u.A},
    "另给浮层非数": {"BT": u.B & u.T, "CN": u.C & u.N, "浮层非数": u.F & u.N & ~u.B},
    "改选共同浮": {"BT": u.B & u.T, "CN": u.C & u.N},
    "共同浮保留A": {"BT": u.B & u.T, "CN": u.C & u.N},
}


def common_masks():
    # 对固定数、紧判据，重选共同浮 G。分别放宽为任意 G，及要求 A 包含于 G、G 包含于 F。
    def permits(z, bounded):
        a, b, c, f, n, t = (bool(z & (1 << j)) for j in range(6))
        return any((not bounded or ((not a or g) and (not g or f))) and
                   b == (g and n) and c == (g and t) for g in (False, True))
    out = {}
    for bounded, name in enumerate(("改选共同浮", "共同浮保留A")):
        direct = u.mask(z for z in range(u.SIZE) if permits(z, bounded))
        lower = u.B | u.C | (u.A if bounded else 0)
        upper = (u.F if bounded else u.ALL) & ~(u.N & ~u.B | u.T & ~u.C)
        interval = u.ALL & ~(u.B & ~u.N | u.C & ~u.T | lower & ~upper)
        u.check(direct == interval, "重选浮的区间与穷举不符")
        out[name] = direct
    return out


def projected(case, pool):
    valid, req = u.background(case)
    if pool is not None:
        valid &= pool["ordinary"]
        req.update((n, w) for n, w in pool.items() if n.isdigit())
        for k, role in (("49", "after"), ("50", "chi"), ("83", "dry")):
            req[k] &= pool[role]
    return valid, req


def verify(case, valid, req, extra):
    needs = {**req, **extra}
    rows = u.exact_table(case, (valid, needs))
    for h, shapes in rows:
        cells, request = u.signed(valid, needs, u.FULL[h])
        for r in u.index(shapes):
            shape = u.SHAPES[r]
            within, want = u.relation(shape)
            selected = u.choose(cells & within, {**request, **want})
            u.validate(case, u.FULL[h], shape, selected)
            for k, z in selected.items():
                u.check(z >= 0 and valid >> z & 1, ("型超范围", k, z))
                if k in needs:
                    u.check(needs[k] >> z & 1, ("给证未实现", k, z))
            for flag, word in (("BT", "BFNT"), ("CN", "CFNT")):
                if flag in extra:
                    u.check(all(selected[flag] >> u.COLUMNS.index(a) & 1 for a in word), flag)
            if "非单浮" in extra:
                u.check(selected["非单浮"] & 5 == 4, "未实现 C 且非 A")
            if "浮层非数" in extra:
                u.check(selected["浮层非数"] & 26 == 24, "未实现 FN 且非 B")
            if "位沉" in extra:
                u.check(selected["位沉"] & 44 == 36, "未实现 CT 且非 F")
    return rows


def report(pools, direct=None):
    name = "局部" if pools is None else "原表" if direct else "分层"
    count = Counter()
    masks = common_masks()
    # 仅取两原称均须正向分解的背景，另外五项开关全遍历。
    for case in (c for c in u.CASES if c[2] == 3):
        pool = None if pools is None else pools[case[:2], direct]
        valid, req = projected(case, pool)
        tables = {}
        for key, extra in TESTS.items():
            rows = verify(case, valid & masks.get(key, u.ALL), req, extra)
            tables[key] = dict(rows)
            if key != "基线":
                u.check(all(sh & ~tables["基线"][h] == 0 for h, sh in rows), "新增要求扩大可行域")
            count[key, "例"] += bool(rows)
            count[key, "H"] += len(rows)
            count[key, "关系"] += sum(u.count(sh) for _, sh in rows)
            if case == u.PRIOR["projection"][0]:
                print(name, "正向参考背景", key, len(rows), sum(u.count(sh) for _, sh in rows),
                      "H3 至 H5", sorted({u.FULL[h][2:5] for h, _ in rows}))
        for key in ("BT", "CN", "两例"):
            # 比较一般定理给出的禁形和十一列的整张联合答案，保留所有其它假设及外延形状。
            def compatible(h):
                apart, recover_n, recover_t = u.FULL[h][2:5]
                return apart == "-" or (("CN" not in TESTS[key] or recover_n == "-") and
                                        ("BT" not in TESTS[key] or recover_t == "-"))
            expect = {h: sh for h, sh in tables["基线"].items() if compatible(h)}
            u.check(tables[key] == expect, (key, case, "另有差异"))
        for key in masks:
            # 保留全部外延关系，核对 one_crossing 与 full_extent 是否穷尽额外限制。
            expected = {}
            for h, shapes in tables["两例"].items():
                if h & 4:
                    continue
                if case[0] != "F" and h & 32 and h & 24 != 24:
                    shapes = u.mask(j for j in u.index(shapes)
                                    if key == "改选共同浮" and 0 not in u.SHAPES[j][1:])
                if shapes:
                    expected[h] = shapes
            u.check(tables[key] == expected, (key, case, "另有浮判据限制"))
        # 单独切换 F 为位置义，取消 C 蕴涵 F，保留 C 蕴涵 T，仍须有 CFT 的旧例。
        position = (*case[:2], 1, *case[3:])
        valid, req = projected(position, pool)
        valid &= ~(u.C & ~u.T)
        for key, extra in (("位置义基线", {}), ("位置义另给沉位浮紧", {"位沉": u.C & ~u.F})):
            rows = verify(position, valid, req, extra)
            if extra:
                u.check(all(not h & 18 for h, _ in rows), "位沉条件未排除 H2 或 H5")
            count[key, "例"] += bool(rows)
            count[key, "H"] += len(rows)
            count[key, "关系"] += sum(u.count(sh) for _, sh in rows)
    for key in (*TESTS, "位置义基线", "位置义另给沉位浮紧"):
        print(name, key, "有解背景、完整真值、联立关系", *(count[key, x] for x in ("例", "H", "关系")))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--joint", action="store_true")
    args = parser.parse_args()
    layers()
    report(None)
    if args.joint:
        data = projections()
        for control in (True, False):
            report(data, control)
