"""重放可明给正反的表现。在内存试接同篇漏风命名，核对原输入及全部新增极小组。"""
from argparse import ArgumentParser
from collections import Counter
from itertools import product

from global_clinical import _eligible
from global_closure import accepted
from global_conflicts import legal, relevant
from global_document import load
from global_ledger import require
from global_math import CONFIGS
from global_named import joined
from global_solver_labels import rows
from global_solver_trials import _audit, _solve
from unified_norms import DATA, reduced, schema

GRAIN = {2503, 38506, 721, 31900, -33774}
HEART = {5692, 5695}
WIND = {7005, 7085}
MEAL = {7083, 7085}
LINK = [[7004], 7083, "bridge", {"link/state.name.SW42.9@3": 15}]
# 底本分项、上游文义与实参逐一核对。新加的 7004 → 7083 不计入原表。
CHAIN = {
    27122: ([2503, 38506], 36553, "SH08E.11@1"),
    53747: ([36553], 38031, "link/state.name.SH08E.11@1"),
    26849: ([721, 31900, -33774, 38031], 38153, "SH08C.1@1"),
    53442: ([38153], 33721, "link/yangming.sign.1"),
    26851: ([721, 31900, -33774, 38031], 38155, "SH08C.1@3"),
    53444: ([38155], 1469, "link/yangming.sign.3"),
    4464: ([7005], 7004, "SW42.9@3"),
    4527: ([7083, 7085], 7084, "SW42.13@3"),
    53337: ([7084], 721, "link/observation.SW42.13@3"),
}
for i, out in enumerate((23872, 2445, -721)):
    key = f"SW31.21@{6+i}"
    CHAIN[3650+i] = ([5692, 5695], 5698+i, key)
    CHAIN[53329+i] = ([5698+i], out, "link/observation."+key)

# 仅在 --texts 模式从已有本地书库逐字查验。行号是纯文本缓存辅助定位。
TEXT = {
    "重廣補注黃帝內經素問": [(608, "心在液為汗，今病熱故無汗以出。"),
        (791, "飲酒中風，則為漏風"), (795, "腠理開疏，故食則汗出")],
    "黃帝內經太素": [(425, "頭痛面赤無汗，"), (503, "眠寒飲酒中風，則為漏風。"),
        (506, "食則汗出，甚則身汗"), (506, "二曰因食汗甚，病甚無汗；")],
    "針灸甲乙經": [(897, "頭痛面赤，無汗。"), (1045, "飲酒中風，則為漏風。"),
        (1053, "食則汗，甚則身汗")],
    "針灸甲乙經_1": [(3292, "頭痛，面赤，無汗。"), (4666, "飲酒中風則為漏風，"),
        (4682, "食則汗出，甚則身汗")],
    "類經": [(870, "漏風之病，因於飲酒中風也。"), (870, "食入於陰，長氣於陽，故食則汗出。"),
        (927, "熱與心氣分爭"), (927, "汗為心液，心熱則液亡，故無汗。")],
    "黃帝素問直解": [(2569, "食則汗出，甚則自汗"), (2570, "上文飲酒中風，則為漏風。"),
        (2570, "食則汗出者，言身若無汗，食入則汗出也")],
    "金匱玉函經": [(342, "其身必重，短氣腹滿而喘"), (375, "食谷欲嘔者，屬陽明")],
    "古本康平傷寒論": [(441, "其身必重。短氣腹滿而喘。"), (486, "食穀欲嘔。屬陽明也。"),
        (486, "〖注〗（得湯反劇者。屬上焦也。）")],
    "醫宗金鑑·訂正仲景全書傷寒論註": [(916, "若其人身重，熱困於體也；")],
    "註解傷寒論": [(1129, "身重、短氣、腹滿而喘，有潮熱者，熱入腑也。"),
        (1220, "食谷欲嘔者，胃不受也")],
}


def texts():
    archive = DATA.parents[1] / "formal" / ".lake" / "tmp" / "library"
    for book, quotes in TEXT.items():
        lines = (archive / (book+".txt")).read_text(encoding="utf-8").splitlines()
        for i, q in quotes:
            require(q in lines[i-1], (book, i, q))
    print("缓存书名", len(TEXT), "短引", sum(map(len, TEXT.values())))


def solve(p, nm, active, fixed, seeds):
    values = [sorted(fixed | set(s)) for s in seeds]
    z = _solve(p, active, values, nm)
    _audit(p, active, dict(z, inputs=values), nm)
    require(all(not m or legal(p["atoms"], set(m)) for m in z["model"]), "回代见证不合法")
    return z


def examples(g, p, nm, linked):
    laws = p["laws"]
    active = list(accepted(laws, nm))
    fixed = set(g["label_boundaries"]["profiles"][nm]["fixed"])
    domain = relevant(laws, active)[0]
    probes = [(GRAIN, 33721, [27122, 53747, 26849, 53442]),
              (GRAIN, 1469, [27122, 53747, 26851, 53444]),
              (MEAL, 721, [4527, 53337])]
    probes += [(HEART, v, [3650+i, 53329+i]) for i, v in enumerate((23872, 2445, -721))]
    if linked:
        probes = [(WIND, 721, [4464, len(laws)-1, 4527, 53337])]
    seeds, bad, drop = [], {}, {}
    for base, out, path in probes:
        facts = base | {-out}
        require(facts <= domain and out in domain and legal(p["atoms"], facts), (nm, facts))
        known = set(facts)
        for j in path:
            require(j in active and set(laws[j][0]) <= known, (nm, path))
            known.add(laws[j][1])
            drop.setdefault(j, []).append(facts)
        require(out in known and -out in known, (nm, path, out))
        bad[len(seeds)] = abs(out)
        seeds.extend([facts, base | {out}] + [facts-{x} for x in sorted(facts)])
    if not linked:
        seeds.append(WIND | {-721})
    z = solve(p, nm, active, fixed, seeds)
    require({b["input"]: b["reason"] for b in z["bad"]} ==
            {i: [["opposite", out]] for i, out in bad.items()}, (nm, z["bad"]))
    if not linked:
        require(7004 in z["model"][-1] and 7083 not in z["model"][-1], "原命名已自动接入")
    for j, cases in drop.items():
        z = solve(p, nm, [k for k in active if k != j], fixed, cases)
        require(not z["bad"], (nm, "撤项失败", j))
    print(nm, "试接" if linked else "原表", "反证", len(bad), "反向给证及撤项见证",
          len(seeds)-len(bad)+sum(map(len, drop.values())))


def profiles(g, bases, signs, bridges):
    """给齐每个联合取值。另保留原文中间判断，仅撤从中间判断转为实见的几条律。"""
    p = g["program"]
    active = list(accepted(p["laws"], "joint"))
    fixed = set(g["label_boundaries"]["profiles"]["joint"]["fixed"])
    domain = relevant(p["laws"], active)[0]
    targets = {abs(x) for x in signs}
    patterns = list(product(*[(x, -x) for x in signs]))
    seeds = [base | set(vals) for base in bases for vals in patterns]
    require(all(s <= domain and legal(p["atoms"], s) for s in seeds), "全给证不合法")
    require(all(not targets & {abs(x) for x in s} for s in bases), "前件夹带答案")
    old = solve(p, "joint", active, fixed, seeds)
    bad = {r["input"]: {tuple(t) for t in r["reason"]} for r in old["bad"]}
    for i, s in enumerate(seeds):
        require(bad.get(i, set()) == {("opposite", abs(x)) for x in signs if -x in s},
                ("原表有其他阻断", s))
    cut = solve(p, "joint", [j for j in active if j not in bridges], fixed, seeds)
    mids = {p["laws"][j][0][0] for j in bridges}
    require(not cut["bad"] and all(mids <= set(v) for v in cut["model"]), "仍有阻断或丢掉中间项")
    shared = set(g["instantiation"]["shared_atoms"])
    require(len(fixed) == 34 and all({x for x in v if abs(x) in shared} == fixed
                                    for v in cut["model"]), "共同量改变")
    print("所问表现", signs, "前件", len(bases), "肯否组合", len(seeds),
          "原可行", len(seeds)-len(bad), "切断投射后可行", len(cut["model"]))
    if signs == (33721, 1469):
        # 把四候作另需观察。中间项仅在确有相应给证时记下，攻里支仍须齐备原前件。
        rules = p["laws"].copy()
        for i, sign in enumerate((33721, 23592, 1469, 3515)):
            need, h, *rest = rules[26849+i]
            require(rules[53442+i][:2] == [[h], sign], "四候投射改变")
            rules[26849+i] = [sorted(need+[sign], key=abs), h, *rest]
        require(relevant(rules, active)[0] == domain, "作前件改变允许域")
        q = dict(p, laws=rules)
        probes = [GRAIN, GRAIN | {38158}, GRAIN | {33721, 23592, 1469, 3515, 38158}]
        z = solve(q, "joint", active, fixed, seeds+probes)
        hit = rules[26853][1]
        require(not z["bad"] and hit in z["model"][-1] and hit not in z["model"][-2] and
                not set(z["model"][-3]) & {33721, 23592, 1469, 3515} and
                all({x for x in v if abs(x) in shared} == fixed for v in z["model"]),
                "改作前件后未得到所述见证")
        print("改四候为给证后可行", len(seeds), "另给证前后核外欲解", hit)
        return q


def paired(g, cases):
    """独立生成两种后件的输入，复核是否逐项相同，允许多种字面取法。"""
    def family(sign, j):
        return {frozenset(v)-{-sign} for v, path, _ in cases if -sign in v and j in path}
    bases = family(33721, 53442)
    require(bases == family(1469, 53444) and len(bases) == 864 and frozenset(GRAIN) in bases,
            "两组前件不再对应")
    p = g["program"]
    # 分别固定直接汗出和直接阳明，其余部分取可能的替代给证。
    common = {31900, -33774}
    ym = {s-common-{721} for s in bases if 721 in s}
    sweat = {s-common-{38031} for s in bases if 38031 in s}
    require(len(ym) == 24 and len(sweat) == 36 and
            {frozenset(common | k | t) for k in ym for t in sweat} == bases, "不能分开替换")
    print("阳明与汗出的外给组", len(ym), len(sweat))
    observed = [s for s in bases if all(x == 2503 or p["atoms"][abs(x)][0] == "observed" for x in s)]
    print("仅含受诊者与观察栏", len(observed), "明给汗出的组数", sum(721 in s for s in observed))
    require(len(observed) == 165 and all(2503 in s for s in observed), "观察栏口径改变")
    require(not legal(p["atoms"], {721, -721}) and legal(p["atoms"], {7548, -721})
            and cases[866][:2] == [[-721, 7548], [53408]] and
            p["laws"][53408][:2] == [[7548], 721], "汗出字面包含对照改变")
    return sorted(bases, key=sorted)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--texts", action="store_true", help="另核已有本地书库的引文")
    if parser.parse_args().texts:
        texts()
    g = joined(load(DATA)["global"])
    p, laws = g["program"], g["program"]["laws"]
    for j, (body, head, src) in CHAIN.items():
        require(laws[j][:2] == [body, head] and laws[j][3][src] == 15, (j, "实参或出处改变"))
    norms, _ = schema(p, "joint")
    pure, _ = reduced(g, "joint", norms)
    cases = list(rows(pure))
    core = {frozenset(v): i for i, (v, _, _) in enumerate(cases)}
    require(len(core) == len(cases) == 4816, "原表范围改变")
    focus = {21, 865, 940, 958, 963, 964, 983, 1001, 1928, 2089}
    sought = {frozenset(cases[i][0]): i for i in focus}
    ids = {sought[frozenset(v)]: i for i, (v, _, _) in
           enumerate(rows(g["label_boundaries"]["profiles"]["joint"])) if frozenset(v) in sought}
    require(set(ids) == focus, "原号定位失败")
    print("放宽后编号、原表固定规则编号", sorted(ids.items()))
    alternative = profiles(g, paired(g, cases), (33721, 1469), {53442, 53444})
    alternate = dict(program=alternative, profiles=g["profiles"], instantiation=g["instantiation"])
    revised, _ = reduced(alternate, "joint", norms)
    retained = {frozenset(v) for v, _, _ in rows(revised)}
    require(retained == {frozenset(v) for v, path, _ in cases
                         if not {53442, 53444}.intersection(path)} and len(retained) == 3088,
            "四候改为给证后的全部阻断组变化")
    profiles(g, [HEART], (23872, 2445, -721), {53329, 53330, 53331})
    new = dict(p, laws=laws+[LINK])
    g2 = dict(program=new, instantiation=g["instantiation"], profiles={
        nm: dict(g["profiles"][nm], active=g["profiles"][nm]["active"]+[len(laws)]) for nm in CONFIGS})
    more, _ = reduced(g2, "joint", norms)
    added = {frozenset(v) for v, _, _ in rows(more)}
    copied = {(s-{7083}) | {7005} for s in core if 7083 in s}
    require(len(added) == 4938 and not copied.intersection(core) and
            added == set(core) | copied and WIND | {-721} in copied, "新增组并非恰好按命名替换")
    print("试接只增", len(copied), "其中明否身重、腹满、汗出的输入",
          Counter(x for s in copied for x in (-33721, -1469, -721) if x in s))
    for nm in CONFIGS:
        examples(g, p, nm, False)
        examples(g, new, nm, True)
    fixed = set(pure["fixed"])
    ids = sorted(set(g["profiles"]["joint"]["mandatory"].values()))
    persons = set(_eligible(g, "joint")[0])
    required = [set(p["inputs"][i]) | ({2503} if i in persons else set()) for i in ids]
    z = solve(new, "joint", g2["profiles"]["joint"]["active"], fixed, required)
    shared = set(g["instantiation"]["shared_atoms"])
    require(not z["bad"] and len(ids) == 10134 and all(
        {x for x in v if abs(x) in shared} == fixed and
        (7005 not in s or {7004, 7083} <= set(v) and 721 not in v)
        for v, s in zip(z["model"], required)), "规定列未通过")
    print("试接后规定列仍有共同见证", len(ids), "给饮酒中风的列", sum(7005 in s for s in required))


if __name__ == "__main__":
    main()
