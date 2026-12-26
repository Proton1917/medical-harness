"""同一套有据联合模型上合用分类、脉证、腹诊和处置候选。所有试验仅在内存中。"""
from argparse import ArgumentParser
from collections import Counter
from itertools import product
from global_clinical import _eligible
from global_closure import accepted, consequences
from global_conflicts import legal, relevant, CoverIndex
from global_document import load
from global_ledger import require
from global_named import joined
from global_regions import change
from global_solver_labels import _profile, _verify_profile, rows
from global_solver_options import _options
from global_solver_trials import _solve, _audit
from unified_branches import DATA
import unified_classification as cls

A, B, C, F, N, T = 3289, 33816, 33806, 26891, 33716, 33785
PERSON, W, J, WARM, MID = cls.TOPIC, cls.W, cls.J, cls.WARM, cls.MID
P, BAN, ADVISE, MA, SILVER = 34667, 33957, 33854, 35713, 53626
K109 = {33836, 34120, 35115, 36795}
CASE = {PERSON, W, 38066, 24128, F, N, T} | K109
# 每个开关统一施于所有患者和诊次。b、c 各自把复合脉投到两项同位特征。
KEYS = "wmrdBCbcntxpasyj"
ALL = set(KEYS)
REFERENCE = set("wmrdbc")
OBSTACLES = ("wnB", "wtC", "dnB", "dtC", "ntx")
QUESTION = [ADVISE, P, MA, 35952, BAN, 16562, 37037, 1469, WARM, MID, A, B, C, F, N, T]


def ordered(keys):
    return "".join(k for k in KEYS if k in keys)


class Menu:
    def __init__(self, g):
        self.g = g
        self.fixed, self.shared = cls.mapping(g, False)
        self.raw = g["program"]
        self.active = g["profiles"]["joint"]["active"]
        self.dom = relevant(self.raw["laws"], self.active)[0]
        p, ids, _, meta = change(g, "qualified")
        require({v[1] for v in meta["edits"]} == set(range(25167, 25172)), "金鉴口径变化")
        self.ind = p["laws"][25168][1]
        self.excess = ids["observed", "表实"]
        self.here = len(p["atoms"])
        template = cls.extended(p)
        base = len(p["laws"])
        self.general = len(template["atoms"])
        # 吴氏最喜发汗与仲景可汗的出处语气不互换，分别使用已有的一般建议和指征。
        other, _, _, _ = change(g, "both_layered")
        term = other["atoms"][other["laws"][37041][1]]
        require(term == ["general_advice", "act", "induced_sweating"] and term not in template["atoms"],
                "指征与一般建议混用")
        b, _, role, refs = p["laws"][37041]
        self.laws = p["laws"].copy()
        self.laws[37041] = [b, self.general, role, refs]
        self.q = dict(p, laws=self.laws, atoms=template["atoms"] + [term])
        self.add = {key: [law] for key, law in zip("wmr", template["laws"][base:])}
        require(p["laws"][25853][:2] == [sorted(K109), 36794], "腹满预断错位")
        options = {
            "d": [([36794], 1469)], "B": [([B], A)], "C": [([C], A)],
            "b": [([B], F), ([B], N)], "c": [([C], F), ([C], T)],
            "n": [([F, N], B)], "t": [([F, T], C)], "x": [([B, C], 0)],
            "p": [([self.ind], P)], "a": [([MA], P)], "s": [([SILVER], P)],
            "y": [([self.general], ADVISE)], "j": [([44776], 38356)],
        }
        for key, pairs in options.items():
            self.add[key] = [cls.bridge(xs, h, "integrate/" + key) for xs, h in pairs]
        require("".join(self.add) == KEYS and len(ALL) == 16, "候选清单变化")
        self.plus = {self.excess, self.here}
        require(len(self.dom) == 20456 and not self.plus & self.dom and
                relevant(self.laws, self.active)[0] == self.dom | {self.excess}, "试验外给域变化")

    def program(self, keys):
        require(set(keys) <= ALL, ("未知对应", keys))
        extra = [rule for k in ordered(keys) for rule in self.add[k]]
        return dict(self.q, laws=self.laws + extra)

    def run(self, p, inputs, skip=()):
        active = [j for j in accepted(p["laws"], "joint") if j not in skip]
        given = [sorted(self.fixed | set(xs)) for xs in inputs]
        result = _solve(p, active, given)
        _audit(p, active, dict(result, inputs=given))
        for v in result["model"]:
            if v:
                require({x for x in v if abs(x) in self.shared} == self.fixed, "共用量有变")
        return result

    def test(self, keys, inputs):
        return self.run(self.program(keys), inputs)


def benchmark(menu):
    g, p = menu.g, menu.raw
    old = p["laws"]
    cols, roles = _eligible(g, "joint")
    patients = set().union(*roles.values())
    seeds = [set(row) for row in p["inputs"]]
    ids = {tuple(row): i for i, row in enumerate(p["inputs"])}
    attached = {i: len(seeds)+k for k, i in enumerate(cols)}
    seeds.extend(seeds[i] | {PERSON} for i in cols)
    raw = {j: ids[tuple(old[j][0])] for j in menu.active if old[j][2] not in ("bridge","detail","integrity")}
    raw = {j: attached[k] if j in patients else k for j, k in raw.items()}
    current = raw.copy()
    old_size = len(seeds)
    for j in range(25167, 25172):
        require(j in patients, "诊次位置变化")
        current[j] = len(seeds)
        seeds.append(set(menu.laws[j][0]) | {PERSON})
    mandated = {attached.get(i, i) for i in g["profiles"]["joint"]["mandatory"].values()}
    require((len(raw), len(cols), len(patients), len(mandated)) == (52456, 10563, 18364, 10134), "分母变化")
    prior = None
    for name, variant, paths in (("旧表", p, raw), ("合用基础", menu.q, current),
            ("联合试读", menu.program(REFERENCE), current), ("全开", menu.program(ALL), current),
            ("原分支最大", menu.program(ALL-set("sy")), current)):
        active = list(accepted(variant["laws"], "joint"))
        test = seeds[:old_size] if variant is p else seeds
        models = menu.run(variant, test)["model"]
        require(all(models[i] for i in mandated), ("规定输入不相容", name))
        dead = []
        for j, i in paths.items():
            b, h = variant["laws"][j][:2]
            if not models[i]:
                dead.append(j)
            else:
                require(set(b) <= set(models[i]) and h in models[i], ("前件未命中", name, j))
        require(dead == ([27001, 38735, 46450] if name in ("旧表", "全开") else [27001]), (name, dead))
        data = [sorted(menu.fixed | xs) for xs in test]
        live, hits, errors = consequences(variant["laws"], active, data)
        ok = set(range(len(test))) - set(errors)
        require(ok == {i for i, v in enumerate(models) if v}, "闭包与逐项回代不合")
        if prior is None:
            prior = {z: live[z] for z in QUESTION}, ok
        print(name, len(active), "真析取", len(_options(variant, "joint", active, None)[0]), "受阻", dead)
        for kind, cols0 in (("规定", mandated), ("旧前件列", set(raw.values()))):
            common = cols0 & ok & prior[1]
            changes = {z: (len((prior[0][z]-live[z]) & common), len((live[z]-prior[0][z]) & common))
                       for z in QUESTION if (prior[0][z] ^ live[z]) & common}
            require(all(i in live[z] for i in common for z in QUESTION if z in models[i]),
                    "任取的析取不能冒充必然后件")
            print(kind, len(cols0), "共同相容", len(common), "失去与新增", changes)
        if name == "联合试读":
            print("联合试读各新增律命中", [(len(hits[j] & mandated), len(hits[j] & set(paths.values()) & ok))
                for j in active if j >= len(menu.laws)], flush=True)
    for key, j in (("s", 38735), ("y", 46450)):
        require(not menu.test(key, [seeds[current[j]]])["model"][0], ("单开实际不受阻", key))
    return seeds, current, mandated


def singles(menu):
    """证明相对于合用基础的可满足性保守边界。反例只补证，不先给处置结论。"""
    seeds = {
        "w": {W, A, 38066}, "r": {J, PERSON, menu.here} | cls.REVIEW,
        "d": K109 | {-1469}, "B": {B, -A}, "C": {C, -A}, "b": {B, -F}, "c": {C, -F},
        "n": {F, N, 33836, 35977, 35978, 35230}, "t": {A, T, 35949, 38066, PERSON},
        "x": {B, C}, "p": {PERSON, A, -721, menu.excess, 33836, 36411},
        "a": {PERSON, 36411, 3515, 6807, 35648},
        "s": set(menu.laws[38735][0]), "y": set(menu.laws[46450][0]),
        "j": set(menu.laws[32405][0]) | {J, 35787},
    }
    require(set(seeds) == ALL-{"m"} and all(xs <= menu.dom | menu.plus and legal(menu.q["atoms"], xs)
            for xs in seeds.values()), "单项反例不合法")
    require(all(menu.test("", list(seeds.values()))["model"]), "基础已排除单项反例")
    for key, facts in seeds.items():
        z = menu.test(key, [facts] + [facts-{v} for v in sorted(facts)])
        require(not z["model"][0] and all(z["model"][1:]), ("非极小", key, facts, z["bad"]))
        print(key, sorted(facts), z["bad"][0]["derivation"], z["bad"][0]["reason"])
    # 在任意旧域赋值上删去无来源的两个试验标志及指征，补上中焦，其他旧位不动。
    # 扩域后仅补中焦。先核对这些位置的全部产生式、后继、析取及共用量。
    p = menu.program("mrp")
    active = list(accepted(p["laws"], "joint"))
    absent = menu.plus | {menu.ind}
    touch = absent | {MID, -MID}
    require(not (touch & (menu.dom | menu.shared)), "新量已有外部或共同来源")
    for j in active:
        b, h = p["laws"][j][:2]
        require(h != -MID and (h not in absent or (h == menu.ind and menu.excess in b)) and
                not (set(b) & ({MID} | {-x for x in absent})), ("补值影响旧约束", j))
    for row in p["options"]:
        require(row["trigger"] not in touch and not any(touch & set(x) for x in row["members"]),
                "补值触及真析取")
    print("相容性最大保留", "原域 mrp", "扩域 m", flush=True)
    # 改为保护更早的 T 输入。p 与 y 只是恢复 T 的两个后件，不能再用其自身反例排除它们。
    old = dict(menu.raw, atoms=menu.q["atoms"])
    changed = {j for j in menu.active if menu.laws[j] != old["laws"][j]}
    require(changed == {25167, 25168, 25169, 25170, 25171, 37041}, "旧表改动越界")
    copy = {menu.ind: P, menu.general: ADVISE}
    for j in changed:
        b, h = menu.laws[j][:2]
        src, out = old["laws"][j][:2]
        require(set(src) <= set(b) and copy.get(h, h) == out, ("原后件不能延拓", j))
    require(all(menu.add[k][0][:2] == [[src], dst]
                for k, src, dst in (("p", menu.ind, P), ("y", menu.general, ADVISE))),
            "指征转用不匹配")
    raw_tests = [xs for key, xs in seeds.items() if key not in "py"]
    require(all(menu.run(old, raw_tests)["model"]), "反例已经无法在原表实现")
    cases = [{W, -MID}, {PERSON, A, -P, -MA, -35952}]
    prior = menu.run(old, cases)
    strong = menu.test(ALL, cases)
    require(bool(prior["model"][0]) and not prior["model"][1] and
            not strong["model"][0] and bool(strong["model"][1]), "跨表保守与恢复判别变化")
    require({t for why, t in prior["bad"][0]["reason"] if why == "opposite"} == {P, MA, 35952},
            "脉浮原三项并非都受旧表强制")
    print("保护旧表输入 原域 mrpy 扩域 mpy；保护全部旧赋值再去 m；反向全恢复失败")


def frontiers(menu):
    """联合设例的极小拒绝集、极大保留集。其余开关在边界见证中也实际开启。"""
    require(CASE <= menu.dom and legal(menu.q["atoms"], CASE), "联合设例不在旧域")
    antichain = [set(s) for s in OBSTACLES]
    for subset in antichain:
        r = menu.test(subset, [CASE])
        require(not r["model"][0], ("缺反证", subset))
        print("反证", ordered(subset), r["bad"][0])
    def good(s):
        return not any(c <= s for c in antichain)
    maxima, count = [], 0
    for choices in product((False, True), repeat=len(KEYS)):
        s = {key for key, on in zip(KEYS, choices) if on}
        if good(s):
            count += 1
            if not any(good(s | {key}) for key in ALL-s):
                maxima.append(s)
    for top in maxima:
        require(menu.test(top, [CASE])["model"][0], ("增补仍有其他冲突", ordered(top)))
    require(all(any(c-{x} <= s for s in maxima) for c in antichain for x in c), "逐撤未覆盖")
    print("联合设例相容", count, "再保原支", count//4, "极大", [ordered(x) for x in maxima])
    print("保原支须再去 sy", [ordered(x-set("sy")) for x in maxima], flush=True)
    return maxima


def controls(menu, data):
    """独立检验第109条与吴氏原证的交集。再与旧五苓散同诊题共用输入。"""
    seeds, paths, required = data
    equal = (CASE-{W}) | cls.WU
    minimal = {35115, -33774}
    windows = [CASE, equal, minimal, {35115}, {-33774}, {W, 35115}, K109 | {-1469},
               K109 | {-1469, 35965}, K109 | {-1469, -35965}, cls.WU, K109]
    for project, conditional in ((False, False), (True, False), (True, True)):
        p = menu.program(REFERENCE)
        if conditional:
            j, = (i for i, row in enumerate(p["laws"]) if row in menu.add["d"])
            p["laws"][j] = cls.bridge([36794, 35965], 1469, "integrate/d-unresolved")
        if project:
            p["laws"].append(cls.bridge([35115], 33774, "integrate/aversion"))
        z = menu.run(p, seeds+windows)
        require(all(z["model"][i] for i in required) and
                [j for j, i in paths.items() if not z["model"][i]] == [27001], "对读影响规定列或旧支")
        answers = z["model"][len(seeds):]
        expected = ([1, 2] if project else []) + ([7] if conditional else [6, 7, 8])
        require([i for i, row in enumerate(answers) if not row] == expected and
                (1469 in answers[-1]) == (not conditional), "成注对照变化")
        print("恶寒单向投射、腹满限不愈", project, conditional,
              "无解试验", [i for i, row in enumerate(answers) if not row],
              "四候得腹满", 1469 in answers[-1])
        if project:
            require(not answers[1] and not answers[2] and all(answers[k] for k in (0, 3, 4, 5, 9, 10)),
                    "误从阳明温病反推首条全部条件")
    rows0 = []
    for cls_id, pulse in product((WARM, W), (A, B, C)):
        letters = [pulse, -24082, 36207, 36208, 36008, cls_id]
        for values in product((0, -1, 1), repeat=len(letters)):
            rows0.append({PERSON, 34927} | {x*v for x, v in zip(letters, values) if v})
    for name, p in (("旧", menu.raw), ("基础", menu.q), ("联合", menu.program(REFERENCE)),
                    ("联合加两包含", menu.program(REFERENCE | {"B", "C"}))):
        z = menu.run(p, rows0)
        print("五苓散", name, [sum(not m for m in z["model"][n:n+729]) for n in range(0,len(rows0),729)])
    # 在全部规则同时开启时，额外对应也必须有独立原始依据可达。
    for keys in (REFERENCE, ALL-set("sy")):
        p = menu.program(keys)
        supply = {
            "w": {W}, "m": {W}, "r": cls.REVIEW | {PERSON, menu.here}, "d": K109,
            "B": {B}, "C": {C}, "b": {B}, "c": {C}, "n": {F, N}, "t": {F, T},
            "p": set(p["laws"][25168][0]), "a": set(p["laws"][46407][0]),
            "j": set(p["laws"][32405][0])
        }
        tags = ordered(keys-{"x"})
        trials = [supply[k] | {PERSON} for k in tags]
        checked = menu.run(p, trials)["model"]
        for k, model in zip(tags, checked):
            require(model and all(set(body) <= set(model) and h in model for body, h, *_ in menu.add[k]),
                    ("新增律未有非空触发", k))
        print("逐项正向对应均有依据", tags)


def strengthen(menu):
    """查明两组相冲所需输入和律，分别整表逐撤，独立替代路径另验。"""
    for name, switches, facts, laws in (
            ("汗", "wBn", {W, 38066, F, N}, [27331, 36068, 53688]),
            ("下", "dCt", {PERSON, 24128, F, T} | K109, [25853, 28608, 38432, 53681]),
            ("脉", "ntx", {F, N, T}, [])):
        p = menu.program(switches)
        entries = [facts]+[facts-{x} for x in sorted(facts)]
        z = menu.run(p, entries)
        require(not z["model"][0] and all(z["model"][1:]), ("输入撤项失败", name, z["bad"]))
        changed = list(range(len(menu.laws), len(p["laws"])))
        for j in changed + laws:
            require(menu.run(p, [facts], [j])["model"][0], ("撤律失败", name, j))
        print(name, "最小输入", sorted(facts), "逐撤律", len(changed + laws))


def coverage(menu):
    """为联合试读重建极小反证、支持上界和逐撤赋值。复核当次标志在本节不外给。"""
    p = menu.program(REFERENCE)
    active = list(accepted(p["laws"], "joint"))
    require(relevant(p["laws"], active)[0] == menu.dom | {menu.excess}, "输入域发生未申明改动")
    # 只将当前表送入固定规则核验器，重新生成所有原编号列，不能挪用旧模型。
    assignment = menu.run(p, p["inputs"])
    profile = dict(assignment, active=active, mandatory=menu.g["profiles"]["joint"]["mandatory"])
    current = dict(program=p, profiles={"joint": profile}, instantiation=menu.g["instantiation"])
    record = _profile(current, p, "joint")
    print("联合试读新边界", _verify_profile(current, p, "joint", record), flush=True)
    old = menu.g["label_boundaries"]["profiles"]["joint"]
    for same in (False, True):
        def sets(rec):
            take = set(rec["patient"]) if same else None
            return {tuple(x for x in xs if not same or x != PERSON)
                    for i, (xs, _, _) in enumerate(rows(rec)) if not same or i in take}
        before, now = sets(old), sets(record)
        print("固定受诊者", same, "原组保留", len(before & now), "不再极小", len(before-now),
              "新显或新增", len(now-before), "其中含表实", sum(menu.excess in xs for xs in now))
        require(not any(menu.excess in xs for xs in now), "扩域输入进入极小组，须分报原域")
        # 对集合差再作真子集查询，判别新冲突与原有冲突改变极小性。
        for first, second in ((before, now), (now, before)):
            idx = CoverIndex({frozenset(xs) for xs in first})
            changed = {xs for xs in second - first if not idx.covered(frozenset(xs))}
            print("新冲突" if first is before else "解除", len(changed), "可补全到不可补全的见证或反向见证",
                  min(changed, key=lambda xs: (len(xs), xs)), flush=True)
            del idx, changed
        del before, now


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--coverage", action="store_true", help="重算联合试读的固定规则冲突覆盖")
    menu = Menu(joined(load(DATA)["global"]))
    if parser.parse_args().coverage:
        coverage(menu)
    else:
        data = benchmark(menu)
        singles(menu)
        frontiers(menu)
        controls(menu, data)
        strengthen(menu)


if __name__ == "__main__":
    main()
