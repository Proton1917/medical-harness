"""只读复核处置顺序、给药反应与复诊。原律取有据联合完整表，附加对应仅在内存试算。"""
from collections import Counter
from itertools import combinations, product

from global_clinical import _eligible
from global_conflicts import legal, relevant
from global_document import load
from global_ledger import require
from global_named import joined
from unified_branches import check as verify_columns
from unified_classification import mapping
from unified_inference import DATA, TOPIC, Examiner

# 每处只取一个前件，投影到原段明确给出的那一汗与那一下。数字是执行律号。
WINDOWS = {
    25127: ("SH06A.39@1", "先發汗不解，而復下之", True),
    25195: ("SH06B.5@1", "大下之後，復發汗", False),
    25198: ("SH06B.6@1", "下之後，復發汗", False),
    25201: ("SH06B.7@1", "下之後，復發汗", False),
    25570: ("SH06C.27@1", "先下而不愈，因復發汗", False),
    26130: ("SH07A.18@1", "重發汗而復下之", True),
    26247: ("SH07A.41@2", "已發汗而復下之", True),
    26352: ("SH07B.7@2", "醫發汗，遂發熱惡寒，因復下之", True),
    26524: ("SH07B.40@1", "傷寒大下後，復發汗", False),
    29170: ("JG02A.6@2", "下之則痙，復發汗", False),
}
CHECK = {
    **{j: info[0] for j, info in WINDOWS.items()},
    **{25559 + i: f"SH06C.24@{i}" for i in range(1, 5)},
    25571: "SH06C.27@2", 25574: "SH06C.27@5", 26419: "SH07B.22@1", 26425: "SH07B.22@8",
    26525: "SH07B.40@2", 26527: "SH07B.40@4", 26950: "SH08C.12@6", 26952: "SH08C.13@2",
    26953: "SH08C.13@3", 26956: "SH08C.13@6", 26272: "SH07A.44@8", 26273: "SH07A.44@9",
    29980: "JG04.25@10", 29981: "JG04.25@11", 29982: "JG04.25@12",
}
REVERSE, PLAN, ACT = 36432, 36433, 36434


def subsets(items):
    ordered = sorted(items)
    for size in range(len(ordered) + 1):
        for group in combinations(ordered, size):
            yield frozenset(group)


def check_sources(doc, g, full):
    corpus = (DATA.parents[1] / "corpus" / "伤寒杂病论.txt").read_text(encoding="utf-8").splitlines()
    locations = {item["id"]: (loc, item) for loc in doc["research"]["locations"]
                 for item in loc["items"] if item["id"] in CHECK.values()}
    domain = relevant(full.laws, full.active)[0]
    active = set(full.active)
    seed, redundant = {}, []
    for j, key in CHECK.items():
        loc, item = locations[key]
        line = corpus[loc["line"] - 1]
        body, head, role, sources = full.laws[j]
        require(line == loc["text"] and line[item["start"]:item["end"]] == item["quote"]
                and role == "direct" and j in active and sources[key] & 4
                and j in g["citations"][key]["laws"], ("条文或规则错位", j, key))
        if j in WINDOWS:
            require(WINDOWS[j][1] in item["quote"], ("未见所指先后", key))
        seed[j] = set(body) - {TOPIC}
        require(set(body) <= domain and legal(full.atoms, set(body) | {TOPIC})
                and full.status(seed[j], head) == "必然"
                and full.status(seed[j], head, j) == "两可", ("正反或撤律", j))
        for x in sorted(seed[j]):
            status = full.status(seed[j] - {x}, head)
            if status != "两可":
                redundant.append((j, x, status))
    require(redundant == [(26525, -35099, "必然")] and sum(map(len, seed.values())) == 117,
            ("单撤未重现", redundant))
    entries = [j for j in full.active if {REVERSE, PLAN, ACT} &
               {abs(x) for x in full.laws[j][0] + [full.laws[j][1]]}]
    require(entries == list(range(25560, 25564))
            and [full.atoms[x] for x in (PLAN, ACT)] ==
            [["order", kind, "sweat_before_purge"] for kind in ("prescribed_first", "performed_first")]
            and full.atoms[REVERSE] == ["actual", "评价", "$patient", "逆", ["of", "汗下先后"]],
            "第90条适用范围变化")
    print("底本和原律", len(seed), "撤律后两可", len(seed), "撤项", sum(map(len, seed.values())),
          "有其他推导", redundant)
    return seed


def graphs(full, seed):
    """保留共享赋值，举出各合取及每一种原定、实作组合的见证。"""
    hist = Counter()
    minimal = set()
    for group in subsets(WINDOWS):
        facts = set().union(*(seed[j] for j in group))
        incompatible = bool(25201 in group and {26130, 26247} & group)
        require(legal(full.atoms, facts | {TOPIC}) == (not incompatible)
                and (full.model(facts) is None) == incompatible, ("原表与肯否不合", group))
        if incompatible:
            if not any(g < group for g in minimal):
                minimal.add(group)
            hist["给证相反"] += 1
            continue
        order = {WINDOWS[j][2] for j in group}
        hist[len(order)] += 1
        # 两个变量独立外给时，所有原段后件仍应在模型中。比较第90条评价正反两侧。
        for plan, act in product((PLAN, -PLAN), (ACT, -ACT)):
            q = REVERSE if (plan > 0) != (act > 0) else -REVERSE
            data = facts | {plan, act}
            model = full.model(data)
            require(model and q in model and full.model(data | {-q}) is None
                    and all(full.laws[j][1] in model for j in group), ("次序对照", group, plan, act))
        # 独立枚举零至三次的所有汗下串，核对首个可承载所选边的长度。
        def realizes(word):
            return all(any(a == first and b != first for a, b in combinations(word, 2))
                       for first in order)
        size = next(n for n in range(4) if any(realizes(w) for w in product((True, False), repeat=n)))
        require(size == (0, 2, 3)[len(order)], ("事件数", group, size))
    require(hist == {"给证相反": 384, 0: 1, 1: 78, 2: 561} and
            minimal == {frozenset((25201, 26130)), frozenset((25201, 26247))}, ("范围", hist))
    print("十组前件", sum(hist.values()), "同给相反", hist["给证相反"], "空组、单向、双向",
          hist[0], hist[1], hist[2], "原定与实作四格", 4 * sum(hist[x] for x in range(3)))


def policies(g, full, seed):
    """加到全部患者上的固定候选。旧前件通过与任意旧给证可保留须分查。"""
    program = g["program"]
    guards = {j: seed[j] | {TOPIC} for j in WINDOWS}
    signs = {j: ACT if entry[2] else -ACT for j, entry in WINDOWS.items()}
    # 新前件能否合用已有完整模型，逐对核到正反同给或同一套参数下的完整见证。
    edges = set()
    for i, j in combinations(WINDOWS, 2):
        if signs[i] == signs[j]:
            continue
        facts = guards[i] | guards[j]
        if full.model(facts) is None:
            require({6434, -6434} <= facts, "未获严格反证")
        else:
            require(legal(full.atoms, facts), "两段共同输入不合法")
            edges.add(frozenset((i, j)))
    # 第90条之外无读写，未知实作及逆否可以重取。原定保留。真析取与共同量也须不读这两位。
    require(all(abs(a) not in (ACT, REVERSE) for opt in full.choices.values()
                for a in [opt["trigger"]] + [x for pair in opt["members"] for x in pair])
            and not full.shared & {ACT, REVERSE} and len(edges) == 22, "改变了旧量或触及其他约束")
    safe = [s for s in subsets(WINDOWS) if not any(e <= s for e in edges)]
    maximal = {s for s in safe if not any(s < bigger for bigger in safe)}
    require(len(safe) == 82 and maximal == {
        frozenset(j for j in WINDOWS if signs[j] == sign) for sign in (ACT, -ACT)
    } | {frozenset((25201, 26130, 26247))}, "极大范围改变")
    # 两个位置都须可在任意旧解释上补全。45 与 60 各能和所有反向组同给。
    require(all(frozenset((i, j)) in edges for i in (25127, 25198)
                for j in WINDOWS if signs[i] != signs[j]), "方向分组前提")
    assignments = [s for s in safe if WINDOWS.keys() - s in safe]
    require(set(assignments) == {frozenset(j for j in WINDOWS if signs[j] == sign)
                                 for sign in (ACT, -ACT)}, "双位置固定分组")
    new = [[sorted(guards[j], key=abs), signs[j], "bridge", {"trial/" + CHECK[j]: 4}]
           for j in WINDOWS]
    p = dict(program, laws=full.laws + new)
    added = list(range(len(full.laws), len(p["laws"])))
    active = full.active + added
    trial = Examiner(p, active, full.fixed, full.shared)
    for j in WINDOWS:
        opposite = guards[j] | {-signs[j]}
        require(legal(full.atoms, opposite) and full.model(opposite) and
                trial.model(opposite) is None, ("旧域明确外给实作", j))
    for group in subsets(WINDOWS):
        facts = set().union(*(guards[j] for j in group))
        model = trial.model(facts)
        require(bool(model) == (len({signs[j] for j in group}) <= 1), ("整表合用后次序", group))
    # 在原规则列里，原定与实作独立给出的第90条仍按原同诊口径核验。
    cols, roles = _eligible(g, "joint")
    patients = set().union(*roles.values())
    original = program["inputs"]
    ids = {tuple(row): i for i, row in enumerate(original)}
    attached = {i: len(original)+k for k, i in enumerate(cols)}
    given = [sorted(full.fixed | set(row)) for row in original]
    given.extend(sorted(set(given[i]) | {TOPIC}) for i in cols)
    mandatory = {attached.get(i, i) for i in g["profiles"]["joint"]["mandatory"].values()}
    paths = {}
    for j in full.active:
        body, _, role, _ = full.laws[j]
        if role not in ("bridge", "detail", "integrity"):
            i = ids[tuple(body)]
            paths[j] = attached[i] if j in patients else i
    require((len(paths), len(mandatory)) == (52456, 10134), "旧前件计数变化")
    for sys, on in ((program, full.active), (p, active)):
        models = verify_columns(sys, on, given, full.shared, full.fixed)
        require(all(models[i] for i in mandatory)
                and [j for j, i in paths.items() if not models[i]] == [27001, 38735, 46450],
                "规定输入或分支受阻变化")
        for j, i in paths.items():
            if models[i]:
                require(full.laws[j][1] in models[i], ("原结论未回代", j))
        print("前件复核", len(on), "规定、去重前件中实作位已赋值",
              [sum(ACT in models[i] or -ACT in models[i] for i in use)
               for use in (mandatory, set(paths.values()))])
    print("固定次序对应", len(edges), "对有障碍，未给实作与逆否时", len(safe),
          "组可保留，极大组", sorted(sorted(s) for s in maximal), "双位置标号分法", len(assignments))


def visits(full, seed):
    a, b = seed[26524], seed[26527]
    require(full.laws[53310][:2] == [[-35689], -35099]
            and full.laws[53697][:2] == [[37723, 37725], 0]
            and full.status(a, 37723) == full.status(b, 37725) == "必然"
            and full.status(a, 37725) == full.status(b, 37723) == "排除"
            and legal(full.atoms, a | b | {TOPIC}) and full.model(a | b) is None, "第164条")
    core = a | {35099}
    require(full.model(core) is None and all(full.model(core - {x}) for x in core)
            and all(full.model(core, cut) for cut in (26524, 53310))
            and full.model(core, 26525) is None, "初复诊混同的极小冲突")
    for j, x in [(25571, 36450), (25571, 36452), (25574, 35901), (26419, 37587),
                 (26419, 35901), (26419, 37586), (29981, 41808), (29981, 41807)]:
        require(full.status(seed[j], x) == "两可", ("无依据续接", j, x))
    require(full.status(seed[26273] - {721}, 37384) == "两可"
            and full.status(seed[29981] | {41808}, 41807) == "必然", "方后反应")
    # 每次只给已核对的八项的一部分。补交旧资料和单纯增加复诊所见分别计数。
    needed, late = seed[26956], {38292, 38295, 38296}
    early = needed - late
    require(early == {35523, 38031, 38158, 38293, 38294}, "复诊前件错位")
    values = {s: full.status(set(s), 38298) for s in subsets(needed)}
    require(all(v == ("必然" if s == needed else "两可") for s, v in values.items()),
            "复诊并非单纯合取")
    def classes(future):
        return len({tuple(values[h | f] for f in subsets(future)) for h in subsets(early)})
    require((classes(late), classes(needed)) == (2, 32), "遗漏可区分的病史")
    print("164条混诊极小给证", sorted(core), "214条部分记录", len(values),
          "只补复诊与允许补录原证的病史类数", classes(late), classes(needed))


def identity(program, full, seed):
    """穷尽三个续服决定的五种身份分组。保留原来的禁止对象，另验同一对象时相斥。"""
    guards = seed[26952] - {38289}
    require(guards == seed[26953] - {-38289} and full.laws[53702][:2] == [[38286, 38290], 0],
            "同次续服前件不合")
    def extend(extra):
        p = dict(program, laws=full.laws + extra)
        active = full.active + list(range(len(full.laws), len(p["laws"])))
        return Examiner(p, active, full.fixed, full.shared)
    results = []
    for now, tomorrow, other in ((0,1,2), (0,1,1), (0,0,1), (0,1,0), (0,0,0)):
        add = [[[38286, ban], 0, "integrity", {"trial/sequence": 4}]
               for slot, ban in ((tomorrow, 38298), (other, 38281)) if now == slot]
        trial = extend(add) if add else full
        good = 0
        for turn, later, stop in product((True, False), repeat=3):
            facts = guards | {38289 if turn else -38289}
            if later:
                facts |= seed[26956]
            if stop:
                facts |= seed[26950]
            denied = turn and ((later and now == tomorrow) or (stop and now == other))
            require(legal(full.atoms, facts | {TOPIC}) and full.model(facts)
                    and (trial.model(facts) is None) == denied, ("续服决定", facts, add))
            good += not denied
        results.append(good)
    require(results == [8, 8, 6, 6, 5], ("分组穷举", results))
    extra = [[[37385, 41776, 41806], 41808, "bridge", {"trial/jg-response": 4}]]
    trial = extend(extra)
    require(trial.status(seed[29981], 41807) == "必然" and
            all(trial.status(seed[29981], 41807, j) == "两可"
                for j in (29981, len(full.laws), 29982)), "复服反应接续")
    print("三处决定五种同指各八组相容数", results, "附方复服汗出试接与三处逐撤通过")


def main():
    doc = load(DATA)
    g = joined(doc["global"])
    program = g["program"]
    full = Examiner(program, g["profiles"]["joint"]["active"], *mapping(g, False))
    print("联合律", len(full.active), "共同量", len(full.fixed), "真析取", len(full.choices))
    seed = check_sources(doc, g, full)
    graphs(full, seed)
    policies(g, full, seed)
    visits(full, seed)
    identity(program, full, seed)


if __name__ == "__main__":
    main()
