"""在原有据联合表内重验死亡结局、同诊和读法。各项试验互不写回。"""
from collections import Counter
from itertools import product
from argparse import ArgumentParser

from global_closure import accepted
from global_conflicts import legal, relevant
from global_document import load
from global_ledger import require
from global_named import joined
from global_program import ordered_codes
from global_solver_labels import _profile, _verify_profile, rows
from global_solver_trials import _audit, _solve
from unified_norms import DATA, PERSON, columns, keys, reduced, schema

# 有据联合表从零起。结局以原有三个受事区分。按来源行及断死/不死合并同义分支。
ENDS = {33264: "$patient", 34121: "伤寒", 38841: "少阴"}
PULSE = (26926, 26927, 26928, 26929)
COLD = (27420, 27422)
LIVE = {26938, 26939, 27625}
DUAL = {"SH08C.10", "SH08C.11", "SH11B.48"}
PARALLEL = (28023, 28030, 28037, 28038)
PAIR = {28023: 33452, 28030: 33450, 28037: 33471, 28038: 33472}
HEADS = {23322, 23870, 24210, 26091, 26092, 26556, *PULSE, 26940, 26941,
         27409, 27420, 27421, 27422, 27424, 27624, 27880, 27881, 28023, 28030, 28039}


def name(laws, j):
    k, = {key.split("@")[0] for key in laws[j][3]}
    return k


def audit_sources(g):
    p = g["program"]
    a, laws = p["atoms"], p["laws"]
    on = list(accepted(laws, "joint"))
    ext = relevant(laws, on)[0]
    require(len(on) == 53382 and len(ext) == 20456 and
            all(a[i] == ["actual", "结果", b, "死", None] for i, b in ENDS.items()) and
            {j for j in on if abs(laws[j][1]) in ENDS} == HEADS, "死亡范围变化")
    require({j for j in on if abs(laws[j][1]) == 38261} == LIVE and
            a[38261] == ["actual", "结果", "$patient", "生", None], "生的来源有变")
    terminals = set(ENDS) | {38261, 39592, 39596, 46105, 46123, 46124}
    require(all(not terminals.intersection(map(abs, laws[j][0])) for j in on)
            and all(x[0] not in terminals and x[1] not in terminals
                    for o in p["options"] for x in o["members"])
            and all(o["trigger"] not in terminals for o in p["options"])
            and not (terminals & set(g['instantiation']['shared_atoms'])), "结局有下游依赖")
    for j in HEADS:
        k, = (k for k in laws[j][3] if g["citations"][k]["role"] != "premise")
        f = g["formulae"][g["citations"][k]["formula"]]
        require((f["frame"], f["strength"], f["time"], f["quantifier"]) ==
                ("episode", "actual", None, "forall"), ("结局时标或语气变化", k))
    for j, k in PAIR.items():
        require(a[abs(laws[j][1])][0] == "actual" and a[laws[k][1]][0] == "expected",
                ("平行句的语气变化", j, k))
    require(a[36202] == ["reaction", "发汗后", "大汗"] and
            a[39584] == ["observed", "微弱数"] and a[46103] == ["observed", "脉微弱数"] and
            not any(abs(laws[j][1]) in {36202, 38247, 38248, 38249, 2770, 39584, 46103,
                                        35023, 38857, 39571, 39593, 39594} for j in on),
            "试验所用独立观察改变")
    return ext


def variant(p, *, soft=(), gate=False, merge=False, pulse=False, history=False,
            twice=False, sweat=False, life=False, jaundice=False):
    """只替换指定试验的语义。预断标签保存原有符号及来源，不能充当实际生死。
    独立的同诊限制只作用于所列完整病候。跨受事合并须另有受诊者。
    """
    laws, a = p["laws"].copy(), p["atoms"].copy()

    def add(j, xs, y):
        laws.append([sorted(set(xs), key=abs), y, "bridge" if y else "integrity",
                     {"link/prognosis." + str(j): 4}])

    def guard(j, *xs):
        laws[j] = [sorted(set(laws[j][0]).union(xs), key=abs), *laws[j][1:]]

    if twice:
        for j in PULSE:
            guard(j, 38247, 38248)
    if sweat:
        for j in (23320, 23322):
            guard(j, 36202)
        add(23322, [33262, 36202], 721)
    if gate:
        for j in PULSE[:2]:
            add(j, [*laws[j][0], 38249], 0)
        for j in COLD:
            add(j, [*laws[j][0], -35023], 0)
        if life:
            for j in (26940, 26941):
                add(j, [*laws[j][0], 37226], 0)
            add(27624, [*laws[27624][0], 39110], 0)
    if life:
        add(38261, [38261], -33264)
        add(39592, [39592], -39596)
    if jaundice:
        add(32905, [45452, 45454], -6434)
        add(32905, [45452, -6434], 45454)
    if history:
        # 灸后不温、下利后脉绝与手足厥冷各须有据，不能仅由下利等推出。
        for j, x in ((33451, 39571), (33469, 39593), (33470, 39594)):
            guard(j, x)
    if pulse:
        for x, y in ((39584, 46103), (46103, 39584)):
            add(28030, [PERSON, 35651, x], y)
    for j in sorted(soft):
        body, h, role, src = laws[j]
        laws[j] = [body, len(a), role, src]
        a.append(["forecast", h, j])
    if merge:
        for k in (34121, 38841):
            for sign in (-1, 1):
                add(k, [PERSON, sign*k], sign*33264)
    return dict(p, laws=laws, atoms=a)


def verify(g, pr, label, full=False):
    on = list(accepted(pr["laws"], "joint"))
    view = dict(program=pr, instantiation=g["instantiation"],
                profiles={"joint": dict(g["profiles"]["joint"], active=on)})
    print(label, flush=True)
    if full:
        record = _profile(view, pr, "joint")
        print("保留规范", _verify_profile(view, pr, "joint", record), flush=True)
    else:
        record, _ = reduced(view, "joint", schema(pr, "joint")[0])
    require(record["fixed"] == g["label_boundaries"]["profiles"]["joint"]["fixed"]
            and relevant(pr["laws"], on)[0] == relevant(g["program"]["laws"],
            g["profiles"]["joint"]["active"])[0], "改变公共量或外给域")
    return record


def replay(pr, fixed, tests):
    on = list(accepted(pr["laws"], "joint"))
    given = [sorted(set(xs).union(fixed)) for xs in tests]
    require(all(legal(pr["atoms"], t) for t in given), "输入未过结构检查")
    z = _solve(pr, on, given)
    _audit(pr, on, dict(z, inputs=given))
    require(all(legal(pr["atoms"], m) for m in z["model"] if m), "回代不合法")
    return z["model"]


def census(g, base, q, row):
    laws = q["laws"]
    _, signed, _, cone = relevant(laws, list(accepted(laws, "joint")))
    batch = list(rows(base))
    why = columns(laws, cone, signed, [xs for xs, _, _ in batch])
    count = {x: bin(word).count("1") for (_, x), word in why.items()}
    require(all(t == "对反" for t, _ in why) and len(batch) == sum(count.values()) == 4816
            and len(why) == 24 and [count[x] for x in ENDS] == [2740, 3, 20],
            "冲突终点或多重性发生变化")
    print("全部肯否终点", count)
    prior = g["label_boundaries"]["profiles"]["joint"]
    actual = keys(base)
    old = {tuple(xs): i for i, (xs, _, _) in enumerate(rows(prior)) if tuple(xs) in actual}
    group, anchored, witnesses = Counter(), Counter(), {}
    patient, orig = set(base["patient"]), set(prior["patient"])
    dead, sweating = set(), set()
    for i, (xs, path, _) in enumerate(batch):
        endpoint, = (x for (_, x), word in why.items() if word >> i & 1)
        if row == i:
            print("撤规范号", i, "原号", old.get(tuple(xs)), "终点", endpoint,
                  "输入", xs, "路径", path, "明细", [(v, q["atoms"][abs(v)]) for v in xs])
        if endpoint not in ENDS:
            continue
        pos, = [j for j in path if laws[j][1] == endpoint]
        neg, = [j for j in path if laws[j][1] == -endpoint]
        pair = name(laws, pos), name(laws, neg)
        oid = old[tuple(xs)]
        require((i in patient) == (oid in orig), "原受诊者投影有变")
        group[pair] += 1
        if i in patient:
            anchored[pair] += 1
        choice = len(xs), oid, i, pos, neg
        witnesses[pair] = min(choice, witnesses.get(pair, choice))
        dead.add(tuple(xs))
        if pos == 23322:
            sweating.add(tuple(xs))
    require((len(old), len(dead), len(group), sum(anchored.values())) == (4795, 2763, 25, 696),
            "来源分层有变")
    for k in sorted(group):
        print("断死、不死", *k, "极小组", group[k], "固定受诊者", anchored[k],
              "短例的原号、撤规范号、两端律", witnesses[k][1:])
    # 独立核对全部来源的直积，不能把 2592 份推导当作 2592 条独立病例。
    sweat = [{721}] + [set(laws[j][0]) for j in [*range(53385, 53416), 53451]] + [
        set(laws[j][0]) for j in (3679, 3789, 4527)]
    people = [{PERSON}, {36412}, {36414}, {36417}]
    scopes = [{x} for x in range(33237, 33243)]
    rivals = [set(laws[j][0]) - {PERSON} for j in (26928, 26929, 28030)]
    expected = {frozenset({33262, 33265, 33266} | u | v | w | r)
                for u, v, w, r in product(sweat, people, scopes, rivals)}
    require(len(sweating) == 2592 == len(expected) and expected == set(map(frozenset, sweating)),
            "施汗来源不符")
    return dead, sweating


def frontier(edges, claims):
    # 固定断生、不死行选择后，极大集必含所有不与这些行相冲的纯断死行。
    left = sorted({j for j, _ in edges})
    require(len(left) in (4, 6) and len(claims) == 19, "行数变化")
    out = []
    for mask in product((0, 1), repeat=len(left)):
        take = {j for j, b in zip(left, mask) if b}
        take |= (claims - set(left)) - {k for j, k in edges if j in take}
        if any({j, k} <= take for j, k in edges):
            continue
        if all(any({j, k} <= take | {x} for j, k in edges) for x in claims - take):
            out.append(take)
    return out


def ordering(edges, claims):
    """求统一截止时点。若无环，返回每行的逐点最早层及达到界的链。"""
    chain = {x: (x,) for x in sorted(claims)}
    for _ in claims:
        changed = False
        for j, k in sorted(edges):
            if len(chain[j]) >= len(chain[k]):
                if k in chain[j]:
                    return None, chain[j][chain[j].index(k):] + (k,)
                chain[k] = chain[j] + (k,)
                changed = True
        if not changed:
            levels = {x: len(c) for x, c in chain.items()}
            require(all(levels[j] < levels[k] for j, k in edges), "截止时点反序")
            return levels, max(chain.values(), key=lambda c: (len(c), c))
    raise ValueError("未收敛")


def graph(g, fixed, life):
    p, laws = g["program"], g["program"]["laws"]
    pos = sorted(j for j in HEADS if laws[j][1] > 0)
    neg = sorted((HEADS - set(pos)) | (LIVE if life else set()))
    claims = {name(laws, j) for j in HEADS}
    tests = {(i, j): {PERSON, *laws[i][0], *laws[j][0]} for i, j in product(neg, pos)}
    print("生同窗推出不死", life, "交叉合给", len(tests))
    impossible = {ij for ij, xs in tests.items() if not legal(p["atoms"], xs)}
    require(impossible == ({(26938,27422), (26939,27422)} if life else set()) and
            all({33774,-33774} <= tests[ij] for ij in impossible), "同诊恶寒肯否有变")
    for ij in impossible:
        del tests[ij]
    for gate in (False, True):
        soft = variant(p, soft=(HEADS | LIVE if life else HEADS), gate=gate, life=life)
        outcomes = replay(soft, fixed, tests.values())
        good = set()
        for (i, j), m in zip(tests, outcomes):
            forbidden = gate and (name(laws, i) == name(laws, j) or (i == 27409 and j in COLD))
            require(bool(m) != forbidden, ("前件相容性", i, j))
            if m:
                require(all(soft["laws"][k][1] in m for k in (i, j)), "预断未同真")
                good.add((i, j))
        for merge in (False, True):
            edges = {(name(laws, i), name(laws, j)) for i, j in good
                     if merge or (33264 if i in LIVE else -laws[i][1]) == laws[j][1]}
            maximal = frontier(edges, claims)
            levels, chain = ordering(edges, claims)
            size = (95 if merge else 43) if life else (64 if merge else 25)
            require((len(edges), bool(levels)) == (size - (5 if life else 3)*gate, gate and not life)
                    and maximal,
                    "端点图有变")
            print("同诊限制", gate, "同人合并", merge, "边", len(edges), "整行极大强读",
                  sorted(map(len, maximal)), "必要次序或环", chain, "最早层", levels)
            for s in maximal:
                print("可并用", sorted(s))
            if levels:
                require(max(levels.values()) == 3 and len(chain) == 3, "层数有变")
            if life and gate:
                require(all((i,j) in edges for i,j in product(DUAL, repeat=2) if i != j),
                        "反向两例缺一")
                for c in sorted(DUAL):
                    kept = claims - DUAL | {c}
                    cut = {(a,b) for a,b in edges if a in kept and b in kept}
                    slots, _ = ordering(cut, kept)
                    require(slots and max(slots.values()) == 3, "逐一保留不能达到")
                    print("可保留双向条", c, "并保留所有单向条", len(kept))
            # 每个极大组合在全部同给前件上回代。未选读法仍保留来源预断。
            for take in maximal:
                trial = variant(p, soft={j for j in pos+neg if name(laws, j) not in take},
                                gate=gate, merge=merge, life=life)
                require(all(replay(trial, fixed, [tests[t] for t in sorted(good)])), "未保留见证")


def readings(g, fixed):
    """以完整规范核对平行句。实际结局的两极试加只作为查询，绝不充当原外给项。"""
    p = g["program"]
    laws = p["laws"]
    alt = variant(p, history=True, pulse=True, soft=PARALLEL, jaundice=True)
    a = {PERSON, 35651, 39382, 39570}
    b = {PERSON, 40050}
    c = {PERSON, 35651, 6434, 31898}
    tests = [a, a | {39571}, a | {39572,39573}, a | {39571,39572,39573},
             b, b | {39593}, b | {39594}, b | {39593,39594},
             c, c | {-36445}, {PERSON,35651,46103}, {PERSON,35651,39584},
             {45452}, {45452,6434}, {45452,-6434}, {45452,45454},
             {45452,45454,6434}, set(laws[28071][0])]
    ext = relevant(laws, g["profiles"]["joint"]["active"])[0]
    require(all(xs <= ext for xs in tests), "平行句输入域")
    u, v = (replay(pr, fixed, tests) for pr in (p,alt))
    require(all(u) and [i for i, m in enumerate(v) if not m] == [16], "疸病肯否试例")
    require(all(46105 in u[i] and 9144 in u[i] and (46105 in v[i]) == (i in (1,3))
                and (46106 in v[i]) == (i == 3) for i in range(4)), "未灸倒填")
    require(all({46123,46124} <= set(u[i]) and (46123 in v[i]) == (i in (5,7))
                and (46124 in v[i]) == (i in (6,7)) for i in range(4,8)), "脉绝倒填")
    require(all(46108 in v[i] and (46110 in v[i]) == (39590 in v[i]) == (i == 9)
                for i in (8,9)), "今自愈与不差后预断混淆")
    require(-33264 in u[11] and -33264 not in u[10] and 46104 not in u[11] and
            all({46102,46104,alt["laws"][28030][1]} <= set(v[i]) and -33264 not in v[i]
                for i in (10,11)), "下利脉微弱数漏项")
    require(all((45451 in v[i]) == (i == 13) and (45453 in v[i]) == (i in (14,15))
                for i in range(12,16)) and {45451,45453} <= set(u[16]) and
            45453 not in u[14] and {37072,35524} <= set(v[17]), "未记或可治、难治错接")
    # 生死分别查实际观测的两个补全。晬时脉还后是否温与脉未记分开。
    tests = []
    answers = []
    for x, y, at, pulse, warm in product((0,1),(0,1),(0,1),(0,1,-1),(0,1)):
        xs = b | {z for z in (x*39593,y*39594,at*37059,pulse*39595,warm*5314) if z}
        tests.append(xs)
        answers.append((bool(x and y and at and pulse == 1 and warm),
                        bool(x and y and at and pulse == -1)))
    for pr in (p,alt):
        m = replay(pr, fixed, tests)
        for row, (live, dead) in zip(m, answers):
            require(row and (46125 in row) == (pr["laws"][28037][1] in row) == live
                    and (46126 in row) == (pr["laws"][28038][1] in row) == dead,
                    "复诊条件已变")
    require(all(replay(alt, fixed, [s | {h} for s in tests for h in (39596,-39596)])),
            "预断强制了实际生死")
    require(all(replay(alt, fixed, [c | {-36445,h} for h in (33264,-33264)])),
            "自愈的预断强制了生死")
    print("平行句及难治等", len(u), "晬时", len(tests), "生死触发", Counter(answers))


def required(g, pr, fixed):
    cols = set(g["clinical"]["profiles"]["joint"]["columns"])
    ids = set(g["profiles"]["joint"]["mandatory"].values())
    seeds = [set(pr["inputs"][i]) | ({PERSON} if i in cols else set()) for i in sorted(ids)]
    shared = set(g["instantiation"]["shared_atoms"])
    m = replay(pr, fixed, seeds)
    require(len(m) == 10134 and all(row and {z for z in row if abs(z) in shared} == fixed
            for row in m), "有规定输入不再可补全")
    print("规定输入", len(m), "各有见证，同一公共量", len(fixed))


def renamed(before, after):
    """疸病的同诊明否可用两项给出。比较替换前后的完整极小输入，另列直接同给。"""
    old = {xs for xs in before if -6434 in xs}
    require(not any(45452 in xs or 45454 in xs for xs in before), "疸病原有其他阻挡")
    copies = {ordered_codes((set(xs) - {-6434}) | {45452,45454}) for xs in old}
    require(len(copies) == len(old) and after-before == copies | {(6434,45452,45454)},
            "新显反证中还有其他原因")
    print("疸病同诊换写", len(copies), "另有直接同给", (6434,45452,45454))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--row", type=int, help="查撤规范后的极小输入号，0 至 4815")
    args = parser.parse_args()
    require(args.row is None or 0 <= args.row < 4816, "编号越界")
    g = joined(load(DATA)["global"])
    p = g["program"]
    audit_sources(g)
    base, q = reduced(g, "joint", schema(p, "joint")[0])
    fixed = set(base["fixed"])
    dead, sweating = census(g, base, q, args.row)
    readings(g, fixed)
    strict = keys(base)
    for label, opts in (
            ("仅保留预断", dict(soft=HEADS)),
            ("同诊限制和预断", dict(soft=HEADS, gate=True)),
            ("同诊限制和原断", dict(gate=True)),
            ("同诊限制、同人合并", dict(gate=True, merge=True)),
            ("下利平行句只作预断", dict(soft=PARALLEL, history=True, pulse=True)),
            ("下利平行句保留原强弱，同位互接脉候", dict(history=True, pulse=True)),
            ("同诊、平行预断和两次汗证", dict(gate=True, soft=PARALLEL, history=True,
                                           pulse=True, twice=True)),
            ("同窗生推出不死", dict(life=True)),
            ("同窗生推出不死和脉候对举", dict(life=True, gate=True)),
            ("同窗生推出不死、脉候对举和同人合并", dict(life=True, gate=True, merge=True)),
            ("疸病同诊不渴", dict(jaundice=True)),
            ("施汗后大汗子域", dict(sweat=True))):
        pr = variant(p, **opts)
        rec = verify(g, pr, label)
        new = keys(rec)
        print("与撤规范原边界同组", len(strict & new), "失去", len(strict-new),
              "另显", len(new-strict), "原施汗仍相同", len(new & sweating))
        if label == "仅保留预断":
            require(new == strict - dead, "有预断以外的变化")
        if opts.get("jaundice"):
            renamed(strict, new)
        if opts == dict(history=True, pulse=True):
            copies = {ordered_codes((set(xs)-{39584}) | {46103})
                      for xs in strict if 39584 in xs}
            require(len(copies) == 916 and new == strict | copies, "脉微弱数换写有变")
        if opts.get("life") and not opts.get("gate"):
            fresh = [path for xs,path,_ in rows(rec) if tuple(xs) not in strict]
            require(len(fresh) == 2740 and
                    all(set(path) & LIVE and 28037 not in path for path in fresh),
                    "生的时窗错接")
        if opts.get("sweat"):
            hits = Counter()
            for xs,path,_ in rows(rec):
                if tuple(xs) in strict:
                    continue
                got = set(xs) | {pr["laws"][j][1] for j in path}
                x, = (x for x in got if x > 0 and -x in got)
                hits[x] += 1
            print("汗后大汗另显组的终点", hits)
    for life in (False, True):
        graph(g, fixed, life)
    for opts in (dict(soft=HEADS), dict(soft=PARALLEL, history=True, pulse=True, jaundice=True),
                 dict(gate=True, life=True, merge=True)):
        required(g, variant(p, **opts), fixed)
    prior = g["label_boundaries"]["profiles"]["joint"]
    rec = verify(g, variant(p, soft=HEADS), "原规范，仅保留预断", True)
    require(keys(rec) == keys(prior) - dead, "原规范边界出现其他变化")
    alt = variant(p, soft=PARALLEL, history=True, pulse=True, jaundice=True)
    revised = verify(g, alt, "原规范，平行预断、复诊前件、同脉与疸病不渴", True)
    before, after = keys(prior), keys(revised)
    renamed(before, after)
    require(len(before-after) == 924 and before-after <= dead, "改读影响了预后外的原反证")
    sample = [2503,3289,45452,45454,50329,50337]
    require(rows(revised)[35069][0] == sample and rows(prior)[31961][0] ==
            [2503,3289,-6434,50329,50337] and all(replay(p,fixed,[sample])),
            "跨书同诊示例改变")
    print("原规范与平行读法同组", len(before & after), "失去", len(before-after),
          "另显", len(after-before))


if __name__ == "__main__":
    main()
