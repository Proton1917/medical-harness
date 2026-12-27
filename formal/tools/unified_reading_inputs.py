"""合读的外给边界。每组只含同一绑定上的资料，另以固定受诊者为背景复核。"""
from argparse import ArgumentParser
from collections import defaultdict
import re

from global_closure import accepted, consequences
from global_conflicts import CoverIndex, legal, relevant
from global_ledger import require
from global_named import joined
from global_solver_labels import _positions, _profile, _trace, _verify_profile, rows
from global_solver_trials import _solve, _audit
from lookup import read_document
from outline import ROOT, BOOKS
from unified_reading import build

LIMIT = 16560


def _domains(g, reading):
    table = reading["table"]
    old = g["program"]["laws"]
    new = table["program"]["laws"]
    active = table["profiles"]["joint"]["active"]
    before, _, prior, _ = relevant(old, g["profiles"]["joint"]["active"])
    after, _, targets, _ = relevant(new, active)
    # 一项旧词可能来自几个受事。按生效前件核准各自有无明否，不把一份
    # 无受事资料同时送给各个受事，也不由一处明否替其他受事补明否。
    retired, typed = set(), set()
    for j, mapping in reading["mapping"].items():
        if old[j][2] == "detail":
            continue
        for x in old[j][0]:
            if abs(x) in mapping:
                y = mapping[abs(x)] * (-1 if x < 0 else 1)
                require(y in new[j][0], ("外给受事错位", j, x, y))
                retired.add(x)
                typed.add(y)
    added = typed | {reading["excess"]}
    require(before - after == retired and after - before == added, "未声明的外给域变化")
    require(not (retired & prior or added & targets), "不同所指进入冲突依赖，须分域比较")
    require({j for j in reading["added"] if new[j][1] in targets} == {reading["added"][0]},
            "温病与中焦的冲突依赖变化")
    require(after == relevant(new, [j for j in active if j != 27001])[0],
            "撤空支改变外给域")
    print("原域、合读域、共同外给项", len(before), len(after), len(before & after),
          "原词", sorted(retired), "按受事", sorted(typed), "另给表实", reading["excess"])
    print("两域不共用的项均不进入相斥或拒绝的依赖。新增对应中只有温病方向进入。")
    return before & after


def _entries(record, patient, common):
    """patient 保存已按包含关系再取极小的行号。只在这个集合上去掉不可撤的受诊者。"""
    fixed = set(record["patient"]) if patient else None
    topic = record["topic"]
    for i, (xs, _, _) in enumerate(rows(record)):
        if fixed is not None and i not in fixed:
            continue
        require(common.issuperset(xs), ("极小组用了非共同项", i))
        yield tuple(x for x in xs if not patient or x != topic), i


def _replay(p, active, inputs, reading):
    checked = _solve(p, active, inputs)
    _audit(p, active, dict(checked, inputs=inputs))
    for model in checked["model"]:
        if model:
            require({x for x in model if abs(x) in reading["shared"]} == reading["fixed"]
                    and legal(p["atoms"], set(model)), "跨表试算改变共同量或违反单次绑定")
    return checked


def _compare(other, source, differences, opposite, patient, reading, label):
    """把差集中的每份原始输入单独送入另一张表，区分相容性改变和仅极小性改变。"""
    p = other["program"]
    active = other["profiles"]["joint"]["active"]
    background = reading["fixed"] | ({reading["topic"]} if patient else set())
    inputs = [sorted(background.union(xs)) for xs in differences]
    checked = _replay(p, active, inputs, reading)
    # 两侧都是反链。若另一侧有更小组，该组不可能也是本侧极小组，故只须查反向差集。
    smaller = CoverIndex({frozenset(xs) for xs in opposite})
    changed, examples = [], {}
    for (xs, i), model, given in zip(differences.items(), checked["model"], inputs):
        require(bool(model) != smaller.smaller(frozenset(xs)), ("跨表补全与子集检验不符", xs))
        if model:
            changed.append(given)
        kind = "对方可补" if model else "对方已由更小组阻断"
        if kind not in examples or (len(xs), xs) < (len(examples[kind][0]), examples[kind][0]):
            examples[kind] = xs, i
    print(label, len(inputs), "对方可补", len(changed), "对方有更小禁组", len(inputs) - len(changed))
    data = rows(source)
    for kind, (xs, i) in examples.items():
        print(label, kind, "例", list(xs), "本表反证律", data[i][1])
    return changed


def _cases(g, reading):
    """同一次诊察各自试给。逐撤文献前件，既不并入其他行，也不预填最终决定。"""
    t = reading["topic"]
    dry = frozenset((t, 3289, 36411))
    by_taiyin = dry | {38066}
    # 复核限读时只给规则实际要求的附加条件。两份明否分开撤，另查均未给的原例。
    guards = set(reading["table"]["program"]["laws"][36068][0]) - {48727}
    by_warm = frozenset((3289, 38066, 53140)) | guards
    overflow = frozenset((3191, 53140)) | guards
    thirst = frozenset((37778, -6434))
    cases = [dry, by_taiyin, by_warm, overflow, thirst]
    if guards:
        cases.extend((by_warm - guards, overflow - guards))
        print("太阴与溢饮两例另给", sorted(guards), "末两列保留原例不补明否")
    seeds = cases.copy()
    for core in cases:
        # 含受诊者的两例以它为固定背景，其余三例逐撤全部给证。
        seeds.extend(core - {x} for x in sorted(core - {t}))
    seeds = list(dict.fromkeys(seeds))
    inputs = [sorted(xs | reading["fixed"]) for xs in seeds]
    for name, table, rejected in (("原表", g, {dry, by_taiyin, thirst}),
                                  ("合读", reading["table"], {by_taiyin, by_warm, overflow, thirst})):
        p = table["program"]
        active = table["profiles"]["joint"]["active"]
        require(all(legal(p["atoms"], xs) for xs in seeds), "对照试给不合法")
        report = _replay(p, active, inputs, reading)
        require({xs for xs, m in zip(seeds, report["model"]) if not m} == rejected,
                ("同诊极小例改变", name, report["bad"]))
        print(name, "受诊者脉浮咽干、再给太阴病、太阴脉浮兼阳明温病、溢饮兼阳明温病、渴欲饮水兼明否渴",
              ["可补" if m else "受阻" for m in report["model"][:len(cases)]])
        for case in report["bad"]:
            i = case["input"]
            if i < len(cases):
                print("反证", sorted(seeds[i]), case["derivation"], case["reason"])


def _quotes(keys):
    """只回查实际终点所用的分项，按原行区间核字。相同原句支持几项时不重复引。"""
    corpus, quotes = {}, {}
    with (ROOT / "docs/统一理论/学说与文献.tsv").open(encoding="utf-8") as source:
        for line in source:
            fields = line.rstrip("\n").split("\t")
            if fields[0] != "分项" or fields[1] not in keys:
                continue
            key, text = fields[1], fields[5]
            path = "corpus/" + BOOKS[key[:2]] + ".txt"
            if path not in corpus:
                corpus[path] = (ROOT / path).read_text(encoding="utf-8").splitlines()
            m = re.fullmatch(re.escape(path) + r"#L(\d+)\[(\d+),(\d+)\)", fields[7])
            require(m, ("分项出处缺失", key))
            n, a, b = map(int, m.groups())
            require(corpus[path][n - 1][a:b] == text and key not in quotes, ("原行不符", key))
            quotes[key] = text
    require(quotes.keys() == keys, "有分项未回查")
    return quotes


def _repeated(free, patient, reading):
    """固定受诊者后，按原输入逐项对比。仅检查受诊者由哪项带入，不把三种病史合并。"""
    t = reading["topic"]
    drop = reading["fixed"] | {t}
    before, after = ({frozenset(xs) - drop for xs in group} for group in (free, patient))
    require(len(before) == len(free) and len(after) == len(patient) and after <= before,
            "新增极小组投影改变")
    extra = before - after
    laws = reading["table"]["program"]["laws"]
    bases = []
    for j in (53454, 53455, 53456):
        (x,), target = laws[j][:2]
        basis = {xs - {x} for xs in extra if x in xs}
        require(target == t and basis and basis <= after, ("受诊者投射非单项吸收", j))
        bases.append(basis)
        print("原给", x, "经", j, "补受诊者，固定后被更小组吸收", len(basis))
    require(all(b == bases[0] for b in bases) and sum(map(len, bases)) == len(extra),
            "三处并非同一批输入的分别扩充")
    print("全域多出的", len(extra), "组分别在同一批", len(bases[0]), "组上另给疮家、衄家或淋家")


def _without_limit(table, record, reading):
    """只缩小可外给的资料。原律、真析取、允许补全和规定列均不变。

    不含 LIMIT 的输入不可能包含任何用到它的极小组。反之原有其余极小组
    的全部真子集仍合法，故覆盖和极小性都保持。固定受诊者后同理。
    """
    p = table["program"]
    laws = p["laws"]
    active = table["profiles"]["joint"]["active"]
    external = relevant(laws, active)[0]
    touch = [j for j in active if any(abs(x) == LIMIT for x in (*laws[j][0], laws[j][1]))]
    require(touch == [11758] and LIMIT in laws[11758][0] and laws[11758][1] == 16559
            and LIMIT in external and -LIMIT not in external and LIMIT not in reading["shared"]
            and p["atoms"][LIMIT] == ["observed", "本次限取汗下两法"], "限两法不再仅作外给前件")
    for opt in p["options"]:
        require(abs(opt["trigger"]) != LIMIT and
                all(abs(x) != LIMIT for pair in opt["members"] for x in pair if x),
                "限两法进入析取")
    external.remove(LIMIT)
    # 一份撤项见证可为许多组复用，可能多给了这个标志。仅在见证中去掉它，
    # 不给明否，不删 11758、11759，也不清除独立成立的汗法或下法判断。
    models = [[x for x in m if x != LIMIT] for m in record["model"]]
    presence = defaultdict(int)
    seeds = []
    for i, m in enumerate(models):
        require(legal(p["atoms"], set(m)) and
                {x for x in m if abs(x) in reading["shared"]} == reading["fixed"], "删项后见证不合")
        seeds.append(sorted(external.intersection(m) | reading["fixed"]))
        for x in m:
            presence[x] |= 1 << i
    _audit(p, active, dict(inputs=seeds, model=models, bad=[]))
    topic = record["topic"]
    patient = set(record["patient"])
    active_set = set(active)
    counts = dict(external=len(external), minimal=0, patient=0, deletions=0, patient_deletions=0)
    for i, (xs, path, refs) in enumerate(rows(record)):
        if LIMIT in xs:
            continue
        require(external.issuperset(xs) and legal(p["atoms"], set(xs)), ("缩域后越界", i))
        _trace(laws, active_set, xs, path)
        _positions(xs, refs, len(models), presence, topic, i in patient)
        counts["minimal"] += 1
        counts["deletions"] += len(xs)
        if i in patient:
            counts["patient"] += 1
            counts["patient_deletions"] += len(xs) - (topic in xs)
    return counts


def _restricted_delta(old, new, key, lost, fresh, freed, blocked):
    # 按原始输入是否含限两法筛选。不能把原禁组减去一项后直接算作缩域禁组。
    def size(entries):
        return sum(LIMIT not in xs for xs in entries)
    removed, added, possible, impossible = map(size, (lost, fresh, freed, blocked))
    kept = old[key] - removed
    require(kept == new[key] - added, "缩域差集不闭合")
    print("不外给限两法，原、现、共同极小组", old[key], new[key], kept,
          "仅原表极小、合读可补、仍阻", removed, possible, removed - possible,
          "仅合读极小、原可补、原已阻", added, impossible, added - impossible)
    return dict(kept=kept, lost=removed, fresh=added, freed=possible, blocked=impossible)


def _explain(reading, free, patient):
    """同时检验两种口径。只在这批极小输入上比较撤律，不能外推至它们的任意超集。"""
    tab = reading["table"]
    p, active = tab["program"], tab["profiles"]["joint"]["active"]
    laws, warm = p["laws"], reading["added"][0]
    inputs = free + patient
    indices = set(range(len(inputs)))
    def counts(ids):
        n = sum(i < len(free) for i in ids)
        return n, len(ids) - n

    # 不以求解器任选的一条路径计数。对每个实际拒绝式反查全部已触发的末步律。
    live, hits, errors = consequences(laws, active, inputs)
    require(set(errors) == indices and all(len(e) == 1 and e[0][0] == "denial"
            for e in errors.values()), "须另查同项正反或多重阻断")
    reasons = {e[0][1] for e in errors.values()}
    names = {11759: "汗下两选皆阻", 53679: "宜汗与禁汗", 53680: "可汗与禁汗",
             53687: "宜发汗与禁发汗", 53688: "可发汗与禁发汗",
             53692: "桂枝汤许可与禁给", 53698: "白虎汤建议与禁给"}
    require(reasons <= names.keys() and hits[warm] == live[48727] == indices
            and all(53140 in xs for xs in inputs),
            "拒绝类型或阳明温病依据变化")
    ends = {x for j in reasons for x in laws[j][0]}
    sources = defaultdict(list)
    for j in active:
        if laws[j][1] in ends and hits[j]:
            sources[laws[j][1]].append(j)
    routes, groups = defaultdict(set), defaultdict(set)
    for i, ((_, end),) in errors.items():
        steps = tuple(j for x in laws[end][0] for j in sources[x] if i in hits[j])
        require({laws[j][1] for j in steps} == set(laws[end][0]), ("末步有外给项", i, end, steps))
        # 同一前后件的不同出处仍保留各自的律号。不能由求解器选中的第一条断言该条不可少。
        gate = tuple(j for j in steps if 48727 in laws[j][0])
        require(len({(tuple(laws[j][0]), laws[j][1]) for j in gate}) == 1,
                ("温病触发不同的末步条件，须另比较", i, gate))
        groups[gate].add(i)
        routes[end, steps].add(i)

    # 阳明温病到温病为共同的一步。只撤后继正向律，保留真析取本身。
    # 对每组分别验最弱阻断（只留本路）与最强放行（只撤本路），由包含关系覆盖中间选法。
    def blocked(cut, cases=inputs):
        result = _replay(p, [j for j in active if j not in cut], cases, reading)
        return {row["input"] for row in result["bad"]}

    gates = {j for route in groups for j in route}
    require(not blocked({warm}), "温病接续未覆盖全部新增阻断")
    print("以下依次为全域、固定受诊者。保留中焦对应，单撤", warm, "全部恢复", counts(indices))
    for route, ids in sorted(groups.items()):
        require(blocked(set(route)) == indices - ids, ("合撤同效来源后仍阻", route))
        for gate in route:
            require(blocked(gates - {gate}) == ids, ("单留该路不能解释此组", gate))
        print("后继各自单留仍阻、整组撤去可补", route, counts(ids))
    sweat = {j for j in gates if laws[j][1] in (16561, 33957)}
    formula = hits[53692] | hits[53698]
    require(blocked(sweat) == formula, "方禁与汗禁未分开")
    print("撤温病汗禁", sorted(sweat), "仍阻的是桂枝汤与白虎汤", counts(formula))
    if 37047 in sweat:
        left = blocked({35980, 36068})
        print("仅撤35980和36068，另有37047仍禁发汗", counts(left - formula))
    remaining = {i for i in indices if LIMIT not in inputs[i]}
    require(remaining == indices - hits[11759] ==
            blocked(set(), [[x for x in xs if x != LIMIT] for xs in inputs]),
            "限取汗下两法与真析取依赖变化")
    print("撤去限取汗下两法的外加条件，恢复", counts(hits[11759]))
    # 比较同一行加受诊者前后是否仍为同一份最小输入，并核末步依据，不能只比计数。
    drop = reading["fixed"] | {reading["topic"]}
    paired = [{}, {}]
    for route, ids in routes.items():
        for i in ids & remaining:
            paired[int(i >= len(free))][frozenset(inputs[i]) - drop] = route
    require(paired[0] == paired[1] and tuple(map(len, paired)) == counts(remaining),
            "不外给限两法时两域的新增见证并非逐项对应")
    print("不外给限两法，两域的新增极小输入逐份同据，去重", len(paired[0]),
          "组，末步组合", len(set(paired[0].values())))

    # 〔36〕已有喘与经〔208〕转入喘分别试验。撤转用时保留〔208〕自身后件。
    linked = hits[24984] & hits[26852] & hits[53445]
    require(hits[24984] <= hits[11759] and all(3515 in inputs[i] for i in hits[24984] - linked)
            and blocked({24984}) == indices - hits[24984]
            and blocked({53445}) == indices - linked and blocked({26852}) == indices - linked,
            "〔208〕的喘与〔36〕的禁下另有依据")
    print("〔36〕禁下", counts(hits[24984]), "其中须〔208〕转喘", counts(linked),
          "直接给喘", counts(hits[24984] - linked))
    _repeated(free, patient, reading)

    cited = {j: [k for k, mask in laws[j][3].items() if mask & 4 and k in tab["citations"]]
             for j in {q for _, steps in routes for q in steps} | {26852}}
    require(all(cited.values()), "末步缺直接分项")
    quotes = _quotes({k for keys in cited.values() for k in keys} | {"WB02A.3@2"})
    print("接续试设", warm, "据 WB02A.3@2", quotes["WB02A.3@2"])
    print("〔208〕转喘", cited[26852], quotes[cited[26852][0]], "→ 53445")
    print("按拒绝式和全部直接依据合并，共", len(routes), "种。未见同一事实肯否并存。")
    for end, name in names.items():
        if end not in reasons:
            continue
        family = sorted((steps, counts(ids)) for (j, steps), ids in routes.items() if j == end)
        print(end, name, counts(hits[end]), "直接律组合", len(family), family)
        example = min(hits[end], key=lambda i: (len(inputs[i]), inputs[i]))
        print("设例", sorted(set(inputs[example]) - reading["fixed"]))
        for j in next(steps for (d, steps), ids in routes.items() if d == end and example in ids):
            print("  ", j, *cited[j], *dict.fromkeys(quotes[k] for k in cited[j]))
    return {end: counts(hits[end]) for end in names}


def boundary(g, reading):
    """重算并核原始反证、支持上界、整表撤项见证和固定受诊者后的完整覆盖。"""
    table = reading["table"]
    p = table["program"]
    common = _domains(g, reading)
    _cases(g, reading)
    current = _profile(table, p, "joint")
    require(current["topic"] == reading["topic"] and set(current["fixed"]) == reading["fixed"],
            "合读背景不同")
    summary = _verify_profile(table, p, "joint", current)
    print("合读外给域独立核验", summary, flush=True)
    prior = g["label_boundaries"]["profiles"]["joint"]
    require(prior["topic"] == current["topic"] and prior["fixed"] == current["fixed"],
            "比较时受诊者或共享量改变")
    require(LIMIT in common and all(LIMIT not in xs for xs in reading["required"]) and
            all(LIMIT not in g["program"]["inputs"][i] for i in reading["required_ids"]),
            "不外给限两法将改动规定列")
    old = _without_limit(g, prior, reading)
    new = _without_limit(table, current, reading)
    print("不外给限两法，共同外给项", len(common) - 1, "原、合读全部极小组与逐撤核验", old, new)
    result = {"summary": summary, "restricted": {"old": old, "new": new}}
    batches = []
    for patient in (False, True):
        label = "固定受诊者" if patient else "全域"
        key = "patient" if patient else "minimal"
        lost = dict(_entries(prior, patient, common))
        require(len(lost) == prior["summary"][key], "旧极小组重复或缺失")
        fresh = {xs: i for xs, i in _entries(current, patient, common) if lost.pop(xs, None) is None}
        kept = prior["summary"][key] - len(lost)
        require(kept + len(fresh) == summary[key], "极小组差集分解不符")
        print(label, "原、现、共同极小组", prior["summary"][key], summary[key], kept)
        freed = _compare(table, prior, lost, fresh, patient, reading, "仅原表极小")
        blocked = _compare(g, current, fresh, lost, patient, reading, "仅合读极小")
        result["restricted"][label] = _restricted_delta(old, new, key, lost, fresh, freed, blocked)
        batches.append(blocked)
        result[label] = dict(kept=kept, lost=len(lost), fresh=len(fresh),
                             freed=len(freed), blocked=len(blocked))
    del current
    result["delta"] = [
        {frozenset(xs) - reading["fixed"] - topic for xs in batch if LIMIT not in xs}
        for batch,topic in zip(batches, (set(), {reading["topic"]}))]
    result["endings"] = _explain(reading, *batches)
    return result


def _ordered_variants(g, a, b, terminal):
    from unified_reading_family import variant
    # 只问可补性。往模型补上四个末端项并清去其反面，不会改变其他约束。
    base = a["table"]["program"]
    keys = set(a["table"]["profiles"]["joint"]["active"])
    require(not terminal & a["shared"] and
            all(base["atoms"][x][0] not in ("time","before","formulation") for x in terminal),
            "不是可省末端")
    for opt in base["options"]:
        require(not terminal.intersection(abs(x) for x in
                [opt["trigger"], *(z for pair in opt["members"] for z in pair)] if x), "进入析取")

    def reduced(r, k):
        p = variant(g,r,k)
        require(p["atoms"] == base["atoms"] and p["options"] == base["options"], "词表变更")
        active = set(accepted(p["laws"],"joint"))
        require(active <= keys and len(p["laws"]) == len(base["laws"]), "越出范围")
        result = {}
        for j in active:
            xs,h = p["laws"][j][:2]
            require(-h not in terminal and not any(abs(x) in terminal for x in xs), "末端有后继")
            if h not in terminal:
                result[j] = xs,h
        return result

    def stronger(x,y):
        return all(j in x and x[j][1] == h and set(x[j][0]) <= set(xs) for j,(xs,h) in y.items())

    off, top, low = reduced(a,0), reduced(a,8), reduced(b,31)
    # 只比各表的律，无须求各表的全域。归温关闭时 0 最强，开启时 8 最强、限读31最弱。
    for r in (a,b):
        for mask in range(32):
            v = reduced(r,mask)
            require((stronger(top,v) and stronger(v,low)) if mask & 8 else stronger(off,v),
                    ("读法包含失效", mask))


def recover(g, a):
    """只对两份不外给限两法的新增差集，比较原范围和三处限读。"""
    from unified_reading_family import variant
    from unified_reading import scope
    b = scope(g,a)
    terminal = {a["indication"],a["general"],35713,71933}
    _ordered_variants(g,a,b,terminal)
    first, second = (boundary(g, r)["delta"] for r in (a,b))
    for person, (left,right) in enumerate(zip(first,second)):
        topic = {a["topic"]} if person else set()
        both = left & right
        pool = left | right
        probes = list(pool | {s-{x} for s in pool for x in s})
        tests = [sorted(s|topic|a["fixed"]) for s in probes]
        def bad(reading,mask):
            p = variant(g,reading,mask)
            active = list(accepted(p["laws"],"joint"))
            allowed = relevant(p["laws"],active)[0]
            require(all(s|topic <= allowed and not terminal.intersection(map(abs,s))
                        and legal(p["atoms"],s|topic) for s in probes), "输入越界")
            run = _replay(p,active,tests,reading)
            return {probes[z["input"]] for z in run["bad"]}
        off, top, low = bad(a,0), bad(a,8), bad(b,31)
        require(not off and low <= top, "端点不符")
        minimal = {s for s in pool if s in low and all(s-{x} not in top for x in s)}
        require(minimal <= both, "跨读法保留了只在单侧极小的一组")
        require((len(left),len(right),len(both),len(pool),len(minimal)) == (47,47,10,84,2 if person else 6), "新增组覆盖发生变化")
        print("固定受诊者",bool(person),"候选、限读、交、并",len(left),len(right),len(both),len(pool))
        print("归温关闭全可补，开启后两种适用范围始终受阻、始终极小",len(pool & low),len(minimal))
        for s in sorted(minimal,key=lambda x:(len(x),sorted(x))):
            print("各读始终极小",sorted(s))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    choice = parser.add_mutually_exclusive_group()
    choice.add_argument("--across", action="store_true", help="交叉比较不外给限两法的两份新增差集")
    choice.add_argument("--scope", action="store_true", help="限读两处温病汗禁和桂枝汤许可")
    args = parser.parse_args()
    original = joined(read_document()["global"])
    reading = build(original)
    if args.scope:
        from unified_reading import scope
        reading = scope(original, reading)
    if args.across:
        recover(original, reading)
    else:
        boundary(original, reading)
