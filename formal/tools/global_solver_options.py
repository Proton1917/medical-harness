"""有向规则上的真析取。每个候选保留原有语气，补入模型不代表原文断定了这一支。
cases 逐行给出输入号、在原闭包上补入的判断，以及每个已触发析取的选中成员。
"""
from collections import defaultdict
import io

from global_closure import accepted, consequences
from global_conflicts import relevant
from global_ledger import require
from global_math import BOOKS, CONFIGS
from global_replay import invoke


def _options(program, profile, active, book):
    mask = 1 << CONFIGS.index(profile)
    laws, atoms = program["laws"], program["atoms"]
    by_source = defaultdict(set)
    for j in active:
        for k, ids in laws[j][3].items():
            if ids & mask:
                by_source[k].add(j)
    any_of, each, blocks = {}, {}, {}
    for i, opt in enumerate(program["options"]):
        source, trigger, pairs = opt["source"], opt["trigger"], opt["members"]
        if not opt["mask"] & mask or book and not source.startswith(book):
            continue
        require(any(laws[j][1] == trigger for j in by_source[source]) and len(pairs) >= 2,
                ("析取没有生效触发律", source))
        operation = opt["operator"]
        if operation != "any":
            require(operation in ("not_any", "forbid_each"), operation)
            for a, block in pairs:
                require(block is None and (a < 0 if operation == "not_any" else
                        a > 0 and atoms[a][0] == "forbidden") and
                        any(laws[j][:2] == [[trigger], a] for j in by_source[source]),
                        ("否定或禁令未逐项作用", source))
            each[i] = opt
            continue
        j = opt["denial"]
        require(j in by_source["options/" + source] and not laws[j][1] and
                set(laws[j][0]) == {trigger, *(b for a, b in pairs)}, ("未保留全阻挡拒绝律", source))
        any_of[i] = opt
        for a, b in pairs:
            if atoms[a][0] in ("permitted", "advised"):
                correct = b > 0 and tuple(atoms[b]) == ("forbidden", *atoms[a][1:])
            else:
                correct = b == -a
            require(a > 0 and correct and blocks.setdefault(a, b) == b,
                    ("候选排除条件错接", source, a, b))
    return any_of, each, blocks


def _structure(program, active, choices, blocks):
    """全表检查保守扩张的充分条件。失败时不能继续沿用旧冲突覆盖结论。"""
    laws = program["laws"]
    external = relevant(laws, active)[0]
    inputs = external.union(a for inp in program["inputs"] for a in inp)
    require(not any(-a in blocks for a in inputs), "输入可含候选的反面")
    for opt in choices.values():
        require(opt["trigger"] not in blocks, ("候选会触发新析取", opt["source"]))
    require(all(b not in blocks and -a not in blocks for a, b in blocks.items()),
            "候选会阻挡另一候选")
    guards = []
    for j in active:
        need, head = laws[j][:2]
        require(-head not in blocks, ("规则可能给出候选反面", j))
        for a in need:
            if a in blocks:
                require(blocks[a] in need, ("新增候选可能改变后继规则", j))
                guards.append([j, a, blocks[a]])
    return sorted(inputs), guards


def _fan(laws, active):
    by_need = defaultdict(list)
    for j in active:
        for a in laws[j][0]:
            by_need[a].append(j)
    return by_need


def _add(laws, fan, old, extra):
    """把新增判断带回所有可能受影响的产生式，直到闭包或拒绝。"""
    model = set(old)
    todo = [extra]
    while todo:
        a = todo.pop()
        if not a or -a in model:
            return None
        if a not in model:
            model.add(a)
            for j in fan.get(a, ()):
                need, head = laws[j][:2]
                if head not in model and model.issuperset(need):
                    todo.append(head)
    return model


def search(laws, fan, choices, known):
    """从相容的有向闭包开始。允许已有成员作见证，不强制其他成员为假。"""
    for opt in choices.values():
        if opt["trigger"] not in known:
            continue
        available = [a for a, b in opt["members"] if b not in known and -a not in known]
        if any(a in known for a in available):
            continue
        for a in available:
            model = _add(laws, fan, known, a)
            if model is not None:
                result = search(laws, fan, choices, model)
                if result is not None:
                    return result
        return None
    return known


def _assignment(program, profile, book):
    active = list(accepted(program["laws"], profile, {book}))
    live, hits, errors = consequences(program["laws"], active, program["inputs"])
    models = [[] for _ in program["inputs"]]
    for a, xs in live.items():
        for i in xs:
            if i not in errors:
                models[i].append(a)
    branches = [j for j in active if program["laws"][j][2] not in ("integrity", "detail", "bridge")]
    return dict(active=active, model=models, bad=[dict(input=i) for i in errors],
                branches=len(branches), unreachable=[j for j in branches if not hits[j]-errors.keys()])


def _context(program, profile, assignment, book):
    active = assignment["active"]
    require(active == list(accepted(program["laws"], profile, {book} if book else None)),
            ("析取检查的生效表不符", profile, book))
    choices, each, blocks = _options(program, profile, active, book)
    domain, guards = _structure(program, active, choices, blocks)
    summary = dict(any=list(choices), each=list(each), candidates=len(blocks),
                   guards=guards, domain_size=len(domain), checked=len(active),
                   inputs=len(program["inputs"]), bad=[row["input"] for row in assignment["bad"]],
                   branches=assignment["branches"], unreachable=assignment["unreachable"],
                   theorem="MedicalHarness.Global.Solver.Options.conservative")
    return summary, choices, each, domain


def _build(program, profile, assignment, book=None):
    cert, choices, each, _ = _context(program, profile, assignment, book)
    laws = program["laws"]
    fan = _fan(laws, assignment["active"])
    trigger = {o["trigger"] for o in (*choices.values(), *each.values())}
    cases = []
    for i, base in enumerate(assignment["model"]):
        if trigger.isdisjoint(base):
            continue
        known = set(base)
        final = search(laws, fan, choices, known)
        require(final is not None, ("真析取无法一并满足", profile, book, i))
        witnesses = [[z, next(a for a, b in opt["members"] if a in final and b not in final)]
                     for z, opt in choices.items() if opt["trigger"] in final]
        cases.append([i, sorted(final - known), witnesses])
    cert.update(cases=cases, triggered=sum(len(x[2]) for x in cases),
                additions=sum(len(x[1]) for x in cases), new_conflicts=0)
    return cert


def build(program, profile, assignment):
    result = _build(program, profile, assignment)
    if profile == "joint":
        result["books"] = {k: _build(program, profile, _assignment(program, profile, k), k)
                           for k in BOOKS}
    return result


def _review(program, profile, assignment, cert, book=None):
    """不复用搜索。以证书的具体选择重建赋值，按列对每条有向约束回代。"""
    summary, choices, each, domain = _context(program, profile, assignment, book)
    require(all(cert[k] == v for k, v in summary.items()) and cert["new_conflicts"] == 0,
            ("真析取范围", profile, book))
    cases = {i: (delta, taken) for i, delta, taken in cert["cases"]}
    require(len(cases) == len(cert["cases"]), "重复病例")
    failed = set(cert["bad"])
    columns = defaultdict(set)
    changed = {}
    for i, base in enumerate(assignment["model"]):
        if i in failed:
            require(not base and i not in cases, "矛盾输入不能给出模型")
            continue
        delta, taken = cases.get(i, ([], []))
        model = set(base).union(delta)
        require(model.issuperset(program["inputs"][i]) and
                all(0 < abs(a) < len(program["atoms"]) and -a not in model for a in model),
                ("真析取模型丢失输入或正反同见", i))
        for a in model:
            columns[a].add(i)
        if i not in cases:
            continue
        chosen = dict(taken)
        require(len(chosen) == len(taken) and
                sorted(set(chosen.values()) - set(base)) == delta, ("补入非选中判断", i))
        require(set(chosen) == {z for z, o in choices.items() if o["trigger"] in model},
                ("补全漏掉触发的析取", i))
        for z, a in taken:
            require(a in model and any(a == v and b not in model for v, b in choices[z]["members"]),
                    ("选中项已被排除或未入模型", i, z))
        changed[i] = sorted(model)
    require(len(assignment["model"]) == len(program["inputs"]) and
            set(changed) == set(cases) == set().union(*(columns[o["trigger"]]
                    for o in (*choices.values(), *each.values()))), ("触发病例范围", book))
    for j in assignment["active"]:
        need, head = program["laws"][j][:2]
        require(need and set.intersection(*(columns[a] for a in need)) <= columns[head],
                ("真析取后规则回代失败", j))
    require(cert["triggered"] == sum(len(v) for _, v in cases.values()) and
            cert["additions"] == sum(len(v) for v, _ in cases.values()), "选择计数不符")
    return choices, domain, changed


def _scopes(program, profile, assignment, cert):
    yield assignment, _review(program, profile, assignment, cert)
    if profile == "joint":
        require(set(cert["books"]) == set(BOOKS), "有据分书缺项")
        for book in BOOKS:
            local = _assignment(program, profile, book)
            yield local, _review(program, profile, local, cert["books"][book], book)


def review(program, profile, assignment, cert):
    return sum(len(cases) for _, (_, _, cases) in _scopes(program, profile, assignment, cert))


def emit(g):
    p = g["program"]
    buffer = io.StringIO()

    def write(xs):
        buffer.write(" ".join(map(str, xs)) + "\n")

    write([len(CONFIGS) + len(BOOKS)])
    for name in CONFIGS:
        for assignment, (choices, domain, cases) in _scopes(
                p, name, g["profiles"][name], g["option_models"][name]):
            index = {j: i for i, j in enumerate(assignment["active"])}
            write([len(index), len(choices), len(cases)])
            for j in index:
                need, head = p["laws"][j][:2]
                write([head, *need])
            for opt in choices.values():
                write([opt["trigger"], index[opt["denial"]],
                       *(x for pair in opt["members"] for x in pair)])
            write(domain)
            for i, model in cases.items():
                write(p["inputs"][i])
                write(model)
    return buffer.getvalue()


def replay(g):
    print(invoke(["--run", "ReplayOptions.lean"], emit(g), len(CONFIGS) + len(BOOKS)), flush=True)


def controls():
    """候选局部未被排除仍可能触发后继冲突。另查互斥、正反同给与伪造补值。"""
    from controls import reject
    choices = {0: dict(trigger=1, members=[[2, -2], [3, -3]])}
    laws = [[[2], 4], [[4, 5], 0], [[3, 6], 0]]
    fan = _fan(laws, range(3))
    require(search(laws, fan, choices, {1, 5}) == {1, 3, 5}, "后继冲突未回溯")
    require(search(laws, fan, choices, {1, 5, 6}) is None, "逐支可选冒充联合见证")
    require(search(laws, fan, choices, {1, -2, 6}) is None, "成员与反面同时成立")
    require(search(laws, fan, choices, {1, 2, 3, 4}) == {1, 2, 3, 4}, "析取擅加排他")
    p = dict(atoms=[None, ["trigger"], ["actual", "a"], ["actual", "b"], ["given"]],
             laws=[[[4], 1, "direct", {"r": 15}], [[1, -2, -3], 0, "integrity", {"options/r": 15}]],
             inputs=[[4]], options=[dict(choices[0], source="r", mask=15, denial=1, operator="any")])
    a = dict(active=[0, 1], model=[[4, 1]], bad=[], branches=1, unreachable=[])
    cert = build(p, "adopted", a)
    require(review(p, "adopted", a, cert) == 1, "真析取见证")
    reject(lambda: review(p, "adopted", a, dict(cert, cases=[])), "漏析取病例")
    reject(lambda: review(p, "adopted", a, dict(cert, cases=[[0, [], [[0, 2]]]])), "空选中见证")
    reject(lambda: build(dict(p, inputs=[[4, -2]]), "adopted", a), "扩张条件失效")
    p["laws"].append([[2], 4, "direct", {"s": 15}])
    reject(lambda: build(p, "adopted", dict(a, active=[0, 1, 2])), "后继相接时套用保守扩张")
