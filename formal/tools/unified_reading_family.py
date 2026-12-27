"""候选读法的五项选择。固定受事与共同量，不按单诊更换开关。"""
from argparse import ArgumentParser
from collections import ChainMap, defaultdict
from itertools import combinations

from global_closure import accepted, consequences
from global_conflicts import legal, relevant
from global_ledger import require
from global_named import joined
from global_program import ordered_codes
from global_solver_trials import _audit, _solve
from lookup import read_document
from unified_reading import build
from unified_reading_models import _columns


def variant(g, reading, mask):
    """共同词表和序号固定。每项只取原表或候选已核过的前件、后件或对应。"""
    require(0 <= mask < 32, ("读法编号", mask))
    p = reading["table"]["program"]
    old = g["program"]["laws"]
    laws = list(p["laws"])
    for j in range(25168, 25172):
        body = (laws if mask & 1 else old)[j][0]
        head = (laws if mask & 2 else old)[j][1]
        laws[j] = [body, head, *old[j][2:]]
    if not mask & 4:
        laws[37041] = old[37041]
    for flag, j in zip((8, 16), reading["added"]):
        if not mask & flag:
            laws[j] = [*laws[j][:3], {key: 0 for key in laws[j][3]}]
    return dict(p, laws=laws)


# 统一在同一受诊者上试问。后三项不用任何其他书的同名病类。
# 每项问后件是否被强制。表实是另给的观察，全部读法保留同一词表。
def probes(reading):
    return [({3289}, 35713), ({3289, 33836, -721, reading["excess"]}, 34667),
            ({48724}, 33854), ({53140}, 48727), ({53140}, 71933)]


def one(g, reading, mask, lean=False):
    p = variant(g, reading, mask)
    laws = p["laws"]
    active = list(accepted(laws, "joint"))
    given, _, required, raw, personal, _, _, bridges = _columns(g, reading, laws, active)
    require(set(active) == set(g["profiles"]["joint"]["active"]) |
            {j for j, bit in zip(reading["added"], (8,16)) if mask & bit}, "启用范围")
    start = len(given)
    for facts, q in probes(reading):
        for extra in ((), (q,), (-q,)):
            given.append(list(ordered_codes(reading["fixed"] | {reading["topic"]} | facts | set(extra))))
    p = dict(p, inputs=given)
    plan = dict(_solve(p, active, given), active=active, inputs=given)
    _audit(p, active, plan)
    models = plan["model"]
    bad = {r["input"] for r in plan["bad"]}
    require(all({x for x in m if abs(x) in reading["shared"]} == reading["fixed"]
                for m in models if m), ("共同量",mask))
    require(len(required) == 10134 and not set(required.values()) & bad, ("规定列",mask))
    for xs in (raw, personal, bridges):
        for j, pos in xs.items():
            if j in bridges and j not in active:
                continue
            need, head = laws[j][:2]
            require(pos in bad or (set(need) <= set(models[pos]) and head in models[pos]),
                    ("分支不命中", mask, j))
    failed = sorted(j for j, pos in (raw | personal).items() if pos in bad)
    questions = []
    known, _, failed_tests = consequences(laws, active, given[start::3])
    require(not failed_tests, "试问所给资料相抵")
    for i, (_, q) in enumerate(probes(reading)):
        k = start + 3*i
        require(k not in bad and k+1 not in bad, ("问题本身无模型",mask,q))
        # 加入明否无解还不能排除未记，须另查原闭包中有该正向结论。
        if k+2 in bad:
            require(i in known[q], ("未在有向闭包中",mask,q))
        questions.append(int(k+2 in bad))
    if lean:
        from global_replay import emit
        from global_solver_options import _options, _structure
        from unified_reading_models import _run, _options_input
        choices, _, blocks = _options(p, "joint", active, None)
        domain, _ = _structure(p, active, choices, blocks)
        triggers = {o["trigger"] for o in choices.values()}
        triggered = [i for i,m in enumerate(models) if m and triggers.intersection(m)]
        _run("Replay.lean",emit([(p, plan, None)]))
        _run("ReplayOptions.lean",_options_input(p, plan, choices, domain, triggered))
    return failed, tuple(questions)


def smallest(rows):
    # 五个二值问题的全部子集。按列号输出全部最小解，另用叶子数核对自适应深度下界。
    for size in range(6):
        choices = [idx for idx in combinations(range(5), size)
                   if len({tuple(r[i] for i in idx) for r in rows}) == len(rows)]
        if choices:
            require(2**size >= len(rows) and 2**max(0, size-1) < len(rows), "未达二叉树下界")
            return choices
    raise ValueError("问题不能区分全部读法")


def family(g, reading, lean=False):
    answers, live = {}, {}
    for n in range(32):
        failed, a = one(g, reading, n, lean)
        expect = [27001]
        if not n & 3:
            expect.append(38735)
        if not n & 4:
            expect.append(46450)
        require(failed == expect and
                a == tuple(int(bool(n & (1 << i)) ^ (i < 3)) for i in range(5)), (n, failed, a))
        answers[n] = a
        if failed == [27001]:
            live[n] = a
        print(n, "只余下列受阻分支", failed, "五问", a, flush=True)
    require(len(live) == 12 and variant(g, reading, 31)["laws"] ==
            reading["table"]["program"]["laws"], "全开与候选合读不符")
    for label, table in (("全部读法", answers), ("保留非空分支", live)):
        indices = smallest(list(table.values()))
        print(label, len(table), "五问中的最少组（从一计）",
              [[j+1 for j in selection] for selection in indices])
    return answers, live


# 每行给一项本家可见前件、一个承接项、为本家另取的值及整表强制该项的路径。
# 保留其余有号位不取，尤其不把没有取承接项改作明否。
LOSSES = {
    "SW": (10163, 10171, [], [53446]),
    "LS": (879, 878, [], [566]),
    "NJ": (3330, -25157, [32903], [2142, 53416]),
    "SH": (34008, 721, [], [53451]),
    "JG": (34178, 33854, [], [28531]),
    "WB": (53130, 2445, [], [53313]),
    "BC": (50435, 50687, [65591, 71363], [36646]),
}


def counterexamples(g, reading, lean=False):
    """一份局部模型跨所有读法。另一份整表模型只锁定前件，严格区分部分输入与整行。"""
    from global_math import BOOKS
    from global_replay import emit, invoke
    from unified_projection import package, check_record, var
    require(LOSSES.keys() == BOOKS.keys(), "七书覆盖")
    fixed = set(reading["fixed"])
    zero = sorted(fixed)
    inputs = [zero] + [sorted(fixed | {x}) for x, _, _, _ in LOSSES.values()]
    for n in range(32):
        table = projected_table(g, reading, n)
        p = table["program"]
        active = table["profiles"]["joint"]["active"]
        given = set(relevant(p["laws"], active)[0])
        models = dict(_solve(p, active, inputs), inputs=inputs, active=active)
        require(not models["bad"] and all({x for x in m if abs(x) in reading["shared"]} == fixed
                                         for m in models["model"]), ("共同量或单项扩充有变", n))
        _audit(p, active, models)
        blocks = []
        for k, (book, (x, h, other, path)) in enumerate(LOSSES.items(), 1):
            v, ids, opts, clauses = package(table, "joint", book, True)
            base = {a for a in fixed if abs(a) in v}
            row = sorted(base | {x, *other})
            require({abs(a) for a in [*row,h]} <= v and h not in row and -h not in row
                    and x in given and not any(x in values for values in (base, models["model"][0])),
                    ("非可见或预设了反面", book, n))
            require(h in models["model"][k], ("只给本项的扩充有变", book, n))
            local = [sorted(base), row]
            for m in local:
                check_record(p["atoms"], clauses, set(map(var, m)))
                require(all(o["trigger"] not in m for o in opts), ("局部析取另需展开", book, n))
            # 即使把两条额外的吴氏解释放回本书，局部反模型也不触发它们。
            if book == "WB":
                require(53140 not in row and 53140 not in base, "吴氏分类见证改变")
            forced = {x}
            for j in path:
                body, conclusion = p["laws"][j][:2]
                require(j in active and set(body) <= forced and conclusion and
                        p["laws"][j] == g["program"]["laws"][j], ("强制路径", n, book, j))
                forced.add(conclusion)
            require(h in forced, ("未强制", n, book))
            if n == 0:
                print(book, "本家取值", row, "只给", x, "全表必增", h, "经律", path)
            blocks.append((dict(p, inputs=local),
                           dict(active=ids, model=local, bad=[]), None))
        # 由前件及承接项的相反号检验强制路径。另在上面直接检验正推，以覆盖未取的情形。
        cores = [([x,-h], path) for x,h,_,path in LOSSES.values()]
        blocks.append((dict(p, inputs=inputs), models, dict(cores=cores)))
        if lean:
            print(invoke(["--run","Replay.lean"],emit(blocks),len(blocks)), flush=True)
    print("32种读法各七书均有完整局部解释不能扩充。七项分别只给前件均可扩充。")



def external_partition(g, reading):
    """给出全域上界的去项证书和下界的四组试例。传入同一次 build(g) 的合读。"""
    t = reading["table"]
    p = t["program"]
    old = relevant(g["program"]["laws"], g["profiles"]["joint"]["active"])[0]
    external = relevant(p["laws"], t["profiles"]["joint"]["active"])[0]
    topic, fixed, shared = reading["topic"], reading["fixed"], reading["shared"]
    excess = reading["excess"]
    common = old & external
    domain = external - {excess}
    _, middle = reading["added"]
    sinks = {reading["indication"], reading["general"], 35713, p["laws"][middle][1]}
    hidden = sinks | {excess}
    options = {abs(x) for opt in p["options"] if opt["operator"]=="any" and opt["mask"]&4
               for x in [opt["trigger"], *(v for pair in opt["members"] for v in pair)]}
    require(not hidden & (set(map(abs, domain)) | shared | options) and
            all(p["atoms"][a][0] not in ("time","before","formulation") for a in hidden),
            "不可消去外给、共享、析取或结构所需判断")
    require(excess in external and excess not in old and -excess not in external, "表实的外给范围")
    print("共同、受事已分，原域",len(common),len(domain),"另准表实",len(common)+1,len(domain)+1)
    require(topic in common and -topic not in external,"受诊者不在共同域")
    print("固定受诊者后可另给的项数各减一。四种末端项",sorted(sinks),"表实",excess,flush=True)
    extra={33836,-721,excess}
    dry={topic,3289,36411}
    tests=[dry,{48724,35505,63806},{3191,53140},dry|extra]
    questions=[*tests,*(s|{topic} for s in tests)]
    removed=[(i,x) for i,s in enumerate(questions) for x in sorted(s-({topic} if i>=4 else set()))]
    probes=[*questions,*(questions[i]-{x} for i,x in removed),{topic,3289},{53140}]
    require(all(s<=common|{excess} and legal(p["atoms"],s) for s in probes),"试给越界")
    inputs=[sorted(s|fixed) for s in probes]
    canonical=variant(g,reading,0)["laws"]
    qualified=variant(g,reading,1)["laws"]
    classes=defaultdict(list)
    certificates={}
    for mask in range(32):
        program = variant(g,reading,mask)
        laws = program["laws"]
        active = list(accepted(laws,"joint"))
        require(program["atoms"]==p["atoms"] and program["options"]==p["options"] and
                relevant(laws,active)[0]-{excess}==domain, ("共用语义或原外给域变化",mask))
        # 从约简模型先撤四种末端判断的明否，再置其正项。未另给表实时可去掉表实，
        # 它没有产生式，且只以肯定前件出现。允许直接给表实时保留所有相应三限律。
        # 末端项不作前件，无明否产生式，不动析取和时间等约束。反向只须忘去它们。
        keep,conditional=[],[]
        for j in active:
            b,h=laws[j][:2]
            require(h!=excess and -h not in hidden and
                    all(abs(x) not in sinks and x!=-excess for x in b), ("隐藏项非末端",j,b,h))
            if h in sinks:
                continue
            if excess in b:
                require(laws[j][:2]==qualified[j][:2],("三限律不符",mask,j))
                conditional.append(j)
                continue
            require(laws[j][:2]==canonical[j][:2], ("保留律不能按编号比较",mask,j))
            keep.append(j)
        run = _solve(program,active,inputs)
        _audit(program,active,dict(run,inputs=inputs))
        models=run["model"]
        require(all({x for x in m if abs(x) in shared}==fixed and legal(p["atoms"],set(m))
                    for m in models if m), ("同参见证改变",mask))
        signature=tuple(bool(m) for m in models[:4])
        require(signature==tuple(bool(m) for m in models[4:8])==
                (bool(mask&3),bool(mask&4),not bool(mask&8),bool(mask&2)),
                ("区分失败",mask,run["bad"]))
        for k,(i,x) in enumerate(removed,8):
            # 不设三限且仍给最终许可时，撤一项附加条件仍包含原有三项禁组。
            require(bool(models[k])!=(i%4==3 and x in extra and not mask&3),
                    ("逐撤不符",mask,i,x,sorted(probes[k]),bool(models[k])))
        require((35713 in models[-2])== (not mask&1) and
                (p["laws"][middle][1] in models[-1])==bool(mask&16), "兼容相同仍须保留的结论")
        for n,kept in ((3,(keep,[])),(4,(keep,conditional))):
            key=signature[:n]
            require(certificates.setdefault(key,kept)==kept, ("同类约简条件变化",mask))
            classes[key].append(mask)
        if mask in (1,8):
            print("例",mask,[(sorted(questions[b["input"]]),b["derivation"],b["reason"])
                           for b in run["bad"] if b["input"]<4],flush=True)
    result=dict(common=len(common),domain=len(domain))
    for n,label in ((3,"原域"),(4,"另准表实")):
        data={''.join(str(int(x)) for x in key):masks for key,masks in classes.items() if len(key)==n}
        require(len(data)==(8 if n==3 else 12) and 2**(n-1)<len(data)<=2**n, "未达到二值问题下界")
        print(label,"全部和固定受诊者的可补性类均为",len(data),"最少二值问题",n)
        print(data)
        result[label]=data
    return result


def projected_table(g, reading, mask):
    """只换程序与生效律。其余共享量仍由同一份已经核实的背景给出。"""
    p = variant(g, reading, mask)
    active = list(accepted(p["laws"], "joint"))
    profiles = g["profiles"]
    return ChainMap({"program":p, "profiles":ChainMap(
        {"joint":ChainMap({"active":active}, profiles["joint"])}, profiles)}, g)


def reassigned(n, result):
    """在固定旧词表上，按另证的本家释义计算剩余代价。只试章中列明的方向。"""
    costs = {}
    for book, row in result["books"].items():
        x, h, _, _ = LOSSES[book]
        moved = [([x], [h])] if book in ("LS", "NJ", "SH", "WB") else []
        if book == "WB":
            moved.extend(([53140], [a]) for i, a in ((8, 48727), (16, 71933)) if n & i)
        clauses = [(a, b) for a, b in row["clauses"]]
        require(all(clauses.count(r) == 1 for r in moved), (n, book, "短表中没有要移入的项"))
        rest = [(a, b) for a, b in clauses if (a, b) not in moved]
        costs[book] = len(rest), sum(len(a) + len(b) for a, b in rest)
    total = tuple(map(sum, zip(*costs.values())))
    expected = (98,299) if n & 1 else (100,306) if n & 2 else (103,313)
    require(total == expected and {x for x, (count, _) in costs.items() if count == 0} == {"NJ"},
            (n, "移入原义后的最小代价", costs))
    return total


def projection_family(g, reading, detail=False):
    """每个问题的本书词表随读法按原分书选择器重取。逐书给出精确下界及可达上界。"""
    from global_math import BOOKS
    from unified_reading_projections import _batch
    groups = defaultdict(list)
    unchanged, results = {}, {}
    for n in range(32):
        table = projected_table(g, reading, n)
        result = _batch(table, f"reading{n}", tuple(BOOKS), reading["fixed"], reading["shared"], False)
        results[n] = result
        vector = []
        for book, record in result["books"].items():
            print(record["lean"])
            require(record["minimum"] > 0, (n, book, "须重查该书是否全部可扩"))
            vector.append((record["minimum"], record["literals"]))
            clauses = {tuple(map(tuple, c)) for c in record["clauses"]}
            if book in unchanged:
                unchanged[book].intersection_update(clauses)
            else:
                unchanged[book] = clauses
        print("本家补入四项及相应吴氏两项后", reassigned(n, result))
        groups[tuple(vector)].append(n)
        print("读法", n, "七书合计", result["minimum"], result["literals"], flush=True)
        if detail:
            import json
            print(json.dumps(result, ensure_ascii=False, separators=(",", ":")), flush=True)
    print("各表选定最短表示中重复出现的子句数（不据此判定必要性）",
          {b:len(rows) for b, rows in unchanged.items()})
    for vector, masks in sorted(groups.items()):
        print("读法", masks, "逐书最少句数与文字数", vector, "合计", tuple(map(sum,zip(*vector))))
    from unified_question_keys import questions
    for patient in (False, True):
        print("固定受诊者及本家解释" if patient else "未预给受诊者")
        questions(g, reading, results, patient=patient, detail=detail)
    from unified_supplement_maxima import maxima
    maxima(g, reading, results, detail=detail)
    from unified_adaptive import adaptive
    adaptive(g,reading,results,detail=detail)
    return dict(groups)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="逐表重放全部模型、反证和真析取")
    scope = parser.add_mutually_exclusive_group()
    scope.add_argument("--witnesses", action="store_true", help="七书各用同一份反模型排除32种读法下的完整恢复")
    scope.add_argument("--projections", action="store_true", help="逐书重放32种读法的消元和最短表示")
    parser.add_argument("--detail", action="store_true", help="逐一显示最短附加表")
    scope.add_argument("--external", action="store_true", help="比较只问可补性的最少试例和全域上界")
    args = parser.parse_args()
    if args.external and args.lean:
        parser.error("--external 逐律核对去项前提。--lean 用于完整分支和五问。")
    original = joined(read_document()["global"])
    reading = build(original)
    if args.witnesses:
        counterexamples(original, reading, args.lean)
    elif args.projections:
        projection_family(original, reading, args.detail)
    elif args.external:
        external_partition(original, reading)
    else:
        family(original, reading, args.lean)
