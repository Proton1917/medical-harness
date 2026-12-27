"""判定一份分书解释能否原样扩充。按每本书的可见带号键或肯否合读的原子计价。"""
from collections import defaultdict

from global_conflicts import legal, relevant
from global_ledger import require
from global_math import BOOKS
from unified_reading_family import LOSSES, projected_table
from unified_projection import Complete, atom, check_record, package, satisfied, var


def clause(row):
    body, head = row
    return frozenset([-var(x) for x in body] + [var(x) for x in head])


def positions(rows):
    return {abs(x) for c in rows for x in c}


def counts(keys, external):
    """每个键单读、正反合问、已有全部可外给读数后剩下的单读与合问。"""
    missing = keys - external
    return len(keys), len(set(map(abs, keys))), len(missing), len(set(map(abs, missing)))


def fresh_choices(local, rows):
    """从新增单后件出发，放宽其余前件，给出所有可能新触发的真析取上界。"""
    require(all(sum(x > 0 for x in c) <= 1 for c in rows), "附加表另有真析取")
    seen = {x for c in rows for x in c if x > 0}
    reach = defaultdict(set)
    alternatives = {}
    for c in local:
        heads = {x for x in c if x > 0}
        for x in c:
            if x < 0:
                reach[-x].update(heads)
        if len(heads) > 1:
            trigger, = (-x for x in c if x < 0)
            alternatives[c] = trigger
    todo = list(seen)
    while todo:
        for y in reach.get(todo.pop(), ()):
            if y not in seen:
                seen.add(y)
                todo.append(y)
    return {atom(t) for c, t in alternatives.items() if t in seen}


def supplements(table, b, rows, record, *, patient=False):
    """record 含本家全部已取有号项。返回保持这些项的全部包含极小补集。空列表表示不能只添不撤。"""
    scope, home, delta = local_inputs(b, table, rows, patient)
    atoms = table["program"]["atoms"]
    require(all(abs(x) in scope for x in record), "输入超出本书")
    start = set(map(var, record))
    check_record(atoms, home, start)
    all_rows = home | delta
    multi = [c for c in all_rows if sum(x > 0 for x in c) > 1]
    solver = Complete(atoms, all_rows - set(multi))
    answers = set()

    def visit(given):
        current = solver.solve(given)
        if current is None:
            return
        missing = next((c for c in multi if not satisfied(c, current)), None)
        if missing is not None:
            for x in missing:
                if x > 0:
                    visit(current | {x})
        else:
            check_record(atoms, all_rows, current)
            answers.add(frozenset(map(atom, current - start)))

    visit(start)
    return sorted((sorted(a) for a in answers if not any(t < a for t in answers)), key=lambda a: (len(a), a))


def pair_solver(main, sides):
    # 让局部的一条子句在同键取或不取时都成立，恰须删去该文字后有别的文字满足。
    # 所有不含这项的局部约束在 main 中已检查。只重建增量索引。
    from collections import ChainMap
    extra = Complete(main.atoms, sides)
    solver = Complete(main.atoms, ())
    solver.start = main.start + extra.start
    solver.fan = ChainMap({x: links + main.fan.get(x, []) for x, links in extra.fan.items()}, main.fan)
    return solver


def separate(solver, tables, v, outside):
    """一份全词表赋值和只差 v 的另一份。前者可扩，后者须在每一张指定表上违反一行。"""
    def search(take, ban, todo):
        if take & ban:
            return None
        model = solver.solve(sorted(take), ban)
        if model is None:
            return None
        other = model ^ {v}
        if not legal(solver.atoms, {atom(x) for x in other}):
            return None
        pending = [rows for rows in todo if all(satisfied(c, other) for c in rows)]
        if not pending:
            return model, other
        # 选一份尚未证实失败的表，分别试使其中一行在切换 v 后失败。
        rows = min(pending, key=len)
        for c in sorted(rows, key=lambda r: (len(r), sorted(r))):
            a = {-x for x in c if x < 0 and -x != v}
            b = {x for x in c if x > 0 and x != v}
            (a if v in c else b).add(v)
            ok = search(take | a, ban | b, [group for group in todo if group != rows])
            if ok is not None:
                return ok
        return None
    return search(set(), outside, tables)


def questions_for_book(b, atoms, home, scopes, extra, detail=False):
    """所有读法同号同义才共用见证。观测是对本书有号位的取值，不是给患者追加所见。"""
    all_rows = home | frozenset().union(*extra.values())
    solver = Complete(atoms, all_rows)
    menus = {i: positions(cs) for i, cs in extra.items()}
    common = set.intersection(*menus.values())
    union = set.union(*menus.values())
    outside = {var(a) for k in set.union(*scopes.values()) - set.intersection(*scopes.values())
               for a in (k, -k)}
    touched = defaultdict(set)
    for c in home:
        for x in c:
            if abs(x) in union:
                require(-x not in c, ("局部子句含两种相反文字", b))
                touched[abs(x)].add(c - {x})

    pairs, restricted = {}, set()
    for v in sorted(union):
        # 已在主表中满足的其它行，切换这个键不会改变。
        tests = {frozenset(c for c in cs if v in c or -v in c)
                 for i, cs in extra.items() if v in menus[i]}
        dual = pair_solver(solver, touched[v])
        witness = separate(dual, tests, v, outside)
        if witness is None:
            witness = separate(dual, tests, v, set())
            restricted.add(atom(v))
        require(witness is not None, ("未取得逐键见证", b, atom(v)))
        yes, no = witness
        # 全词表上合验各局部约束，取回各自签名。逐表核对坏行是否恰在用到 v 时失败。
        check_record(atoms, all_rows, yes)
        check_record(atoms, home, no)
        require(yes ^ no == {v} and
                all((v in menus[i]) == any(not satisfied(c, no) for c in cs)
                    for i, cs in extra.items()), ("逐读法见证不合", b, atom(v)))
        pairs[atom(v)] = sorted(map(atom, yes))
        if detail:
            print(b, "切换", atom(v), "可扩行", pairs[atom(v)],
                  "可见域不同处取有", sorted(map(atom, yes & outside)),
                  "切换后不可扩的读法", sorted(i for i, menu in menus.items() if v in menu))
    return dict(keys={i: set(map(atom, m)) for i, m in menus.items()},
                common=set(map(atom, common)), union=set(map(atom, union)), pairs=pairs,
                restricted=restricted)


def local_inputs(b, table, rows, patient):
    """四项本家释义及启用的吴氏对应移回后，再把受诊者设为固定。"""
    scope, _, _, tags = package(table, "joint", b, True)
    local = set(tags)
    require(all(abs(x)//2 in scope for row in rows for x in row), ("问及本书以外位置", b))
    if not patient:
        return scope, local, rows
    moved = set()
    if b in ("LS", "NJ", "SH", "WB"):
        a, h, *_ = LOSSES[b]
        moved.add(clause([[a], [h]]))
    if b == "WB":
        moved.update(clause([[53140], [y]]) for y in (48727, 71933) if clause([[53140], [y]]) in rows)
    require(moved <= rows and 2503 in scope, ("移入背景条件失败", b))
    p = var(2503)
    local.update(moved | {frozenset({p}), frozenset({-var(-2503)})})
    # 仅删掉固定身份已满足的子句、恒假的否定身份文字及缩短后已有的同一句。
    def shrink(group):
        return frozenset(c - {-p} for c in group if p not in c)
    short = shrink(rows - moved) - shrink(local)
    return scope, local, short


def source_projection(t, full, b):
    """没有旧表的载入结果时，只重算 G4 七书的投影。"""
    from unified_elimination import reduce_rows, tighten
    from unified_projection import eliminate
    v, _, _, tags = package(t, "joint", b, True)
    proj, undo, _ = eliminate(full, v)
    del undo
    home = set(tags)
    require(home <= proj, ("原表投影缺本书律", b))
    kept, omitted, _ = reduce_rows(t["program"]["atoms"], proj, home)
    rows, _, _ = tighten(t["program"]["atoms"], home, kept, omitted)
    return frozenset(c for c, _ in rows)


def questions(g, reading, results, *, patient=False, detail=False):
    """results[n] 为第 n 个读法的 _batch 返回值。可用 results[-1] 传入 G4 的同参结果。"""
    require(set(range(32)) <= results.keys(), "需要 32 份已核投影")
    tables = {n: projected_table(g, reading, n) for n in range(32)}
    tables[-1] = g
    external = {n: relevant(t["program"]["laws"], t["profiles"]["joint"]["active"])[0]
                for n,t in tables.items()}
    base = package(g, "joint", None, True)[3] if -1 not in results else None
    atoms = tables[31]["program"]["atoms"]
    declared = {}
    for b in BOOKS:
        home, scopes, extra = set(), {}, {}
        for n, table in tables.items():
            if n == -1 and base is not None:
                rows = source_projection(g, base, b)
            else:
                item = results[n]["books"][b]
                rows = frozenset(map(clause, item["clauses"]))
                require(len(rows) == item["minimum"] and sum(map(len, rows)) == item["literals"],
                        ("附加表计数不符", b, n))
            v,h,q = local_inputs(b, table, rows, patient)
            scopes[n] = v
            home.update(h)
            extra[n] = q
        require(all(atoms[x] == g["program"]["atoms"][x] for x in scopes[-1]), ("原词号漂移", b))
        part = questions_for_book(b, atoms, home, scopes, extra, detail)
        require(len({frozenset(e & part["union"]) for e in external.values()}) == 1,
                ("外给资格改变", b))
        part["possible_new_choices"] = fresh_choices(home, frozenset().union(*extra.values()))
        if patient:
            require(not part["possible_new_choices"], ("新增补项可能触发真析取", b))
        declared[b] = part
        print(b, "G4、合读31、各表共同、统一菜单",
              *(counts(s, external[31]) for s in (part["keys"][-1], part["keys"][31],
                                                  part["common"], part["union"])),
              "须按词表取回的见证", sorted(part["restricted"]),
              "潜在新析取触发", sorted(part["possible_new_choices"]), flush=True)
    if patient:
        examples = [
            ("WB", {1469, 2503, 24128}, [[37037, 38162]]),
            ("LS", {1469, 2503, 24127, 24128, 27305, 27306, 29854}, []),
        ]
    else:
        examples = [
            ("JG", {33957, 34120, 34988, 36412, 41039},
             [[2503, 41038, 41040, 41041, 41043], [2503, 41038, 41040, 41042, 41043]]),
        ]
    for b, row, expected in examples:
        t = tables[31]
        scope = package(t, "joint", b, True)[0]
        record = row | {x for x in reading["fixed"] if abs(x) in scope}
        cs = frozenset(map(clause, results[31]["books"][b]["clauses"]))
        answer = supplements(t, b, cs, record, patient=patient)
        require(answer == expected, ("补集不合", b, answer))
        print(b, "除固定项外给", sorted(row), "极小补集", answer)

    def summed(key):
        groups = [counts(key(b), external[31]) for b in BOOKS]
        return tuple(map(sum, zip(*groups)))

    stable = summed(lambda b: declared[b]["common"])
    menu = summed(lambda b: declared[b]["union"])
    by_type = defaultdict(list)
    for n in tables:
        by_type[summed(lambda b: declared[b]["keys"][n])].append(n)
    print("依次为带号键、合读原子，已知全部外给读数后另查带号键、合读原子")
    expected = ((170,169,57,57),(173,172,58,58)) if patient else ((195,194,60,60),(202,201,62,62))
    require((stable,menu)==expected, ("判扩充的最小查询集合改变", patient))
    require(sum(-1 in ns for ns in by_type.values())==1 and sum(31 in ns for ns in by_type.values())==1,
            "原表或候选缺少查询上界")
    print("各表都必要", stable, "统一预选", menu, "各读法最少项", dict(by_type))
    return dict(books=declared, joint=stable, menu=menu, readings=dict(by_type))
