"""有来源的有限布尔约束。每组为 id、sources、clauses 及可省的 optional。
文字 -p 表示 p 为假。子句内析取，组内及组间合取。空子句是假，空表是真。
同一规则的多处引文归在 sources，选择变量控制整条规则。见证的补值仅表示可能。
"""
from collections import defaultdict
from itertools import combinations


def _require(test):
    if not test:
        raise ValueError("证书或约束格式不符")


def _atom(literal):
    _require(isinstance(literal, str))
    name = literal.removeprefix("-")
    _require(name and not name.startswith("-"))
    return name


def opposite(literal):
    name = _atom(literal)
    return "-" + name if literal == name else name


def implies(premises, conclusion):
    """有符号前件的合取蕴含一个有符号结论。"""
    return [opposite(p) for p in premises] + [conclusion]


def exactly_one(literals):
    """有限候选恰选一项。"""
    xs = list(literals)
    return [xs] + [[opposite(a), opposite(b)] for a, b in combinations(xs, 2)]


def _options(groups):
    _require(isinstance(groups, (list, tuple)))
    seen, options = set(), []
    for g in groups:
        key = g["id"]
        _require(isinstance(key, str) and key and key not in seen)
        seen.add(key)
        _require(isinstance(g["sources"], list) and g["sources"] and
                 all(isinstance(s, str) and s for s in g["sources"]))
        _require(isinstance(g["clauses"], list) and
                 all(isinstance(c, list) for c in g["clauses"]))
        _require(isinstance(g.get("optional", False), bool))
        if g.get("optional"):
            options.append(key)
    return options


def _instance(groups, enabled, assumptions):
    options = _options(groups)
    if enabled is not None:
        _require(isinstance(enabled, (list, tuple, set, frozenset)))
        active = set(enabled)
        _require(active.issubset(options))
        options = [x for x in options if x in active]
    _require(isinstance(assumptions, (list, tuple)))
    names = {_atom(l) for g in groups for c in g["clauses"] for l in c}
    names.update(_atom(l) for l in assumptions)
    clauses = [c for g in groups if not g.get("optional") or g["id"] in options
               for c in g["clauses"]]
    return options, sorted(names), clauses + [[l] for l in assumptions]


def _propagate(rows, assignment):
    """单子句传播直到冲突、全表满足或必须分支。"""
    reasons = []
    while True:
        branch = None
        start = len(reasons)
        residual = []
        for idx, clause in rows:
            pending = []
            for name, sign in clause:
                if name not in assignment:
                    pending.append((name, sign))
                elif assignment[name] == sign:
                    break
            else:
                if not pending:
                    return reasons, None, ([idx], {x for x, _ in clause})
                if len(pending) == 1:
                    key, val = pending[0]
                    assignment[key] = val
                    reasons.append((key, val, idx, clause))
                else:
                    residual.append((idx, clause))
                    if branch is None or len(pending) < len(branch):
                        branch = pending
        if branch is None:
            return reasons, None, None
        if start == len(reasons):
            return reasons, branch[0][0], None
        rows = residual


def _search(rows):
    """显式栈记录分支，逆序只展开通向冲突的传播理由。
    反证叶 [i] 指当前表第 i 项。分支 [p, 假支, 真支] 不依赖搜索顺序。
    """
    assignment, stack = {}, []
    while True:
        reasons, key, conflict = _propagate(rows, assignment)
        if key is not None:
            stack.append((reasons, key, None))
            assignment[key] = False
            continue
        if conflict is None:
            return assignment, None
        proof, used = conflict
        while True:
            for k, val, idx, clause in reversed(reasons):
                del assignment[k]
                if k in used:
                    proof = [k, [idx], proof] if val else [k, proof, [idx]]
                    used.update(x for x, _ in clause)
                    used.remove(k)
            if not stack:
                return proof, used
            reasons, key, low = stack.pop()
            del assignment[key]
            if key not in used:
                continue
            if low is None:
                stack.append((reasons, key, (proof, used)))
                assignment[key] = True
                break
            proof = [key, low[0], proof]
            used.update(low[1])
            used.remove(key)


def solve(groups, enabled=None, assumptions=()):
    """默认连可选组一起检验。只验固定背景用 enabled=[]。"""
    active, names, clauses = _instance(groups, enabled, assumptions)
    rows = [(i, list(dict.fromkeys((_atom(l), not l.startswith("-")) for l in c)))
            for i, c in enumerate(clauses)]
    result, deps = _search(rows)
    cert = {"enabled": active, "assumptions": list(assumptions),
            "status": "sat" if deps is None else "unsat",
            "model": None, "proof": None, "checked": []}
    if deps is None:
        model = {name: result.get(name, False) for name in names}
        cert.update(model=model, checked=[
            any(model[_atom(l)] == (l == _atom(l)) for l in c) for c in clauses])
    else:
        cert["proof"] = result
    _require(verify(groups, cert, active, assumptions))
    return cert


def _replay(clauses, tree, names):
    path, pending = set(), [(tree, None)]
    while pending:
        node, literal = pending.pop()
        if node is None:
            path.remove(literal)
            continue
        if literal is not None:
            path.add(literal)
            pending.append((None, literal))
        _require(type(node) is list)
        if len(node) == 1:
            idx, = node
            _require(type(idx) is int and 0 <= idx < len(clauses))
            _require(all(opposite(l) in path for l in clauses[idx]))
        else:
            key, low, high = node
            _require(type(low) is list and type(high) is list)
            _require(key in names and key not in path and "-" + key not in path)
            pending.extend([(high, key), (low, "-" + key)])


def verify(groups, cert, enabled=None, assumptions=()):
    """从给定源记录与目标选择重算。检验指定分支时显式传 enabled 和 assumptions。"""
    try:
        active, names, clauses = _instance(groups, enabled, assumptions)
        _require(cert["enabled"] == active and cert["assumptions"] == list(assumptions))
        if cert["status"] == "sat":
            model = cert["model"]
            _require(cert["proof"] is None and sorted(model) == names)
            _require(all(type(value) is bool for value in model.values()))
            _require(len(cert["checked"]) == len(clauses))
            truth = {k if v else "-" + k for k, v in model.items()}
            _require(all(ok is True and truth.intersection(c)
                         for c, ok in zip(clauses, cert["checked"])))
        else:
            _require(cert["status"] == "unsat" and cert["model"] is None
                     and cert["checked"] == [])
            _replay(clauses, cert["proof"], set(names))
        return True
    except (KeyError, TypeError, ValueError, AttributeError, RecursionError):
        return False


def query(groups, literal, enabled=None, assumptions=()):
    """先验前提，再分别加入所问文字及其反面。"""
    base = solve(groups, enabled, assumptions)
    if base["status"] == "unsat":
        return {"status": "前提矛盾", "base": base}
    pos = solve(groups, enabled, [*assumptions, literal])
    neg = solve(groups, enabled, [*assumptions, opposite(literal)])
    status = {("sat", "unsat"): "已证明", ("unsat", "sat"): "已反驳",
              ("sat", "sat"): "前提不足"}[pos["status"], neg["status"]]
    return {"status": status, "base": base, "positive": pos, "negative": neg}


def closure(groups, enabled=None, seeds=()):
    """只对确定 Horn 子句做正向闭包。其他子句仍由 solve 联合检验。"""
    active, _, _ = _instance(groups, enabled, seeds)
    known = {s for s in seeds if not s.startswith("-")}
    trace, rules = [], []
    for g in groups:
        if g.get("optional") and g["id"] not in active:
            continue
        for i, c in enumerate(g["clauses"]):
            heads = {l for l in c if not l.startswith("-")}
            if len(heads) == 1:
                rules.append((heads.pop(), [l[1:] for l in c if l.startswith("-")],
                              g["id"], i))
    while True:
        before = len(known)
        for target, need, group, idx in rules:
            if target not in known and known.issuperset(need):
                known.add(target)
                trace.append({"atom": target, "requires": need, "group": group, "index": idx})
        if len(known) == before:
            return {"atoms": sorted(known), "trace": trace}


def dependencies(groups):
    """变量和可选开关的二部图。固定组各子句恒启用，可分居不同分量。"""
    _options(groups)
    incidence, by_key = defaultdict(list), {}
    for g in groups:
        key = g["id"]
        for i, c in enumerate(g["clauses"]):
            nodes = {("atom", _atom(l)) for l in c}
            if g.get("optional"):
                nodes.add(("switch", key))
            by_key[key, i] = nodes
            for node in nodes:
                incidence[node].append((key, i))
    components, seen = [], set()
    for pair in by_key:
        if pair in seen:
            continue
        pending, nodes, pairs = [pair], set(), []
        while pending:
            current = pending.pop()
            if current in seen:
                continue
            seen.add(current)
            pairs.append(list(current))
            for node in sorted(by_key[current] - nodes):
                nodes.add(node)
                pending.extend(incidence[node])
        components.append({"clauses": sorted(pairs),
                           "atoms": sorted(x for k, x in nodes if k == "atom"),
                           "options": sorted(x for k, x in nodes if k == "switch")})
    components.extend({"clauses": [], "atoms": [], "options": [g["id"]]}
                      for g in groups if g.get("optional") and not g["clauses"])
    return components


def _fragment(groups, component):
    indices = defaultdict(list)
    for key, i in component["clauses"]:
        indices[key].append(i)
    return [dict(g, clauses=[g["clauses"][i] for i in indices[g["id"]]])
            for g in groups if g["id"] in indices or g["id"] in component["options"]]


def _partition(groups, component, conflicts):
    """二分开关。叶子只需给出下界冲突或上界相容的一侧证明。"""
    local = _fragment(groups, component)
    keys = set(component["options"])
    minima, maxima = [], []

    def descend(lo, hi):
        width = 1 << len(hi - lo)
        for i, minimum in minima:
            if minimum <= lo:
                return ["unsat", i], 0
        for i, cert in enumerate(maxima):
            if hi.issubset(cert["enabled"]):
                return ["sat", i], width
        for i, minimum in minima:
            if minimum <= hi:
                break
        else:
            cert = solve(local, hi)
            if cert["status"] == "sat":
                # 扩到包含极大，便于更多分支复用同一份见证。
                for key in sorted(keys - hi):
                    larger = solve(local, [*cert["enabled"], key])
                    if larger["status"] == "sat":
                        cert = larger
                maxima.append(cert)
                return ["sat", len(maxima) - 1], width
            minimum = hi.copy()
            for key in sorted(hi):
                if solve(local, minimum - {key})["status"] == "unsat":
                    minimum.remove(key)
            # 回代完整背景，避免局部撤项见证掩盖其他固定规则。
            i = len(conflicts)
            minima.append((i, minimum))
            proof = solve(groups, minimum)
            conflicts.append({"enabled": proof["enabled"], "certificate": proof,
                              "deletions": {k: solve(groups, minimum - {k})
                                            for k in sorted(minimum)}})
            if minimum <= lo:
                return ["unsat", i], 0
        key = min(minimum - lo)
        left, a = descend(lo, hi - {key})
        right, b = descend(lo | {key}, hi)
        return [key, left, right], a + b

    tree, count = descend(set(), keys)
    return {**component, "maxima": maxima, "tree": tree, "sat": count}


def cover(groups):
    """固定背景先验。按互不共用原子或开关的分量做完整单调覆盖。"""
    total = 1 << len(_options(groups))
    base = solve(groups, [])
    components, conflicts = [], []
    if base["status"] == "unsat":
        conflicts.append({"enabled": [], "certificate": base, "deletions": {}})
        sat = 0
    else:
        sat = 1
        for part in dependencies(groups):
            if part["options"]:
                checked = _partition(groups, part, conflicts)
                components.append(checked)
                sat *= checked["sat"]
    result = {"background": base, "conflicts": conflicts, "components": components,
              "sat": sat, "unsat": total - sat, "total": total}
    _require(verify_cover(groups, result))
    return result


def _count(tree, lo, hi, minima, maxima, used):
    _require(type(tree) is list)
    if len(tree) == 2:
        status, i = tree
        _require(type(i) is int and i >= 0)
        if status == "sat":
            _require(hi <= maxima[i])
            return 1 << len(hi - lo)
        _require(status == "unsat" and minima[i] <= lo)
        used.add(i)
        return 0
    key, left, right = tree
    _require(key in hi - lo)
    return (_count(left, lo, hi - {key}, minima, maxima, used) +
            _count(right, lo | {key}, hi, minima, maxima, used))


def verify_cover(groups, result):
    """仅回放，不运行搜索。分量必须逐子句匹配，分支必须对完整区间二分。"""
    try:
        total = 1 << len(_options(groups))
        base = result["background"]
        _require(verify(groups, base, []))
        minima, used = [], set()
        for row in result["conflicts"]:
            keys = set(row["enabled"])
            cert = row["certificate"]
            _require(cert["enabled"] == row["enabled"] and keys not in minima)
            _require(verify(groups, cert, keys) and cert["status"] == "unsat")
            _require(set(row["deletions"]) == keys)
            for k, sub in row["deletions"].items():
                _require(verify(groups, sub, keys - {k}) and sub["status"] == "sat")
            minima.append(keys)
        if base["status"] == "unsat":
            _require(minima == [set()] and result["components"] == [])
            sat = 0
        else:
            parts = [p for p in dependencies(groups) if p["options"]]
            _require(len(parts) == len(result["components"]))
            sat = 1
            for part, row in zip(parts, result["components"]):
                _require(all(row[k] == v for k, v in part.items()))
                fragment = _fragment(groups, part)
                options, maxima = set(part["options"]), []
                for cert in row["maxima"]:
                    active = set(cert["enabled"])
                    _require(verify(fragment, cert, active) and cert["status"] == "sat")
                    _require(active not in maxima and all(
                        any(core <= active | {key} for core in minima)
                        for key in options - active))
                    maxima.append(active)
                count = _count(row["tree"], set(), options, minima, maxima, used)
                _require(type(row["sat"]) is int and row["sat"] == count)
                sat *= count
            _require(used == set(range(len(minima))))
        return all(type(result[k]) is int and result[k] == n for k, n in
                   [("sat", sat), ("total", total), ("unsat", total - sat)])
    except (KeyError, IndexError, TypeError, ValueError, AttributeError, RecursionError):
        return False


class _Lean:
    def __init__(self, names, name):
        self.name = name
        self.defs = []
        self.indices = {key: i for i, key in enumerate(names)}

    def literal(self, l):
        k = _atom(l)
        return f"({self.indices[k]}, {str(k == l).lower()})"

    def part(self, kind, text):
        name = f"{self.name}Part{len(self.defs)}"
        self.defs.append(f"private def {name} : {kind} := {text}\n\n")
        return name

    def rows(self, clauses):
        if len(clauses) > 128:
            return " ++ ".join(self.part("CNF Nat", self.rows(clauses[i:i+64]))
                               for i in range(0, len(clauses), 64))
        rows = ",\n  ".join("[" + ", ".join(map(self.literal, c)) + "]" for c in clauses)
        return f"[\n  {rows}]"

    def tree(self, node):
        # 每棵子树记录最早仍需访问的子句，以便跳过无关前缀。分段定义控制嵌套深度。
        first, pending = {}, [(node, False)]
        while pending:
            t, visited = pending.pop()
            if len(t) == 1:
                first[id(t)] = t[0]
            elif visited:
                first[id(t)] = min(first[id(t[1])], first[id(t[2])])
            else:
                pending.extend([(t, True), (t[2], False), (t[1], False)])
        out, pending = [], [(node, 0, 0, False)]
        while pending:
            t, offset, depth, visited = pending.pop()
            if len(t) == 1:
                out.append(f"(.leaf {t[0] - offset})")
            elif visited:
                high, low = out.pop(), out.pop()
                text = f"(.split {self.indices[t[0]]} {low} {high})"
                if first[id(t)] - offset >= 16:
                    text = f"(.skip {first[id(t)] - offset} {text})"
                out.append(self.part("Tree", text) if depth and depth % 32 == 0 else text)
            else:
                start = first[id(t)] if first[id(t)] - offset >= 16 else offset
                pending.extend([(t, offset, depth, True), (t[2], start, depth+1, False),
                                (t[1], start, depth+1, False)])
        return out[0]

    def bits(self, model):
        return sum(1 << self.indices[k] for k, b in model.items() if b)


def lean_certificate(groups, cert, name):
    """导入 MedicalHarness.Global.Solver 且 open 同名空间后可直接使用。
    数字索引始于零，原子名按全部组与假设的并集排序。子句次序同源记录。
    """
    _require(name.isascii() and name.isidentifier())
    _require(verify(groups, cert, cert["enabled"], cert["assumptions"]))
    _, names, cs = _instance(groups, cert["enabled"], cert["assumptions"])
    lean = _Lean(names, name)
    cnf = name + "CNF"
    data = f"def {cnf} : CNF Nat := {lean.rows(cs)}\n\n"
    if cert["status"] == "sat":
        bits = lean.bits(cert["model"])
        theorem = (f"theorem {name} : Satisfiable {cnf} :=\n"
                   f"  witness {cnf} {bits} (by decide +kernel)\n")
    else:
        tree = lean.tree(cert["proof"])
        theorem = (f"theorem {name} : ¬ Satisfiable {cnf} :=\n"
                   f"  refute {cnf} {tree} (by decide +kernel)\n")
    return "".join(lean.defs) + data + theorem


def lean_cover(groups, result, name):
    """开关按组输入次序从 0 起编号。各分量保留全表原子编号。
    逐个相容叶携带上界模型。冲突叶按局部下界重新编号并出具反证。
    """
    _require(name.isascii() and name.isidentifier())
    _require(verify_cover(groups, result))
    keys, names, _ = _instance(groups, None, [])
    indices = {k: i for i, k in enumerate(keys)}
    lean = _Lean(names, name)

    def proof(local, maxima, node, lo):
        if len(node) == 2:
            status, i = node
            if status == "sat":
                return f"(.fits {lean.bits(maxima[i]['model'])})"
            cert = solve(local, lo)
            _require(cert["status"] == "unsat")
            return f"(.impossible {lean.tree(cert['proof'])})"
        k, low, high = node
        l = proof(local, maxima, low, lo)
        r = proof(local, maxima, high, lo | {k})
        return f"(.branch {indices[k]} {l} {r})"

    def block(local, maxima, node):
        rows = []
        for g in local:
            key = f"some {indices[g['id']]}" if g.get("optional") else "none"
            rows.append(f"({key}, {lean.rows(g['clauses'])})")
        return "([" + ",\n  ".join(rows) + "], " + proof(local, maxima, node, set()) + ")"

    if result["background"]["status"] == "unsat":
        blocks = [block(groups, [], ["unsat", 0])]
    else:
        blocks = [block(_fragment(groups, c), c["maxima"], c["tree"])
                  for c in result["components"]]
        fixed = [p for c in dependencies(groups) if not c["options"] for p in c["clauses"]]
        if fixed:
            local = _fragment(groups, {"clauses": sorted(fixed), "options": []})
            blocks.append(block(local, [result["background"]], ["sat", 0]))
    table = name + "Blocks"
    data = f"def {table} : Blocks := [\n  " + ",\n  ".join(blocks) + "]\n\n"
    data = "".join(lean.defs) + data
    return data + (f"theorem {name} (e : Nat → Bool) :\n"
                   f"    Satisfiable (joint {table} e) ↔\n"
                   f"      {table}.all (fun b => b.2.answer e) = true :=\n"
                   f"  joint_exact {table} (by decide +kernel) e\n")


def case_groups(groups, shared, cases):
    """先给定输入域。共享原子统一编号，其余按输入编号，人名不进原子键。"""
    _require(isinstance(cases, dict) and cases and not isinstance(shared, str))
    _require(all(isinstance(k, str) and k and isinstance(xs, list) for k, xs in cases.items()))
    common = set(shared)
    _require(common <= set(_instance(groups, None, [l for xs in cases.values() for l in xs])[1]))

    def rename(i, literal):
        key = _atom(literal)
        return ("" if key == literal else "-") + ("*/" if key in common else f"{i}/") + key

    table = [dict(g, clauses=[[rename(i, l) for l in c] for i in range(len(cases))
                              for c in g["clauses"]]) for g in groups]
    occupied = {g["id"] for g in groups}
    key = "inputs"
    while key in occupied:
        key = "_" + key
    table.append({"id": key, "sources": list(cases),
                  "clauses": [[rename(i, l)] for i, xs in enumerate(cases.values()) for l in xs]})
    return table


def solve_cases(groups, shared, cases, enabled=None):
    """同一 θ 对给定非空输入域的每个 s 都容许某个补全 h。"""
    table = case_groups(groups, shared, cases)
    cert = solve(table, enabled)
    result = {"certificate": cert, "shared": None, "cases": {}}
    if cert["status"] == "sat":
        result["shared"] = {k[2:]: b for k, b in cert["model"].items() if k.startswith("*/")}
        for i, (case, literals) in enumerate(cases.items()):
            _, names, clauses = _instance(groups, enabled, literals)
            model = {k: cert["model"][("*/" if k in result["shared"] else f"{i}/") + k]
                     for k in names}
            _require(all(any(model[_atom(l)] == (_atom(l) == l) for l in c) for c in clauses))
            result["cases"][case] = model
    return result
