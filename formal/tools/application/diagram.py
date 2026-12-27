"""有限记录上的全部补全。端点 0、1 分别为假、真，跳过的位置任取。"""
from functools import lru_cache


def atom(s):
    return s.removeprefix("!")


def opposite(s):
    return s[1:] if s.startswith("!") else "!" + s


def require(test, message):
    if not test:
        raise ValueError(message)


class Diagram:
    """同一变量序下依次编译正反文字、合取和析取。相同子树只存一次。"""
    def __init__(self, order):
        self.order = list(order)
        self.nodes = []
        self.index = {}
        self.cache = {}

    def split(self, rank, lo, hi):
        if lo == hi:
            return lo
        k = rank, lo, hi
        if k not in self.index:
            self.index[k] = len(self.nodes) + 2
            self.nodes.append(list(k))
        return self.index[k]

    def rank(self, root):
        return self.nodes[root-2][0] if root > 1 else len(self.order)

    def gate(self, op, args):
        if op == "not":
            if args[0] < 2:
                return 1 - args[0]
            args = tuple(args)
        else:
            neutral = int(op == "all")
            if 1 - neutral in args:
                return 1 - neutral
            args = tuple(sorted(set(args) - {neutral}))
            if len(args) < 2:
                return args[0] if args else neutral
        key = op, args
        if key not in self.cache:
            k = min(map(self.rank, args))
            def follow(side):
                return self.gate(op, [self.nodes[a-2][side] if self.rank(a) == k else a
                                      for a in args])
            self.cache[key] = self.split(k, follow(1), follow(2))
        return self.cache[key]


def circuit(spec, given):
    """把每个源条件连同审查和诊察域转为门。输入值直接代入，未记项保留。"""
    free = [x for x in spec["inputs"] if x not in given and "!" + x not in given]
    gates = []
    names = {}
    def gate(op, *args):
        gates.append((op, args))
        return len(gates) - 1

    for x in spec["inputs"]:
        if x in free:
            names[x] = gate("var", free.index(x))
        else:
            names[x] = gate("const", int(x in given))

    def term(s):
        if s not in names:
            require(s.startswith("!") and s[1:] in names, f"未声明的前件 {s}")
            names[s] = gate("not", names[s[1:]])
        return names[s]

    # 读法自身的约束在定义表中具名，病历内部冲突另外检测。
    compatible = [gate("const", int(not any(opposite(s) in given for s in given)))]
    for key, rule in spec["rules"].items():
        names[key] = gate("any", *(gate("all", *map(term, clause)) for clause in rule["any"]))
        if rule["kind"] == "约束":
            compatible.append(names[key])
    domain = gate("all", *compatible)
    result = {}
    for k in spec["rules"]:
        j = names[k]
        result[k] = [j, gate("all", domain, j), gate("all", domain, term("!" + k))]
    return free, gates, domain, result


def compile_spec(spec, given):
    order, gates, domain, queries = circuit(spec, given)
    d = Diagram(order)
    roots = []
    for op, args in gates:
        if op == "var":
            r = d.split(args[0], 0, 1)
        elif op == "const":
            r = args[0]
        else:
            r = d.gate(op, [roots[i] for i in args])
        roots.append(r)
    return {"order": order, "nodes": d.nodes, "roots": roots, "domain": roots[domain],
            "queries": {k: [roots[i] for i in ids] for k, ids in queries.items()}}


def witness(cert, root):
    """返回为真的自由项。其余自由项取假，给定的项保持原值。"""
    if root == 0:
        return None
    result = []
    while root > 1:
        j, lo, hi = cert["nodes"][root-2]
        if not lo:
            result.append(cert["order"][j])
        root = lo or hi
    return result


def signed_order(keys):
    return [v for i in range(1, len(keys) + 1) for v in (-i, i)]


def supplements(cert, query, allowed):
    """极小反例截断。未问第 i 位时两支的反例都须消失，改在它们的并集上继续。"""
    from global_solver_families import _ZDD, _compact
    _, yes, no = cert["queries"][query]
    keys = cert["order"]
    diagram = Diagram(keys)
    for row in cert["nodes"]:
        diagram.split(*row)
    z = _ZDD(signed_order(keys))

    @lru_cache(None)
    def cut(r):
        if r < 2:
            return 1-r
        k, l, h = diagram.nodes[r-2]
        either = cut(diagram.gate("any", [l, h]))
        if keys[k] not in allowed:
            return either
        # 不加这一位也能截断时，该项非极小。外层两结点只容纳互斥的两个方向。
        omit = z.node(2*k + 1, either, z.without(cut(h), either))
        return z.node(2*k, omit, z.without(cut(l), either))

    # 若连正例也已全部消失，就不是有解的补证。继续添加条件无法恢复正例。
    family = z.without(cut(no), cut(yes))
    nodes, root, _ = _compact(z, family, {})
    cut.cache_clear()
    return {"nodes": nodes, "root": root}


def unpack(keys, basis):
    from global_solver_families import Index
    require(basis.keys() == {"root", "nodes"}, "补证字段不符")
    return Index(dict(order=signed_order(keys), **basis))


def at_index(keys, index, i):
    return sorted(("!" if t < 0 else "") + keys[abs(t)-1] for t in index.nth(i))


def describe(keys, basis):
    """大集合保留全部分支，仅在展开行数较小时并列给出清单。"""
    index = unpack(keys, basis)
    size = [len(keys)+1, 0]
    count = [0, 1]
    for _, left, right in index.nodes:
        best = min(size[left], size[right]+1)
        size.append(best)
        count.append((count[left] if size[left] == best else 0) +
                     (count[right] if size[right]+1 == best else 0))

    def least(u, path):
        if u == 1:
            yield sorted(path)
        elif u:
            j, l, h = index.nodes[u-2]
            if size[l] == size[u]:
                yield from least(l, path)
            if size[h]+1 == size[u]:
                t = index.order[j]
                yield from least(h, path + [("!" if t < 0 else "") + keys[abs(t)-1]])

    u = index.root
    n = index.counts[u]
    display = 4096
    items = (sorted((at_index(keys, index, i) for i in range(n)), key=lambda s: (len(s), s))
             if n <= display else None)
    shortest = sorted(least(u, [])) if count[u] <= display else None
    return dict(minimal=items, size=size[u] if n else None, shortest=shortest,
                count=n, shortest_count=count[u], one=next(least(u, []), None), family=basis)
