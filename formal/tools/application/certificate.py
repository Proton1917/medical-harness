"""从原题逐门核证。核对器不调用建图、候选枚举或极小集求解。"""
from functools import lru_cache
from .diagram import atom, opposite, require


def check_diagram(spec, given, c):
    keys, nodes, roots = c["order"], c["nodes"], c["roots"]
    require(keys == [k for k in spec["inputs"] if not ({k, "!" + k} & given)], "自由输入不符")
    require(set(c) == {"order", "nodes", "roots", "domain", "queries"}, "图字段")
    seen = set()
    rank = [len(keys), len(keys)]
    for k, u, v in nodes:
        require(all(type(j) is int for j in (k, u, v)) and
                0 <= u < len(rank) and 0 <= v < len(rank) and u != v
                and 0 <= k < min(rank[u], rank[v]) and (k, u, v) not in seen, "非法分叉")
        rank.append(k)
        seen.add((k, u, v))
    require(all(type(r) is int and 0 <= r < len(rank) for r in roots), "根号越界")
    reachable = set(roots)
    for i in reversed(range(2, len(rank))):
        require(i in reachable, "与题目无关的分叉")
        reachable.update(nodes[i-2][1:])
    rows = iter(roots)

    def child(u, j, side):
        return nodes[u-2][side] if rank[u] == j else u

    @lru_cache(None)
    def agrees(positive, args, out):
        # “或”须任一真，“且”须全真。只要一个决定性常量，即可检查整支。
        if int(positive) in args:
            return out == int(positive)
        if all(r < 2 for r in args):
            return out == int(not positive)
        j = min(rank[u] for u in (*args, out))
        return all(agrees(positive, tuple(child(u, j, side) for u in args),
                          child(out, j, side)) for side in (1, 2))

    @lru_cache(None)
    def opposite_graph(a, b):
        if min(a, b) < 2:
            return a + b == 1
        j, lo, hi = nodes[a-2]
        t, low, high = nodes[b-2]
        return j == t and opposite_graph(lo, low) and opposite_graph(hi, high)

    def take():
        r = next(rows, None)
        require(r is not None, "缺根号")
        return r

    def verify(positive, args):
        r = take()
        require(agrees(positive, tuple(args), r), f"合取或析取错误，根 {r}")
        return r

    bits = {}
    for k in spec["inputs"]:
        r = take()
        if k in keys:
            require(r > 1 and nodes[r-2] == [keys.index(k), 0, 1], "输入错误 " + k)
        else:
            require(r == int(k in given), "给证错误 " + k)
        bits[k] = r

    def read(t):
        if t not in bits:
            require(t.startswith("!") and t[1:] in bits, "未知前件 " + t)
            bits[t] = take()
            require(opposite_graph(bits[t[1:]], bits[t]), "反面错误 " + t)
        return bits[t]

    consistent = take()
    require(consistent == int(not any("!" + x in given for x in given)), "肯否相抵核对失败")
    valid = [consistent]
    for key, rule in spec["rules"].items():
        clauses = []
        for body in rule["any"]:
            clauses.append(verify(False, [read(t) for t in body]))
        bits[key] = verify(True, clauses)
        if rule["kind"] == "约束":
            valid.append(bits[key])
    domain = verify(False, valid)
    require(c["domain"] == domain, "解释域错误")
    expected = {}
    for key in spec["rules"]:
        yes = verify(False, (domain, bits[key]))
        no = verify(False, (domain, read("!" + key)))
        expected[key] = [bits[key], yes, no]
    require(next(rows, None) is None and expected == c["queries"], "问题或结论数量错误")
    require(all(type(r) is int for rr in c["queries"].values() for r in rr)
            and type(c["domain"]) is int, "根号格式错误")


def evaluate(spec, given, order, true):
    """只按原始条件逐行回代一份完整补全。"""
    require(len(set(true)) == len(true) and set(true) <= set(order), "补入了错误的值")
    yes = given | set(true)
    require(not any("!" + t in yes for t in yes), "见证肯否相抵")
    for key, rule in spec["rules"].items():
        value = any(all((atom(s) in yes) != s.startswith("!") for s in row)
                    for row in rule["any"])
        if value:
            yes.add(key)
        else:
            require(rule["kind"] != "约束", f"见证违背 {key}")
    return yes


def check_supplements(cert, key, allowed, basis):
    """独立用三值报告构造“充分且逐项必要”的真值函数，比较提交族的整张特征函数。"""
    from .diagram import unpack
    keys = cert["order"]
    family = unpack(keys, basis)
    live = {family.root}
    for j in reversed(range(2, len(family.nodes)+2)):
        require(j in live, "补证有孤立结点")
        live.update(family.nodes[j-2][1:])

    # 三个分支依次是未记、明否、明见。相同函数用同一结点号，跳位表示不依赖该位。
    nodes = [(len(keys), 0, 0, 0), (len(keys), 1, 1, 1)]
    index = {}

    def node(i, u, l, h):
        if u == l == h:
            return u
        row = (i, u, l, h)
        if row not in index:
            index[row] = len(nodes)
            nodes.append(row)
        return index[row]

    def at(i, x):
        return nodes[x][1:] if nodes[x][0] == i else (x, x, x)

    @lru_cache(None)
    def both(a, b):
        if not a or not b:
            return 0
        if a == 1 or a == b:
            return b
        if b == 1:
            return a
        i = min(nodes[a][0], nodes[b][0])
        return node(i, *(both(u, v) for u, v in zip(at(i, a), at(i, b))))

    @lru_cache(None)
    def neg(a):
        if a < 2:
            return 1-a
        i, u, l, h = nodes[a]
        return node(i, neg(u), neg(l), neg(h))

    @lru_cache(None)
    def cut(root):
        if root < 2:
            return 1-root
        i, a, b = cert["nodes"][root-2]
        l, h = cut(a), cut(b)
        if keys[i] not in allowed:
            return both(l, h)
        return node(i, both(l, h), l, h)

    @lru_cache(None)
    def minimal(root, i):
        if not root or i == len(keys):
            return root
        u, l, h = at(i, root)
        # 每个已答分支须使其余位逐项必要，还须在撤去本位后不再充分。
        return node(i, minimal(u, i+1), both(minimal(l, i+1), neg(u)),
                    both(minimal(h, i+1), neg(u)))

    def separate(root, i):
        if root < 2:
            return root, 0
        j, l, h = family.nodes[root-2]
        require(j >= i, "同一项不能兼取肯否")
        return (l, h) if j == i else (root, 0)

    @lru_cache(None)
    def listed(root, i):
        if root == 0 or i == len(keys):
            require(root < 2, "补证键越界")
            return root
        free, negative = separate(root, 2*i)
        empty, positive = separate(free, 2*i+1)
        return node(i, listed(empty, i+1), listed(negative, i+1), listed(positive, i+1))

    _, yes, no = cert["queries"][key]
    enough = both(neg(cut(yes)), cut(no))
    require(minimal(enough, 0) == listed(family.root, 0), "补证不充分、非极小或不完整 " + key)
    for table in (listed, minimal, cut, neg, both):
        table.cache_clear()
