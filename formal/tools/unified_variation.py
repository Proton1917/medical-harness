"""复算七分书共同语言。输出含最大同答语言、最少询问和有方向的实际差异。
--detail 逐条列出消元来源、反模型、区分下界和并列方案。所有编号从零计。
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict, deque
import json

from global_document import MARK, Sections
from global_ledger import require
from global_math import BOOKS, CONFIGS
from global_named import joined
from lookup import OUTPUT
from unified_elimination import Propagation, key
from unified_projection import (Complete, atom, check_record, eliminate, encode, lift, package,
                                reasons, satisfied, var)


class Window:
    """用旧分区索引，只逐块扫分隔符，避免把全档常驻内存。"""

    def __init__(self, stream):
        self.file = stream

    def __getitem__(self, part):
        self.file.seek(part.start)
        return self.file.read(part.stop - part.start)

    def find(self, sep, first, stop):
        while first < stop:
            chunk = self[first:min(stop, first+(1<<20))]
            i = chunk.find(sep)
            if i >= 0:
                return first+i
            if len(chunk) <= len(sep):
                return -1
            first += len(chunk)-len(sep)+1
        return -1


def read():
    with OUTPUT.open("rb") as f:
        data = Window(f)
        end = OUTPUT.stat().st_size
        index = data.find(MARK, 0, end)
        require(index > 0 and data[end-3:end] == b'}}\n', "档案分区有变")
        g = joined(Sections(data, (), index+len(MARK), end-2))
        out = {k:g[k] for k in ("program", "instantiation", "joint_witness")}
        out["profiles"] = {k:dict(active=g["profiles"][k]["active"]) for k in CONFIGS}
        require([out["joint_witness"]["profiles"][k]["overall"] == "model"
                 for k in CONFIGS] == [True, True, True, False], "共同量适用范围有变")
        return out


def support(row):
    return frozenset(abs(x)//2 for x in row)


def project(full, visible):
    """先只消去永远用不上的隐藏键。剩余行中不动可见部分。"""
    possible = set(visible)
    while True:
        size = len(possible)
        for c in full:
            if all(x > 0 or -x//2 in possible for x in c):
                possible.update(x//2 for x in c if x > 0)
        if len(possible) == size:
            break
    base, affected = set(), set()
    for c in full:
        if all(x > 0 or -x//2 in possible for x in c):
            require(support(c) <= possible, "隐藏项未闭合")
            (base if support(c) <= visible else affected).add(c)
    proof = {}
    reduced, plan, _ = eliminate(affected, visible, proof)
    return base | reduced, plan, proof


def tables(g, books, fixed):
    cfgs = CONFIGS[:3] if fixed else CONFIGS
    axes, widths, result = {}, {}, {}
    for b in books:
        scopes = [package(g, cfg, b, fixed)[0] for cfg in cfgs]
        axes[b] = set.intersection(*scopes)
        widths[b] = list(map(len, scopes))
        result[b] = {}
    atoms = g["program"]["atoms"]
    for cfg in cfgs:
        full = package(g, cfg, None, fixed)[3]
        for b in books:
            tab, plan, _ = project(full, axes[b])
            seed = Complete(atoms, tab).solve()
            check_record(atoms, tab, seed)
            extended = lift(plan, seed)
            check_record(atoms, full, extended)
            require(seed == {x for x in extended if x//2 in axes[b]}, "回填动了可见值")
            result[b][cfg] = tab
        del full
    return axes, widths, result


def mask(clauses, hidden):
    """只对被触及的行消元，其余行是共同保留项。"""
    keep = set().union(*(support(c) for c in clauses)) - hidden
    return eliminate(clauses, keep)[0]


def simplified(groups):
    """只去掉已包含更小区分组的集合。"""
    out = set()
    for edge in sorted(set(groups), key=key):
        if not any(s <= edge for s in out):
            out.add(edge)
    return frozenset(out)


def saturate(rows, seed, bound):
    """只从变动行出发作归结。纯文字不会在归结中消失，故可限制其坐标数。
    一行若与背景重合也要加入队列。只省掉已作为变动行处理过的结果。
    """
    pool = set().union(*rows)
    pure = {t:abs(t)//2 for t in pool if -t not in pool}

    def usable(r):
        return len({pure[t] for t in r if t in pure}) <= bound

    fan = defaultdict(list)
    for r in rows - seed:
        if usable(r):
            for t in r:
                fan[t].append(r)
    seen = {r for r in seed if usable(r)}
    todo = deque(seen)
    while todo:
        r = todo.popleft()
        for x in r:
            for s in fan[-x]:
                c = (r | s) - {x,-x}
                if c in seen or any(-t in c for t in c) or not usable(c):
                    continue
                seen.add(c)
                todo.append(c)
            fan[x].append(r)
    return seen


def asymmetry(atoms, left, right, bound):
    """寻找 left 所有模型都满足、right 有模型能违反的行。记录短问题及全部原差行。"""
    delta = left - right
    if not delta:
        return {}, []
    test = Complete(atoms, right)
    prop = Propagation(right)
    edges, direct = {}, []
    reach = saturate(left, delta, bound)
    for c in sorted(reach | delta, key=key):
        e = support(c)
        if c not in delta and (len(e) > bound or any(i <= e for i in edges)):
            continue
        w = test.refute(c)
        if c in delta:
            if w is None:
                require(prop.hints(c), ("该差行缺少蕴涵证明", encode(c)))
            else:
                check_record(atoms, right, w)
                require(not satisfied(c, w), "反模型不符")
            direct.append((c, w))
        if w is not None and not any(i <= e for i in edges):
            edges[e] = c
    return {e:edges[e] for e in simplified(edges)}, direct


def transitions(atoms, tab, bound):
    edges, direct = {}, {}
    for x,y in zip(tab, list(tab)[1:]):
        data = {}
        for a,b in ((x,y),(y,x)):
            sub, direct[a,b] = asymmetry(atoms, tab[a], tab[b], bound)
            data.update({e:(a,b,c) for e,c in sub.items()})
        edges[x,y] = {e:data[e] for e in simplified(data)}
    return edges, direct

def pack(rows, size):
    """每组必须至少遮掉一位。所有下界都由真实且互不相交的区分组给出。"""
    def take(items):
        freq = Counter(x for r in items for x in r)
        ans, used = [], set()
        for r in sorted(items, key=lambda e:(len(e),sum(freq[x] for x in e), sorted(e))):
            if r.isdisjoint(used):
                ans.append(r)
                used.update(r)
        return ans
    trial = take(rows)
    if len(trial) == size:
        return trial
    for r in sorted(rows, key=key):
        trial = [r] + take([e for e in rows if e.isdisjoint(r)])
        if len(trial) == size:
            return trial
    raise ValueError("互不相交的下界证书不足")


def all_hits(edges, boxes):
    """取等时每组恰好遮一位。提前剔除未命中且以后也命中不了的约束。"""
    def walk(i, left, hidden):
        if i == len(boxes):
            if not left:
                yield hidden
            return
        for x in sorted(boxes[i]):
            rest = [e for e in left if x not in e]
            if all(any(e & o for o in boxes[i+1:]) for e in rest):
                yield from walk(i+1, rest, hidden | {x})
    yield from walk(0, sorted(edges, key=key), frozenset())


def largest(atoms, tab, groups, size):
    by = {e:data for group in groups.values() for e,data in group.items()}
    edges = simplified(by)
    boxes = sorted(pack(edges, size), key=key)
    solvers = {a:Complete(atoms, rows) for a,rows in tab.items()}
    for e in boxes:
        a,b,c = by[e]
        require(support(c)==e and solvers[a].refute(c) is None, "区分条件不成立")
        check_record(atoms, tab[b], solvers[b].refute(c))
    index, test = {}, {}
    for a,rows in tab.items():
        index[a] = defaultdict(set)
        for c in rows:
            for t in support(c):
                index[a][t].add(c)
    diff = {(a,b):tab[a]-tab[b] for x,y in groups for a,b in ((x,y),(y,x))}
    def equal(hidden):
        for a in tab:
            hit = set().union(*(index[a][i] for i in hidden))
            reduced = mask(hit, hidden)
            for p,b in diff:
                if p != a:
                    continue
                for c in ((diff[a,b]-hit) | reduced) - tab[b]:
                    if (b,c) not in test:
                        test[b,c] = solvers[b].refute(c) is None
                    if not test[b,c]:
                        return False
        return True
    masks = [h for h in all_hits(edges, boxes) if equal(h)]
    require(masks, "删项下界未取到")
    return boxes, masks


def classes(atoms, tab):
    groups = []
    solvers = {id(rows):Complete(atoms, rows) for rows in tab.values()}
    for a, table in tab.items():
        for cell in groups:
            other = tab[cell[0]]
            if all(not (p-q) or all(solvers[id(q)].refute(r) is None for r in p-q)
                   for p,q in ((table,other),(other,table))):
                cell.append(a)
                break
        else:
            groups.append([a])
    return groups


def fewest(atoms, tab, groups, width, count):
    """先要求相邻的不同类可区分，再逐一重验所得方案在所有配置对上的效力。"""
    needs = [sorted((e for e in g if len(e)<=width), key=key) for g in groups.values() if g]
    def candidates(i, axis):
        if i == len(needs):
            yield axis
            return
        for e in needs[i]:
            if len(axis | e) <= width:
                yield from candidates(i+1, axis | e)
    trial = set(candidates(0, frozenset()))
    require(trial and min(map(len, trial))==width, "最短询问下界有变")
    def works(axis):
        selected = {cfg:project(rows, axis)[0] for cfg,rows in tab.items()}
        return len(classes(atoms, selected)) == count
    cases = [e for e in sorted(trial,key=key) if works(e)]
    require(cases, "询问下界未取到")
    return cases


# 待证界。小于界的情形用闭包或互不相交区分组排除，达到界另给实表见证。
COST = dict(SW=((3,7),(8,8)), LS=((7,2),(14,3)), NJ=((0,0),(1,1)),
            SH=((9,4),(12,5)), JG=((4,7),(5,9)), WB=((4,5),(10,6)), BC=((0,0),(0,0)))


def study(atoms, b, tab, fixed):
    size, width = COST[b][int(not fixed)]
    # 询问短于部分原变动行，故无论行长均将原变动行纳入删项检查。
    edges, direct = transitions(atoms, tab, max(width, 5 if b=="SH" else width))
    cells = classes(atoms, tab)
    boxes, masks = largest(atoms, tab, edges, size)
    probes = fewest(atoms, tab, edges, width, len(cells))
    if b in ("SH","JG"):
        fixed_record = {a:tab[a] | {frozenset({var(2503)})} for a in ("adopted","joint")}
        require(len(cells)>1 and len(classes(atoms, fixed_record)) == 1, "受诊者遮挡")
        for rows in fixed_record.values():
            check_record(atoms, rows, Complete(atoms, rows).solve())
    return cells, boxes, masks, probes, direct


def report(g, b, tab, axis, fixed, detail):
    atoms = g["program"]["atoms"]
    cells, boxes, masks, probes, direct = study(atoms, b, tab, fixed)
    counts = {a+">"+z:sum(w is not None for _,w in rows) for (a,z),rows in direct.items()}
    print("同参" if fixed else "单列", b, len(axis), cells, "最少遮", len(boxes), len(masks),
          "最少问", len(probes[0]), len(probes), "前表独有条件", counts, flush=True)
    if not detail:
        return
    items = []
    for a in tab:
        full = package(g, a, None, fixed)[3]
        rows, plan, proof = project(full, axis)
        require(rows == tab[a], "回查原表有变")
        same = Complete(atoms, rows)
        for (p,z), diffs in direct.items():
            if a!=p:
                continue
            for c,w in diffs:
                premises, head = encode(c)
                yes = same.solve([var(x) for x in premises])
                items.append(dict(profile=a, versus=z, reason=reasons(c, proof, full),
                                  possible_premises=yes is not None,
                                  witness=None if w is None else sorted(map(atom,w))))
        del full
    used = set().union(*boxes, *masks, *probes, *(support(c) for rows in direct.values() for c,_ in rows))
    print(json.dumps(dict(atoms={x:atoms[x] for x in sorted(used)}, cuts=items,
                          disjoint=list(map(sorted, boxes)), omit=list(map(sorted,masks)),
                          ask=list(map(sorted,probes))), ensure_ascii=False))


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--book", choices=BOOKS)
    ap.add_argument("--detail", action="store_true")
    args = ap.parse_args()
    g = read()
    books = [args.book] if args.book else list(BOOKS)
    for fixed in (True, False):
        axes, widths, data = tables(g, books, fixed)
        for b in books:
            report(g, b, data.pop(b), axes[b], fixed, args.detail)


if __name__ == "__main__":
    main()
