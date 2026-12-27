"""同一份合法给证能否检出一份分书解释的扩充失败。逐人、逐书，不按未记补明否。"""
from collections import defaultdict
from global_conflicts import CoverIndex, legal, relevant
from global_ledger import require
from global_math import BOOKS
from global_named import joined
from global_program import ordered_codes
from global_solver_archive import _encode, SUPPORT
from global_solver_labels import _context, _coverage, _patients, _solve, _trace
from lookup import read_document
from unified_projection import Complete, atom, check_record, package, var
from unified_reading import build
from unified_reading_family import LOSSES, projected_table

# 后件相反一侧可给时先试直接反证。金匮的宜汗、明否宜汗都不外给，另试淋家。
OPPOSITE = {"NJ": 25157, "SH": -721, "WB": -2445, "JG": 36412}


def reduced(home, yes, no):
    """只回答能否补全。可将四个末端项置真，未外给的表实及这些项的明否不取。"""
    out = set()
    for c in home:
        if any(x in yes or -x in no for x in c):
            continue
        require(not any(-x in yes or x in no for x in c), ("不能消去",c))
        out.add(c)
    return out


def signature(table, book, common, yes, no):
    scope, active, _, home = package(table, "joint", book, True)
    menu = {x for x in common if abs(x) in scope}
    require(not (set(map(var, menu)) & (yes | no)), "给证含约简位")
    r = reduced(home, yes, no)
    return menu, r, home, active


def inert(home, menu, target, atoms):
    """给任意本地模型去掉无来源的多余值后，可否同时加入目标与所有向后可达项。"""
    # 所有许可的实给，加上任何子句可能要求的后件，构成上界。
    bound = set(map(var, menu)) | {x for c in home for x in c if x>0}
    add = {var(target)}
    while True:
        before = len(add)
        for c in home:
            if not any(-x in add for x in c):
                continue
            if any(x<0 and -x not in bound and -x not in add for x in c):
                continue
            give = {x for x in c if x>0}
            require(give, ("不能直接补入", target, c))
            add.update(give)
        if before == len(add):
            break
    require(all(atoms[abs(atom(k))][0] not in ("formulation", "time") for k in add),
            "改变时标或方本")
    # 反序已在 package 中显式加入，正反相斥也已加入。
    return sorted(map(atom,add))


def witness(b, local, full, home, menu, native, read, patient):
    x, h, _, path = LOSSES[b]
    bg = {read["topic"]} if patient else set()
    p = read["table"]["program"]
    require(x in menu and (not bg or bg <= menu), "见证不是本书可给项")
    observed = {x} | bg
    derived = observed.copy()
    for j in path:
        needs, out = p["laws"][j][:2]
        require(derived.issuperset(needs), ("原推导前件不足", j))
        derived.add(out)
    require(h in derived and full.solve(map(var, observed), [var(h)]) is None,
            "全表缺强制结论")
    pair = []
    for explicit in (False, True):
        rec = (local.solve(map(var,observed | {-h})) if explicit else
               local.solve(map(var,observed), [var(h),var(-h)]))
        check_record(p["atoms"],home,rec)
        row = set(map(atom,rec))
        require(h not in row and (-h in row) == explicit and
                full.solve(rec,[var(h)]) is None, ("完整坏行错位",b,explicit))
        give = row & menu
        extension = full.solve(map(var,give))
        require((extension is not None) == (not explicit or -h not in menu),
                ("未记与明否的可检性改变",b,explicit))
        pair.append((sorted(row - read["fixed"]), sorted(give), extension is None))
    if b in OPPOSITE:
        probe = observed | {OPPOSITE[b]}
        require(probe <= menu and legal(p["atoms"],probe), ("给证越界", b))
        check_record(p["atoms"],home,local.solve(map(var,probe)))
        require(local.solve(map(var,probe | {h})) is None and
                full.solve(map(var,probe)) is None and
                all(full.solve(map(var,probe-{z})) is not None for z in probe-bg),
                ("补证未识别本次转用",b))
        check = "补证", sorted(probe), "均为本家前件", probe <= native
    else:
        check = "恒可补入", inert(home,menu,h,p["atoms"])
    return pair,check


def basis(p, ctx, menu):
    """把可直接给定的有号项限制到本书能读的部分，不改变任何生效律。"""
    ctx = dict(ctx, external=menu)
    cs, sup = _solve(p,ctx)
    keysets = {frozenset(xs) for xs, _ in cs}
    require(len(cs) == len(keysets), "极小组重复")
    index = CoverIndex(keysets)
    require(not any(index.smaller(xs) for xs in keysets), "极小组吸收")
    proof = {"upper": [[x, _encode((list(ordered_codes(s)) for s in sets), SUPPORT, 256)]
                       for x,sets in sup.items()]}
    _coverage(p,ctx,proof,keysets)
    on = set(ctx["active"])
    for xs, path in cs:
        require(set(xs) <= menu and legal(p["atoms"],set(xs)), "不是合法给证")
        _trace(p["laws"],on,xs,path)
    return cs,set(_patients(cs,ctx["topic"]))


def collect(b, table, ctx, menu, home, active, common, read, full):
    p = table["program"]
    native = relevant(p["laws"],active)[0] & common
    local = Complete(p["atoms"],home)
    cores, people = basis(p,ctx,menu)
    results, examples = [], []
    for person in (False,True):
        background = {ctx["topic"]} if person else set()
        keys = {}
        for j,(xs,path) in enumerate(cores):
            if person and j not in people:
                continue
            data = set(xs) | background
            row = local.solve(map(var,data))
            if row is not None:
                require(legal(p["atoms"],set(map(atom,row))), "局部行不合法")
                keys[frozenset(data-background)] = path
        shortest = min(keys,key=lambda s:(len(s),sorted(s))) if keys else None
        if shortest is not None:
            s = shortest | background
            check_record(p["atoms"],home,local.solve(map(var,s)))
            require(full.solve(map(var,s)) is None and
                    all(full.solve(map(var,s-{x})) is not None for x in shortest),
                    ("逐撤失败",b,s))
        results.append(set(keys))
        examples.append((len(keys),sum(s<=native for s in keys),sum(all(x>0 for x in s) for s in keys),
                        (sorted(shortest),keys[shortest]) if shortest else None,
                        witness(b,local,full,home,menu,native,read,person)))
    return results, examples


def main():
    g = joined(read_document()["global"])
    read = build(g)
    common = relevant(g["program"]["laws"],g["profiles"]["joint"]["active"])[0] & relevant(
        read["table"]["program"]["laws"],read["table"]["profiles"]["joint"]["active"])[0]
    # 先按合法给证的共同范围约简，再逐组比较源子句。不可用这个约简判断完整取值是否相同。
    sinks = {read["indication"],read["general"],35713,71933}
    yes = set(map(var,sinks))
    no = {var(-x) for x in sinks} | {var(read["excess"]),var(-read["excess"])}
    hidden = sinks | {read["excess"]}
    atoms = read["table"]["program"]["atoms"]
    require(not hidden & read["shared"] and
            all(atoms[x][0] not in ("before","time","formulation") for x in hidden),
            "改动共同量、方本或时序")
    print("共同外给项",len(common),"受诊者",read["topic"],"固定共同量",len(read["fixed"]))
    classes = defaultdict(list)
    for n in range(32):
        classes[bool(n&3), bool(n&4), bool(n&8)].append(n)
    references = {}
    groups = defaultdict(dict)
    # 第 8 组约束最强，第 5 组与第 7 组等价且最弱。这两个包含关系按下方约简后的子句复核。
    bounds = {}
    for masks in sorted(classes.values(), key=lambda ns: (ns[0] not in (5,8), ns[0])):
        n = masks[0]
        table = projected_table(g,read,n)
        p = table["program"]
        ctx = _context(table,p,"joint")
        require(common <= ctx["external"] and set(ctx["fixed"]) == read["fixed"], "背景不符")
        full = None
        for b in [None,*BOOKS]:
            menu,r,home,active = signature(table,b,common,yes,no)
            for other in masks[1:]:
                variant = projected_table(g,read,other)
                if b is None:
                    require(common <= relevant(variant["program"]["laws"],
                            variant["profiles"]["joint"]["active"])[0], "共同输入域发生变化")
                s, red, _, _ = signature(variant,b,common,yes,no)
                require(s == menu and red == r, ("约简后不相同",b,n,other))
                del red
            if n == 5:
                bounds[b] = [r]
            elif n == 8:
                require(bounds[b][0] <= r, ("端点不相容",b))
                bounds[b].append(r)
            else:
                require(bounds[b][0] <= r <= bounds[b][1], ("未夹在端点之间",b,n))
            del r
            if b is None:
                full = Complete(p["atoms"],home)
                continue
            result, example = collect(b,table,ctx,menu,home,active,common,read,full)
            groups[b][n] = result
            if b not in references:
                references[b] = (menu,[x[-1] for x in example])
                print(b,"本书可读外给项",len(menu),"例中依次为本书行、全部可给部分、能否检出")
                for m, row in enumerate(example):
                    print("固定受诊者",bool(m),"最短反证及律号",row[3],"未记与明确反向",*row[4],flush=True)
            require(references[b] == (menu,[x[-1] for x in example]), ("可见词或七例不一致",b,n))
        print("读法",masks,[(b,*map(len,groups[b][n])) for b in BOOKS],flush=True)
    for b in BOOKS:
        for mode in (0,1):
            sets = [s[mode] for s in groups[b].values()]
            common_keys = set.intersection(*sets)
            union_keys = set.union(*sets)
            bg = {read["topic"]} if mode else set()
            strong = Complete(atoms,bounds[b][1])
            robust = {s for s in groups[b][5][mode] if strong.solve(map(var,s|bg)) is not None}
            require(common_keys <= robust,"共同极小组不在稳健边界")
            extra = robust - common_keys
            print(b,"固定受诊者" if mode else "不预给受诊者","逐读极小交、并、先全称后取极小",
                  len(common_keys),len(union_keys),len(robust),
                  "全组共同例",sorted(min(common_keys,key=lambda x:(len(x),sorted(x)))) if common_keys else None)
            if extra:
                s = min(extra,key=lambda x:(len(x),sorted(x)))
                clipped = [(i,sorted(y)) for i,items in groups[b].items() for y in items[mode] if y<s]
                require(clipped, "没有更小的局部阻断")
                print("先全称后极小",sorted(s),"仅在部分读法可再缩",min(clipped))


if __name__ == "__main__":
    main()
