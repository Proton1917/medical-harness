"""全表向分书语言的存在消元。正面与明否是两个不能并取的变量。
一个变量取假指模型没有这项证据，不能据此把另一变量设为真。
"""
from collections import defaultdict
from heapq import heapify, heappop, heappush
from itertools import combinations
from argparse import ArgumentParser
from pathlib import Path
import json
from global_closure import accepted
from global_conflicts import legal
from global_ledger import require
from global_math import BOOKS, CONFIGS
from global_named import joined
from lookup import read_document


def var(a):
    return 2 * abs(a) + int(a < 0)


def atom(v):
    return (1 if v % 2 == 0 else -1) * (v // 2)


def vocabulary(laws, indices):
    return {abs(t) for j in indices for t in [*laws[j][0], laws[j][1]] if t}


def package(g, cfg, book=None, lock=True):
    p = g["program"]
    laws = p["laws"]
    mask = 1 << CONFIGS.index(cfg)
    ids = list(accepted(laws, cfg, {book} if book else None))
    if not book:
        require(ids == g["profiles"][cfg]["active"], "生效集合不符")
    opts = [o for o in p["options"] if o["operator"] == "any" and o["mask"] & mask
            and (not book or o["source"][:2] == book)]
    scope = vocabulary(laws, [j for j in ids if not book or
        any(key not in ("norms", "strict_order") and bit & mask for key, bit in laws[j][3].items())])
    for o in opts:
        scope.add(abs(o["trigger"]))
        scope.update(abs(x) for pair in o["members"] for x in pair)
    if book:
        ids = [j for j in ids if all(abs(t) in scope for t in laws[j][0])]
        require(vocabulary(laws, ids) <= scope, "丢失单书后件")
    tags = defaultdict(list)
    for j in ids:
        body, head = laws[j][:2]
        clause = frozenset([-var(x) for x in body] + ([var(head)] if head else []))
        tags[clause].append(j)
    for x in scope:
        tags[frozenset((-var(x), -var(-x)))].append("±")
    for o in opts:
        require(all(frozenset((-var(t), -var(b))) in tags for t,b in o["members"]),
                ("析取成员缺少相斥前提", o["source"]))
        tags[frozenset([-var(o["trigger"])] + [var(t) for t,_ in o["members"]])].append(o["source"])
    if lock:
        shared = g["instantiation"]["profiles"][cfg]["shared"]
        require(shared["extension"], "配置无共同量见证")
        known = set(shared["forced_or_selected"])
        for t in scope.intersection(g["instantiation"]["shared_atoms"]):
            for x in (t,-t):
                tags[frozenset([var(x) if x in known else -var(x)])].append("θ")
    # 只在前件出现的时间和方本可在逆扩充时保持所有隐藏项不取。
    # “先于”另有一条桥能生成，故将反序约束显式加入。
    atoms = p["atoms"]
    before = [x for x in scope if atoms[x][0] == "before"]
    for a,b in combinations(before,2):
        if not legal(atoms,{a,b}):
            tags[frozenset((-var(a),-var(b)))].append("before")
    require(not any(t>0 and t%2==0 and atoms[t//2][0] in ("time","formulation")
                    for c in tags for t in c),"时标或方本可被强制，需重验结构限制")
    require(all(all(-x not in c for x in c) for c in tags), "源表有恒真子句，须另作记录")
    return scope, ids, opts, tags


def eliminate(clauses, keep, proof=None):
    """Davis–Putnam 消元。相消前的正侧留作反向扩充，空侧也按同一定义处理。"""
    table = set(clauses)
    index = defaultdict(set)
    for c in table:
        for t in c:
            index[t].add(c)
    hidden = {abs(t) for t in index if abs(t) // 2 not in keep}
    def cost(v):
        return len(index[v]) * len(index[-v])
    heap = [(cost(v),v) for v in hidden]
    heapify(heap)
    plan = []
    pairs = 0
    while heap:
        size,x = heappop(heap)
        if x not in hidden or size != cost(x):
            continue
        hidden.remove(x)
        plus, minus = index.pop(x), index.pop(-x)
        plan.append((x,plus))
        pairs += size
        touch = set()
        for c in plus | minus:
            table.remove(c)
            for t in c:
                if abs(t) != x:
                    index[t].remove(c)
                    touch.add(abs(t))
        for i in (sorted(plus,key=sorted) if minus else ()):
            for j in sorted(minus,key=sorted):
                c = (i | j) - {x,-x}
                if c in table or any(-t in c for t in c):
                    continue
                table.add(c)
                if proof is not None:
                    proof[c] = x,i,j
                for t in c:
                    index[t].add(c)
                    touch.add(abs(t))
        for v in touch & hidden:
            heappush(heap,(cost(v),v))
    require(not hidden and all(abs(t)//2 in keep for c in table for t in c), "消元不全")
    return table, plan, pairs


def satisfied(c, yes):
    return any((abs(t) in yes) == (t > 0) for t in c)


def lift(plan, record):
    yes = set(record)
    for x, positive in reversed(plan):
        if any(not satisfied(c,yes) for c in positive):
            yes.add(x)
    return yes



class Complete:
    """只分支尚未满足的正后件。负约束对增加事实单调，终点逐条验回。"""
    def __init__(self, atoms, clauses):
        self.atoms = atoms
        self.fan = defaultdict(list)
        self.start = []
        self.clauses = clauses
        for c in clauses:
            need = frozenset(-x for x in c if x<0)
            head = tuple(sorted(x for x in c if x>0))
            if not need:
                self.start.append(head)
            for x in need:
                self.fan[x].append((need,head))

    def solve(self, require_true=(), absent=()):
        def visit(yes, todo, branches):
            while todo:
                x = todo.pop()
                if x in yes:
                    continue
                if x in banned:
                    return None
                yes.add(x)
                for need,head in self.fan[x]:
                    if not need <= yes or not yes.isdisjoint(head):
                        continue
                    if not head:
                        return None
                    if len(head)==1:
                        todo.append(head[0])
                    else:
                        branches.append(head)
            if not legal(self.atoms, {atom(v) for v in yes}):
                return None
            while branches:
                opts = branches.pop()
                if yes.isdisjoint(opts):
                    for x in opts:
                        if x not in banned:
                            candidate = visit(set(yes), [x], list(branches))
                            if candidate is not None:
                                return candidate
                    return None
            return yes
        banned = set(absent)
        return visit(set(),list(require_true),list(self.start))

    def refute(self,c):
        return self.solve([-x for x in c if x<0],[x for x in c if x>0])


def check_record(atoms,clauses,model):
    require(model is not None and legal(atoms,{atom(x) for x in model}),"见证违反输入结构")
    for c in clauses:
        require(satisfied(c,model),("未满足",sorted(c)))


def encode(c):
    return sorted(map(atom,(-x for x in c if x<0))), sorted(map(atom,(x for x in c if x>0)))


def reasons(c, proof, origin):
    """每条附加条件表示成可复核的推导树，不把多来源合成一个新出处。"""
    if c in origin:
        return dict(clause=encode(c), origin=origin[c])
    v,i,j = proof[c]
    require(v in i and -v in j and (i|j)-{v,-v}==c,"消元证书不符")
    return dict(clause=encode(c),pivot=atom(v),premises=[reasons(k,proof,origin) for k in (i,j)])


def audit_projection(g,cfg,book,lock,full):
    atoms = g["program"]["atoms"]
    scope,ids,opts,tags = package(g,cfg,book,lock)
    require(set(tags)<=full.keys(),"局部有新增假设")
    proof = {}
    table,plan,pairs = eliminate(full,scope,proof)
    require(tags.keys()<=table,"局部条件在消元中遗失")
    result = Complete(atoms,table)
    local = Complete(atoms,tags)
    initial = result.solve()
    check_record(atoms,tags,initial)
    extended = lift(plan,initial)
    require(initial=={v for v in extended if v//2 in scope},"反向扩充改动局部取值")
    check_record(atoms,full,extended)
    extra = sorted(table - tags.keys(),key=lambda c:(len(c),sorted(c)))
    exclusions = []
    redundant = []
    for c in extra:
        model = local.refute(c)
        if model is None:
            redundant.append(encode(c))
        else:
            check_record(atoms,tags,model)
            require(not satisfied(c,model),"未给出局部反模型")
            exclusions.append((c,model))
    # 依次剔除在其余约束下已经被蕴涵的行。最终每行还须能被独立违反。
    basis = set(tags).union(c for c,_ in exclusions)
    for c,_ in reversed(exclusions):
        basis.remove(c)
        if Complete(atoms,basis).refute(c) is not None:
            basis.add(c)
    certificates = []
    for c in extra:
        if c not in basis:
            require(Complete(atoms,basis).refute(c) is None,"缩减后不保真")
            continue
        alone = Complete(atoms,basis-{c}).refute(c)
        check_record(atoms,basis-{c},alone)
        require(not satisfied(c,alone),"撤去的约束本已满足")
        certificates.append(dict(proof=reasons(c,proof,full),local=sorted(map(atom,alone))))
    return dict(book=book,profile=cfg,locked=lock,laws=len(ids),choices=len(opts),
                features=len(scope),local_clauses=len(tags),hidden=len(plan),pairs=pairs,
                projected=len(table),individual_losses=len(exclusions),
                independent=len(certificates),basis=certificates,redundant=redundant,
                omitted=[encode(c) for c,_ in exclusions if c not in basis],
                extends=sorted(map(atom,initial)),lift=sorted(map(atom,extended)))


def compute(g,configs,books,locks):
    out = []
    for cfg in configs:
        for lock in locks:
            if lock and g["joint_witness"]["profiles"][cfg]["overall"]!="model":
                continue
            full = package(g,cfg,None,lock)[3]
            for book in books:
                s = audit_projection(g,cfg,book,lock,full)
                print(cfg,"同参" if lock else "单列",book,s["features"],s["local_clauses"],
                      s["projected"],s["individual_losses"],s["independent"],flush=True)
                out.append(s)
    return out


if __name__=="__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--book",choices=BOOKS)
    ap.add_argument("--all",action="store_true",help="含各单列对照及原读、采用、强统一")
    ap.add_argument("--detail",action="store_true")
    args=ap.parse_args()
    g=joined(read_document()["global"])
    cases=compute(g,CONFIGS if args.all else ("joint",),[args.book] if args.book else BOOKS,
                  [True,False] if args.all else [True])
    if args.detail:
        print(json.dumps(cases,ensure_ascii=False,indent=2))
