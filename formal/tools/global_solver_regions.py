"""有限状态外延。每点已给出八条逐点约束的满足位和一份全局解释编号。
Ω 非空，且每个命名域至少与 Ω 相交一次。只在同一参数内取并集。
跨点计数、唯一性、最小基数等不能通过这一接口直接归约。
"""
from collections import defaultdict
import io

from global_ledger import require
from global_replay import invoke

HYPOTHESES = tuple("H" + str(i) for i in range(1, 9))


def regions(left, right):
    """两概念分别给出候选点下标，返回可直接传入 targets 的三个非空查询。"""
    a, b = set(left), set(right)
    return dict(intersection=sorted(a & b), left_only=sorted(a - b), right_only=sorted(b - a))


def _table(masks, domains, targets, parameters, hypotheses):
    labels = list(HYPOTHESES if hypotheses is None else hypotheses)
    args = [0]*len(masks) if parameters is None else list(parameters)
    require(len(masks) == len(args) and all(type(x) is int and x >= 0 for x in args),
            "每个候选点应有一份全局参数")
    require(all(type(m) is int and 0 <= m < 256 for m in masks), "满足位超出八项")
    require(len(labels)==8 and len(set(labels))==8 and
            all(isinstance(k,str) and k for k in labels), "假设标识不唯一")
    for table in domains, targets:
        require(isinstance(table,dict) and all(isinstance(k,str) and k for k in table), "域名缺失")
        for key,points in table.items():
            require(isinstance(points,(list,tuple,set,frozenset,range)) and
                    all(type(i) is int and 0<=i<len(masks) for i in points), ("试验域点号",key))
    return args,labels


def _bits(indices, size):
    data = bytearray((size+7)//8)
    for i in indices:
        data[i//8] |= 1 << (i%8)
    return int.from_bytes(data, "little")


def _deletions(mask, labels):
    return [(k, mask ^ 1<<i) for i,k in enumerate(labels) if mask & 1<<i]


def _answer(yes, no):
    status = {(True,True):"未定", (True,False):"必然", (False,True):"反驳",
              (False,False):"前提矛盾"}[yes is not None,no is not None]
    return dict(status=status,yes=yes,no=no)


def build(masks, domains, targets, *, parameters=None, hypotheses=None):
    """行号就是启用子集，以最低位表示第一条假设。0 为无附加假设。
    rows 中 model、yes、no 均为 models 的零基下标，None 为该侧无模型。
    """
    args,labels = _table(masks, domains, targets, parameters, hypotheses)
    n = len(masks)
    by_param = defaultdict(list)
    for i,x in enumerate(args):
        by_param[x].append(i)
    pools = {k:_bits(v,n) for k,v in sorted(by_param.items())}
    failed = [_bits((i for i,m in enumerate(masks) if not m & 1<<bit),n) for bit in range(8)]
    needed = {k:_bits(v,n) for k,v in domains.items()}
    goals = {k:_bits(v,n) for k,v in targets.items()}
    models, index, rows = [], {}, []

    def model(theta, candidates, extra=0):
        # 候选全集可用时，只保留至少覆盖每一要求的一组点。
        picks = set()
        for d in [*needed.values(), extra or candidates]:
            x = candidates & d
            picks.add((x & -x).bit_length()-1)
        key = theta,tuple(sorted(picks))
        if key not in index:
            index[key]=len(models)
            models.append(dict(parameter=theta,points=list(key[1])))
        return index[key]

    def first(pool):
        return next((model(t,p) for t,p in pool),None)

    for mask in range(256):
        forbidden=0
        for i,points in enumerate(failed):
            if mask & 1<<i:
                forbidden |= points
        pool, blocked = [], []
        for theta,base in pools.items():
            candidates=base & ~forbidden
            miss=next((k for k,d in needed.items() if not candidates & d),None)
            if candidates and miss is None:
                pool.append((theta,candidates))
            else:
                blocked.append(dict(parameter=theta,domain=miss))
        def ask(region, universal):
            # Ω 与目标相交时，可另加任一目标点；不相交时则须在删去目标后覆盖。
            hit = next((model(t,p,region) for t,p in pool if p & region),None)
            avoid = first((t,q) for t,p in pool if (q:=p & ~region)
                          and all(q & d for d in needed.values()))
            return _answer(avoid,hit) if universal else _answer(hit,avoid)
        rows.append(dict(mask=mask,status="sat" if pool else "unsat",model=first(pool),
                         blocked=blocked,
                         hypotheses={k:ask(failed[i],True) for i,k in enumerate(labels)},
                         targets={k:ask(d,False) for k,d in goals.items()}))
    minimal=[]
    for row in rows:
        if row["model"] is None:
            deleted={k:rows[m]["model"] for k,m in _deletions(row["mask"],labels)}
            if all(x is not None for x in deleted.values()):
                minimal.append(dict(mask=row["mask"],deletions=deleted))
    count = sum(r["model"] is not None for r in rows)
    out=dict(rows=rows,models=models,conflicts=minimal,total=256,sat=count,unsat=256-count,
             switches=labels,requirements=list(domains),goals=list(targets),
             scope="同一参数下的非空状态子集。各命名域都应有见证，各条开关逐点约束整个子集。")
    verify(masks, domains, targets, out, parameters=args, hypotheses=labels)
    return out


def verify(masks, domains, targets, cert, *, parameters=None, hypotheses=None):
    """按给定候选独立核对每个模型、无解侧和冲突覆盖，不枚举 Ω 的幂集。"""
    args,labels = _table(masks, domains, targets, parameters, hypotheses)
    require(cert["switches"]==labels and cert["requirements"]==list(domains) and
            cert["goals"]==list(targets), "配置输入发生变化")
    rows=cert["rows"]
    require(len(rows)==cert["total"]==256, "遗漏配置")
    params=sorted(set(args))
    sets={k:set(v) for k,v in domains.items()}
    goals={k:set(v) for k,v in targets.items()}
    violations=[{i for i,m in enumerate(masks) if not (m >> j) % 2} for j in range(8)]
    witnesses=[]
    used=set()
    for record in cert["models"]:
        theta=record["parameter"]
        ids=record["points"]
        require(type(theta) is int and ids and ids==sorted(set(ids)) and
                all(type(i) is int and 0<=i<len(masks) and args[i]==theta for i in ids),
                "见证为空或逐例更换参数")
        states=set(ids)
        require(all(not states.isdisjoint(d) for d in sets.values()), "模型遗漏命名域")
        common=255
        for i in ids:
            common &= masks[i]
        witnesses.append((states,common))

    def inspect(key, possible, region=None, hit=False):
        require((key is not None)==possible, ("模型存在性不符",mask,key))
        if key is not None:
            require(type(key) is int and 0<=key<len(witnesses), "模型编号")
            ids, common=witnesses[key]
            require(common & mask == mask, "未满足启用的开关")
            require(region is None or ids.isdisjoint(region)!=hit, "正反模型颠倒")
            used.add(key)

    rejected=set()
    for mask,row in enumerate(rows):
        require(type(row["mask"]) is int and row["mask"]==mask and
                set(row["hypotheses"])==set(labels) and set(row["targets"])==set(goals),
                "配置顺序或询问不全")
        possible=defaultdict(set)
        for i,m in enumerate(masks):
            if mask | m == m:
                possible[args[i]].add(i)
        allowed,blocked=[],[]
        for t in params:
            bucket=possible[t]
            absent=next((k for k,d in sets.items() if d.isdisjoint(bucket)),None)
            if not bucket or absent is not None:
                blocked.append(dict(parameter=t,domain=absent))
            else:
                allowed.append(bucket)
        require(row["blocked"]==blocked and row["status"]==("sat" if allowed else "unsat"),
                ("见证域或参数阻断不符",mask))
        inspect(row["model"],bool(allowed))
        if not allowed:
            rejected.add(mask)

        def verify_answer(answer, region, universal):
            # 必须在同一参数列里同时覆盖所有要求。各列分别可满足仍可能共同失败。
            some=any(not s.isdisjoint(region) for s in allowed)
            none=any((rest:=s-region) and all(not d.isdisjoint(rest) for d in sets.values())
                     for s in allowed)
            yes,no=(none,some) if universal else (some,none)
            inspect(answer["yes"],yes,region,not universal)
            inspect(answer["no"],no,region,universal)
            require(answer==_answer(answer["yes"],answer["no"]), "结论标签错置")
        for i,k in enumerate(labels):
            verify_answer(row["hypotheses"][k],violations[i],True)
        for k,d in goals.items():
            verify_answer(row["targets"][k],d,False)
    require(used==set(range(len(witnesses))),"多余见证")
    minimal=set()
    for c in cert["conflicts"]:
        m=c["mask"]
        require(type(m) is int and m in rejected and m not in minimal,"非冲突或重复")
        minimal.add(m)
        expected={k:rows[sub]["model"] for k,sub in _deletions(m,labels)}
        require(c["deletions"]==expected and all(x is not None for x in expected.values()),
                ("冲突未收缩或逐删见证错误",m))
    require({m for m in range(256) if any(m & c==c for c in minimal)}==rejected,
            "冲突超集未覆盖所有且仅有的不相容子集")
    require(cert["unsat"]==len(rejected) and cert["sat"]==256-len(rejected),"计数不符")
    return True


def emit(masks, domains, targets, cert, *, parameters=None, hypotheses=None):
    args, labels = _table(masks, domains, targets, parameters, hypotheses)
    verify(masks, domains, targets, cert, parameters=args, hypotheses=labels)
    buffer=io.StringIO()

    def write(xs):
        buffer.write(" ".join(map(str,xs))+"\n")

    def index(i):
        return 0 if i is None else i+1

    write([len(masks),len(domains),len(targets),len(cert["models"]),len(cert["conflicts"])])
    write(masks)
    write(args)
    for table in domains,targets:
        for points in table.values():
            write(sorted(points))
    for m in cert["models"]:
        write([m["parameter"],*m["points"]])
    for row in cert["rows"]:
        answers = [row["hypotheses"][k] for k in labels]+[row["targets"][k] for k in targets]
        write([row["mask"],index(row["model"]),*(index(a[side]) for a in answers for side in ("yes","no"))])
    for core in cert["conflicts"]:
        write([core["mask"],*(index(core["deletions"][k]) for k,_ in _deletions(core["mask"],labels))])
    return buffer.getvalue()


def replay(masks, domains, targets, cert, *, parameters=None, hypotheses=None):
    data = emit(masks,domains,targets,cert,parameters=parameters,hypotheses=hypotheses)
    print(invoke(["--run","ReplayRegions.lean"],data,1),flush=True)


def controls():
    """对小表枚举实际非空点集，与按参数合并的有限归约逐项比较。"""
    from copy import deepcopy
    from controls import reject
    masks=[253,254,247,251,239,223]
    parameters=[0,0,0,0,1,1]
    domains={"左列":[0,1,4],"右列":[2,3,5]}
    targets=regions([0,2,3,4],[1,2,4,5])
    targets.update(empty=[],universe=list(range(len(masks))))
    result=build(masks,domains,targets,parameters=parameters)
    trials=[]
    for bits in range(1,1<<len(masks)):
        omega={i for i in range(len(masks)) if bits>>i & 1}
        if len({parameters[i] for i in omega})!=1:
            continue
        if all(omega.intersection(points) for points in domains.values()):
            trials.append(omega)
    for row in result["rows"]:
        good=[w for w in trials if all(masks[i] & row["mask"] == row["mask"] for i in w)]
        require(bool(good)==(row["model"] is not None),"穷举外延与归约不合")
        for kind in ("targets","hypotheses"):
            for k,q in row[kind].items():
                cases={bool(w.intersection(targets[k])) if kind=="targets" else
                       all(masks[i] & (1<<HYPOTHESES.index(k)) for i in w) for w in good}
                require((q["yes"] is not None)==(True in cases) and
                        (q["no"] is not None)==(False in cases),("穷举正反问题",k))
    require(build([255,255],{"一":[0],"二":[1]}, {},parameters=[0,1])["sat"]==0,
            "逐列更换共用参数")
    require(build([255],{"空域":[]},{})["conflicts"]==[dict(mask=0,deletions={})],
            "空配置本身矛盾")
    require(build([],{}, {})["sat"]==0 and build([0],{}, {})["sat"]==1,
            "取空点集或擅加开关")
    for change,label in [
            (lambda c: c["models"][0].update(points=[]),"空模型"),
            (lambda c: c["models"][0].update(points=[0,5]),"换全局参数"),
            (lambda c: c["rows"][0]["targets"]["empty"].update(yes=0),"空区域伪证"),
            (lambda c: c["rows"][0]["hypotheses"]["H1"].update(no=None),"漏反模型"),
            (lambda c: c["conflicts"][0]["deletions"].clear(),"缺逐删见证"),
            (lambda c: c["conflicts"].pop(),"漏最小冲突"),
            (lambda c: c["rows"].pop(),"漏开关配置")]:
        fake=deepcopy(result)
        change(fake)
        reject(lambda:verify(masks,domains,targets,fake,parameters=parameters),label)
