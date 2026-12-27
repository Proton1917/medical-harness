"""比较登记的同诊证据和额外逻辑试问。只读正式表，不改留出样本。"""
from argparse import ArgumentParser
from collections import defaultdict
from functools import lru_cache, reduce
from itertools import combinations
from operator import and_
from pathlib import Path

from global_closure import accepted
from global_conflicts import relevant
from global_ledger import require
from global_named import joined
from global_solver_trials import _audit, _solve
from lookup import read_document
from unified_reading import build, scope
from unified_reading_cases import (PATIENT, FLOAT, WIND_WARM, WARM, HEAT, COLD,
                                   SWEAT, PERMIT, BAN, FORMULA)
from unified_reading_family import variant
from unified_reading_observations import _samples, _partial


def subsets(s):
    return [frozenset(t) for k in range(len(s)+1) for t in combinations(s,k)]


def run(g, reading, pages=None, detail=False):
    """g 是 joined(read_document()['global'])，reading 取 build(g)，原页顺序为张、王、吴。"""
    r=reading
    rl=scope(g,r)
    samples=_samples(r,pages,detail)
    p=r['table']['program']
    a,L=p['atoms'],p['laws']
    active=r['table']['profiles']['joint']['active']
    ext=relevant(L,active)[0]
    rows=samples['按本诊']
    Q=(PERMIT,r['indication'],r['general'],BAN,33854,FORMULA,16561,WARM,71933)
    X=(COLD,r['excess'],48724,53140)
    labels=(('permitted','act','induced_sweating'),('indication','act','induced_sweating'),
            ('general_advice','act','induced_sweating'),('forbidden','act','induced_sweating'),
            ('advised','act','induced_sweating'),('advised','prescribe','麻黄汤'),
            ('forbidden','act','汗'),('class','WB','温病'),('site','WB','current','中焦'))
    require(all(tuple(a[i])==label for i,label in zip(Q,labels)) and
            a[16562]==['forbidden','act','下'], '问项或汗下语气有变')
    require([L[j][0] for j in (53679,53680,53681,53682,53687,53688)]==
            [[13263,16561],[5567,16561],[16562,37037],[12779,16562],[33854,33957],[33957,34667]]
            and all(L[j][1]==0 for j in (53679,53680,53681,53682,53687,53688)), '同次宜许可禁关系有变')
    print('七问', Q[:7], '九问另加',Q[7:], '禁下16562不在其中')
    require(rows['C121']=={PATIENT,FLOAT,-SWEAT} and rows['F1']=={PATIENT,33816,WIND_WARM},
            'C121、F1的诊次依据有变')
    # 只取单列原记录及删项。探索材料分别列出，不能与留出计数相加。
    scope_names=('按本诊','另书脉语','於案本诊','梁案探索','章案探索')
    quasi=set().union(*(_partial(samples[k]) for k in scope_names))
    quatro=_partial(rows)
    extra=set(X)
    newsets={s|t for s in quatro for t in subsets(extra)}
    all_rows=quasi|newsets
    two=[rows['C121']|{COLD,r['excess'],48724},frozenset((PATIENT,53140))]
    require(len(all_rows)==176 and len(quatro)==10 and len(newsets)==160 and
            all(row.isdisjoint(extra) for row in quasi), '给证边界有变')
    # 先给闭式答案。下文从每套实际规则独立计算 512 种正项投影，核对逐位相等。
    qpos={q:i for i,q in enumerate(Q)}
    def code(xs):return sum(1<<qpos[q] for q in xs if q in qpos)
    def closure(ids, rules):
        z=set(ids)
        while True:
            nxt={h for b,h in rules if b<=z}-z
            if not nxt:return z
            z.update(nxt)
    def canonical(xs,m):
        v=set(xs)
        if FLOAT in xs and (not m&1 or {COLD,-SWEAT,r['excess']}<=xs):
            v.update((FORMULA,Q[1] if m&2 else PERMIT))
        if 48724 in xs:v.add(Q[2] if m&4 else 33854)
        if 53140 in xs and m&16:v.add(71933)
        if {WIND_WARM,HEAT}&xs:v.update((WARM,BAN))
        if 53140 in xs and m&8:v.add(WARM)
        if WARM in v and not m&32:v.update((16561,BAN))
        return code(v)
    @lru_cache(None)
    def jointbits(t,limited):
        valid=0
        for key in range(1<<len(Q)):
            if key&t!=t or (key&8 and key&17):continue
            if not limited and key&128 and key&72!=72:continue
            valid|=1<<key
        return valid
    def answer(m,row):
        return jointbits(canonical(row,m),bool(m&32))
    @lru_cache(None)
    def projection(bits,keep):
        result=0
        while bits:
            k=(bits & -bits).bit_length()-1
            bits &= bits-1
            result|=1<<(k&keep)
        return result
    def part(seeds,keep=511,mode='joint',masks=range(64)):
        groups=defaultdict(list)
        for m in masks:
            v=[]
            for row in seeds:
                bits=answer(m,row)
                if mode=='joint':v.append(projection(bits,keep))
                elif mode=='forced':v.append(None if not bits else canonical(row,m)&keep)
                else:v.append(bool(bits))
            groups[tuple(v)].append(m)
        return list(groups.values())

    # 每个签名用512位表示九项中恰取为真的子集。未取的每项允许明否或两面均不记。
    records=sorted(all_rows,key=sorted)
    w=1<<len(Q)
    low=(1<<w)-1
    every=(1<<(len(records)*w))-1
    rep=every//low
    masks={q:rep*sum(1<<state for state in range(w) if state&(1<<k)) for k,q in enumerate(Q)}
    seed=defaultdict(int,{x:every for x in r['fixed']})
    for i,row in enumerate(records):
        for x in row:seed[x] |= low<<(i*w)
    for x,bits in masks.items():seed[x] |= bits
    require(set(map(abs,Q)).isdisjoint(r['shared']) and set(X)<=ext, '问题与固定量重叠或补充项不属外给域')
    # 端点、限读和其组合。求候选的可达项上界，允许不相容的列仅为筛选可能启动的律。
    mutable={25168,25169,25170,25171,37041,35980,36068,35987,*r['added']}
    require(not set(r['mapping'])&mutable, '受事改号与读法开关重叠')
    universe={(frozenset(L[j][0]),L[j][1])for j in active}
    for m in (0,1,2,3,32,33,34,35):
        v=variant(g,rl if m&32 else r,m%32)
        universe.update((frozenset(v['laws'][j][0]),v['laws'][j][1]) for j in mutable)
    negatives={-x for x in Q}|{-16562}
    require(not any(negatives&(b|{h}) for b,h in universe), '所问项明否进入律，须重验自由取值')
    possible=closure(seed,universe)
    any_rows=[o for o in p['options'] if o['operator']=='any' and o['mask']&4 and o['trigger'] in possible]
    require(len(any_rows)==1 and any_rows[0]['source']=='SH03.11@2', '可触发的真析取变化')
    require(any_rows[0]['trigger']==34623 and [34624,-34624] in any_rows[0]['members'], '伤寒失治析取第一支不再可用')
    # 该处真析取可统一选择第一支作见证，且不改变其他任何可达推论。
    require(not any(34624 in b for b,h in universe) and -34624 not in possible, '所选析取成员另有后果或阻断')
    possible.add(34624)
    require(all(not o['trigger']==34624 for o in p['options']), '真析取成员激活其他选择')
    require(all(not z or a[abs(z)][0] not in {'time','before','formulation'} for z in possible), '需另验时点或制本精度')
    require({z for z in possible if abs(z) in r['shared']}==set(r['fixed']), '出现额外公共量')
    require({z for z in possible if -z in possible}=={721,-721,0}, '共现的相反证据种类已变')
    watch=[(b,h) for b,h in universe if b<=possible]
    print('定向律的前件与后件去重',len(universe),'可达候选',len(watch),'答集列数',len(records)*64*w)
    count=0
    for m in range(64):
        v=variant(g,rl if m&32 else r,m%32)
        require(v['atoms']==p['atoms'] and v['options']==p['options'], '程序改动共同词表或析取')
        raw=v['laws']
        ids=list(accepted(raw,'joint'))
        require(set(ids)==set(active)-{j for i,j in enumerate(r['added']) if not m&(8<<i)}, '生效范围超出声明')
        require(all(raw[j]==L[j] or j in mutable for j in ids), '存在未登记变化律')
        rules=[(b,h)for j in ids for b,h in [raw[j][:2]] if possible.issuperset(b)]
        require(all((frozenset(b),h) in universe for b,h in rules), '漏检可达律')
        table=defaultdict(int,seed)
        while True:
            changed=False
            for b,h in rules:
                fresh=reduce(and_,(table[x]for x in b),every) & ~table[h]
                if fresh:
                    table[h]|=fresh
                    changed=True
            if not changed:break
        table[34624]|=table[34623]
        require(table.keys()<=possible, '闭包离开推得的上界')
        ok=every & ~table[0] & ~(table[721]&table[-721])
        for x in Q:ok &= ~(table[x]^masks[x])
        for i,row in enumerate(records):
            exact=ok>>(i*w)&low
            require(answer(m,row)==exact,('答集不符',m,sorted(row),exact,answer(m,row)))
            count+=bool(exact)
        # 用独立全表求解器核查同一可补见证、六项强制问的正反，不能由单一见证判必然。
        qs=((rows['C121'], FORMULA),(two[0],PERMIT),(two[0],Q[2]),(two[1],WARM),(two[1],71933),(rows['F1'],16561))
        inputs=[sorted(r['fixed']|set(row)|add) for row,q in qs for add in (set(),{q},{-q})]
        plan=_solve(v,ids,inputs)
        _audit(v,ids,dict(plan,inputs=inputs))
        require(all(not z or {x for x in z if abs(x) in r['shared']}==r['fixed'] for z in plan['model']), '六问核验改变共同量')
        out=tuple(not bool(model) for model in plan['model'][2::3])
        require(all(plan['model'][i] for i in range(len(inputs)) if i%3!=2), '六问可补及肯定侧缺少见证')
        require(out==tuple(bool(m&(1<<k))^(k in (0,1,5)) for k in range(6)),(m,out))
    print('全表复算',len(records),'种给证，64种读法，其中有解',count,'组；六问正反试算',64*18,'列')
    counts={}
    for name in scope_names:
        panel=set(samples[name].values())
        cols=[len(part(panel,k)) for k in (0,7,63,127,511)]
        counts[name]=cols
        print(name,len(samples[name]),'诊或段记录，依可补性、三问、前六问、七问、九问分组',cols)
    print('章案两列为同一诊撤去或保留禁令的对照。限读位权32。')
    require(counts=={'按本诊':[2,3,3,6,6],'另书脉语':[1,3,3,3,6],
                     '於案本诊':[1,3,3,3,6],'梁案探索':[3,6,6,6,6],
                     '章案探索':[1,2,2,2,2]}, '同诊分组有变')
    groups=part(quatro,127)
    expected=defaultdict(list)
    for m in range(64):
        expected[bool(m&32),1 if m&1 else (m&2)].append(m)
    require(groups==list(expected.values()) and part(quasi,511)==groups and
            part(quasi,511,'forced')==groups, '六类判别式失败')
    print('七问四门同诊的全部删项、再纳另书和探索诊次的九问及其删项均得六类',groups)
    # 枚举输入形状，乘回实际诊号数，避免按同一人跨诊合取。
    byvalue=defaultdict(set)
    for key,row in rows.items():
        byvalue[row].add(key)
    pairs=set()
    for left,right in combinations(byvalue,2):
        if len(part([left,right],127))==6:
            pairs.update(frozenset((i,j)) for i in byvalue[left] for j in byvalue[right])
    wind_f={k for k,s in rows.items() if WIND_WARM in s and FLOAT not in s}
    float_f={k for k,s in rows.items() if FLOAT in s}
    require(max(len(part([z],127)) for z in byvalue)==5 and len(pairs)==40 and
            pairs=={frozenset((i,j)) for i in wind_f for j in float_f},
            '最小诊次组有变')
    print('七问单诊最多5类。满足六类的40对',sorted(wind_f),'各配',sorted(float_f))
    feasible=[m for m in range(64) if all(answer(m,z) for z in rows.values())]
    live=[m for m in feasible if m&4]
    require(feasible==[m for m in range(64) if m&3] and
            len(part([rows['F51']],127,'joint',feasible))==4 and
            len(part(quasi,511,'joint',feasible))==4, '全部可补范围')
    print('64种中全216诊可补48种，七问分4类，可仅问F51。')
    # 只比较补给四个指定前件的一切方式。未强加某候阴性，也未将额外给证写入原文。
    menus={}
    for sub in subsets(extra):
        panel={u|z for z in quatro for u in subsets(sub)}
        menus[tuple(sorted(sub))]=tuple(len(part(panel,511,'joint',ids))
                                         for ids in (range(64),feasible,live))
    for masks,need,limit in ((range(64),extra,55),(feasible,extra,42),(live,extra-{48724},23)):
        i={64:0,48:1,24:2}[len(masks)]
        require(all((row[i]==len(masks))==(need<=set(keys)) for keys,row in menus.items()),
                '补充字段所需范围有变')
        peak=max(len(part(quatro|{z},511,'joint',masks)) for z in newsets)
        add={two[0] if i!=2 else two[0]-{48724},two[1]}
        require(peak==limit and all(answer(m,z) for m in masks for z in add) and
                all(len(part(quatro|add,511,mode,masks))==len(masks) for mode in ('joint','forced')),
                '补充记录下界或见证有变')
        print(len(masks),'种，最少补充字段',sorted(need),'任补一列最多',peak,'类，两列足够。')
    if detail:
        for fields,nums in menus.items():
            print('另准给证',fields,'三种读法范围内的最大区分数',nums)
    return dict(keys=Q, classes=groups, counts=counts, pairs=pairs, menus=menus, probes=two)


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--pages',nargs=3,type=Path)
    parser.add_argument('--detail',action='store_true')
    args=parser.parse_args()
    table=joined(read_document()['global'])
    run(table,build(table),args.pages,args.detail)

