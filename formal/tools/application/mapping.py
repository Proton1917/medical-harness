"""由一批合用记录反求共同映射。直接枚举小表，另按逐药约束核对全表。"""
import argparse
from collections import defaultdict
from functools import lru_cache
import itertools
import json
from pathlib import Path
import re

ROOT=Path(__file__).resolve().parents[3]


def require(ok,why):
    if not ok:raise ValueError(why)


@lru_cache(None)
def cases(by,opened):
    cfg=json.loads((ROOT/'solver/data/mapping.json').read_text(encoding='utf8'))
    rows=json.loads((ROOT/cfg['path']).read_text(encoding='utf8'))['rows']
    field=cfg['fields'][by]
    out=[]
    for r in rows:
        x,y=r[field['name']],r[cfg['outcome']]
        if cfg['drop_partial'] and '' in y:continue
        if isinstance(x,str):
            if any(k in x for k in field.get('skip',[])):continue
            x=(re.split('['+re.escape(field['split'])+']',x)
                if 'split' in field and x not in field.get('keep',[]) else [x])
        out.append(dict(id=r['id'],uses=sorted({t.strip() for t in x if t.strip()}),
                        lower=sorted(set(y)-{''}),upper=None if opened or '' in y else sorted(set(y))))
    return out


def query(q):
    rows=q.get('table')
    if rows is None:rows=cases(q['by'],q.get('open',False))
    rows=[r for r in rows if r['id'] not in q.get('omit',[])]
    domain={d for r in rows for d in r['lower']+(r.get('upper') or [])}
    factors={f for r in rows for f in r['uses']}
    z=set(q['query'])
    possible=defaultdict(list)
    forced=defaultdict(list)
    extra=defaultdict(dict)
    info={f:dict(rows=[r['id'] for r in rows if f in r['uses']],upper=[]) for f in factors&z}
    for d in sorted(domain):
        no={}
        for r in rows:
            if r.get('upper') is not None and d not in r['upper']:
                for f in r['uses']:no.setdefault(f,r['id'])
        can=factors-no.keys()
        # 先假定新问项中没有该药，重查所有下界，任何一项失效即为反证。
        outside=can-z
        for f in sorted(z&can):
            info[f]['upper'].append(d)
            possible[d].append(f)
        for r in rows:
            if d not in r['lower']:continue
            if not can.intersection(r['uses']):
                extra[str(r['id'])][d]={f:no[f] for f in r['uses']}
            elif not outside.intersection(r['uses']):
                forced[d].append(r['id'])
    total=sum(len(set(r['lower'])) for r in rows)
    left=sum(map(len,extra.values()))
    transfer=None if z-factors else {"from":info,"forced":sorted(forced),"possible":sorted(possible),
        "mandatory_rows":dict(forced),"allowed_by":dict(possible)}
    return dict(rows=len(rows),factors=len(factors),domain=len(domain),given=total,
        retained=total-left,outside=left,fits=not left,extra=dict(extra),unsupported=sorted(z-factors),
        exact=None if left else transfer,after_separation=transfer)


def subsets(s):
    items=sorted(s)
    return [frozenset(y for y,v in zip(items,bits) if v)
            for bits in itertools.product([False,True],repeat=len(items))]


def small():
    # 两个输入、两个方义、两个药位，每格必有、未定、必无。
    selections=subsets({'a','b'})
    medicines=subsets({'甲','乙'})
    answers=set(medicines)
    def merge(plan,fs):return frozenset().union(*(plan[f] for f in fs))
    for x,y in itertools.product(selections,repeat=2):
        fs=x|y
        for levels in itertools.product(range(3),repeat=4):
            rows=[dict(id=i,uses=sorted(f),
                       lower=[d for k,d in enumerate('甲乙') if levels[2*i+k]==2],
                       upper=[d for k,d in enumerate('甲乙') if levels[2*i+k]!=0])
                  for i,f in enumerate([x,y])]
            models=[]
            for parts in itertools.product(medicines,repeat=len(fs)):
                plan=dict(zip(sorted(fs),parts))
                if all(set(r['lower'])<=merge(plan,r['uses'])<=set(r['upper']) for r in rows):models.append(plan)
            for values in subsets(fs):
                case=dict(table=rows,query=sorted(values))
                report=query(case)
                require(report['fits']==bool(models),case)
                if models:
                    result=report['exact']
                    expected={merge(m,values) for m in models}
                    interval={row for row in answers if set(result['forced'])<=row<=set(result['possible'])}
                    require(interval==expected,case)
                yield case,report


def score():
    return {k:{n:v for n,v in query(dict(by=k,query=[])).items() if isinstance(v,(int,bool))}
            for k in ('signs','method','whole','formula')}


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    group=p.add_mutually_exclusive_group(required=True)
    group.add_argument('--check',action='store_true')
    group.add_argument('--case')
    args=p.parse_args()
    if args.check:
        print('枚举',sum(1 for _ in small()),'项')
        print(json.dumps(score(),ensure_ascii=False))
    else:
        print(json.dumps(query(json.loads(args.case)),ensure_ascii=False))
