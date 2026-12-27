"""参考药列的极小修改。独立枚举最终药列，逐一取与原列的对称差。"""
import argparse
from collections import Counter
from fractions import Fraction
import itertools
import json
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[3]
sys.path.insert(0,str(ROOT/"formal/tools"))
from verify_solver import Pipe,check,equal
from application import modern,projection_test

REPORT=ROOT/'formal/application/revision_test.json'

def smallest(rows):
    return sorted([sorted(x) for x in rows if not any(y<x for y in rows)],key=lambda z:(len(z),z))


def trial(q):
    p=q['problem']
    base=set(q['base'])
    def group(xs,y):
        return all((t.lstrip('!') in y)!=t.startswith('!') for t in xs)
    def allows(w,y):
        return (bool(w['needs']) and all(any(group(xs,y) for xs in choices) for choices in w['needs'].values())
                and not any(group(xs,y) for xs in p.get('blocks',[])+w.get('blocks',[])))
    keys=sorted(base|set(p.get('items',()))|{t.lstrip('!') for w in p['worlds']
        for options in w['needs'].values() for b in options for t in b})
    check(len(keys)<=12,'小表域过大')
    result={w['id']:set() for w in p['worlds']}
    for r in itertools.product((0,1),repeat=len(keys)):
        y=frozenset(v for v,selected in zip(keys,r) if selected)
        for w in p['worlds']:
            if allows(w,y):result[w['id']].add(y^base)
    joint=set.intersection(*result.values())
    any_=set.union(*result.values())
    return dict(common=smallest(joint),possible=smallest(any_),by_world={k:smallest(g) for k,g in result.items()})


def cubes():
    keys=['a','b','c']
    inputs=list(itertools.product((0,1),repeat=3))
    terms=[[k if v else '!'+k for k,v in zip(keys,row)] for row in inputs]
    for i in range(256):
        for orig in inputs:
            q=dict(base=[k for k,v in zip(keys,orig) if v],
                   problem=dict(items=keys,worlds=[
                       dict(id='a',needs={'g':[r for j,r in enumerate(terms) if i&(1<<j)]}),
                       dict(id='b',needs={'g':[['a','b'],['!a','c']]},blocks=[['b','!c']])]))
            yield q,trial(q)


def replay(row,y):
    base=set(row['members'])
    old=len(base&y)
    a=row['revision']['changes']
    z=a['common']['family']
    states=[Counter(),Counter({(len(base),old):1})]
    for k,u,v in z['nodes']:
        t=a['order'][k//2]
        h=-1 if t in base else 1
        r=states[u].copy()
        for (n,o),c in states[v].items():
            r[n+h,o+h*(t in y)]+=c
        states.append(r)
    tally=states[z['root']]
    count=sum(tally.values())
    check(count==int(row['revision']['count']),'极小改动数')
    result=dict(id=row['id'],near=row['near'],count=count,before=str(Fraction(old,len(base|y))),
                name=row['formula'],original_equal=base==y,missing_context=row['unconfirmed_context'])
    if not count:return result
    values=[Fraction(o,n+len(y)-o) for n,o in tally]
    after=set(row['revision']['one']['members'])
    check(tally[len(after),len(after&y)]>0,'见证不属集合')
    return dict(result,minimum=row['revision']['minimum'],best=str(max(values)),worst=str(min(values)),
                exact=tally[len(y),len(y)]>0,subset=any(n==o for n,o in tally),
                cover=any(o==len(y) for n,o in tally),one=str(Fraction(len(after&y),len(after|y))))


def evaluate():
    book=projection_test.load()
    rows=[]
    with Pipe() as pipe:
        for q in book:
            skip=[t['id'] for t in book if set(t['signs'])==set(q['signs'])]
            request=dict(facts=q['signs'],omit=skip)
            p=pipe.call('patient',request)
            refs=set(q['members'])-{''}
            eligible=[]
            for s in p.get('adaptation',{}).get('items',[]):
                check(s['id'] not in skip,'同证未遮挡')
                if 'revision' in s:
                    item=replay(s,refs)
                    item['hit']=s['formula'] in q['formula'].split('或')
                    eligible.append(item)
            rows.append(dict(id=q['id'],conditions=eligible))
    return rows


def assess(rows,threshold):
    n=Counter()
    before=after=minimum=Fraction(0)
    diff=[]
    for r in rows:
        options=[x for x in r['conditions'] if not threshold or x['near']]
        live=[x for x in options if x['count']]
        n['qualify']+=bool(options)
        if not live:continue
        n['answer']+=1
        n['options']+=len(live)
        n['plans']+=sum(x['count'] for x in live)
        n['has_edit']+=any(x['minimum'] for x in live)
        n['all_edit']+=all(x['minimum'] for x in live)
        for label in ('hit','original_equal','exact','subset','cover'):
            n[label]+=any(x[label] for x in live)
        b=max(Fraction(x['before']) for x in live)
        a=max(Fraction(x['best']) for x in live)
        worst=min(Fraction(x['worst']) for x in live)
        before+=b
        after+=a
        minimum+=worst
        n['strictly_improved']+=a>b
        n['strictly_lost']+=a<b
        if a!=b:diff.append([r['id'],str(b),str(a)])
    average=lambda x:round(float(x/n['answer']),6) if n['answer'] else None
    return dict(n,before=average(before),best=average(after),worst=average(minimum),different=diff)


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    p=ap.add_mutually_exclusive_group(required=True)
    p.add_argument('--check',action='store_true')
    p.add_argument('--write',action='store_true')
    p.add_argument('--replay',action='store_true')
    a=ap.parse_args()
    check(sum(1 for _ in cubes())==2048,'任意三元要求')
    data=projection_test.read(REPORT)['records'] if a.check else evaluate()
    check([r["id"] for r in data]==[r['id'] for r in projection_test.load()],'遮蔽题号')
    report=dict(all=assess(data,False),near=assess(data,True),records=data)
    if a.write:modern.store(REPORT,report)
    equal(report,projection_test.read(REPORT),'改方')
    for k in ['all','near']:print(k,report[k])
