"""只给首录诊和预定的来源范围。以原药列揭示前固定的各位置权重求方向最接近的全部药列。"""
import argparse
from collections import Counter,defaultdict
from fractions import Fraction
from functools import lru_cache
import json
import math
from pathlib import Path
from statistics import mean,median
import sys

ROOT=Path(__file__).resolve().parents[3]
sys.path.insert(0,str(ROOT/'formal/tools'))
from application import angles,angle_cases,modern,directions
from verify_solver import Pipe,check,equal

RESULT=ROOT/'formal/application/extrapolate_results.json'

@lru_cache(None)
def subjects(source,alternate):
    if source=='history':
        data=angle_cases.read('history_input.json')
        col='comparable' if alternate else 'members'
        labels={r['id']:r[col] for r in angle_cases.read('history_reference.json')}
    else:
        data=angle_cases.read('modern_textbook.json')['rows']
        labels={r['id']:[k for k in r['members'] if k] for r in data}
    return [(r['id'],frozenset(r.get('facts',r.get('signs'))),r.get('book'),labels[r['id']]) for r in data]


def opposite(t):return t[1:] if t.startswith('!') else '!'+t


def weights(rows,visible,omit,book,prior):
    evidence=Counter()
    veto={opposite(t) for t in visible}
    score={}
    for i,s,b,members in rows:
        if i==omit or visible==s or (book and book==b):continue
        if not prior and (veto&s or not visible&s):continue
        w=Fraction(1,len(members))
        if not prior:w*=Fraction(len(visible&s),len(visible|s))**2
        value=int(w*1000000)
        if value:
            score[str(i)]=value
            evidence.update({k:v*value for k,v in Counter(members).items()})
    return dict(evidence),score


def best_check(row):
    if 'optimum' not in row:return
    weight=row['weights']
    out=row['optimum']
    scores={}
    for z in out['by_size']:
        n=z['k']
        max_dot=int(z['dot'])
        check(n and n==len(z['witness'])==len(set(z['witness'])) and n not in scores,'按味数读回')
        check(max_dot==sum(weight.get(k,0) for k in z['witness']),'点积')
        scores[n]=Fraction(max_dot**2,n)
    maximum=max(scores.values())
    first=out['best']
    check([k for k,v in scores.items() if v==maximum]==first['sizes'],'角度极值')
    check(Fraction(*map(int,first['cos2']))==maximum/sum(v*v for v in weight.values()),'余弦平方')
    selected=set(first['witness'])
    p=row['constraints']
    for w in p['worlds']:
        check(all(any(set(b)<=selected for b in blocks) for blocks in w['needs'].values()),'目标覆盖')
        check(not any(set(b)<=selected for b in p['blocks']+w['blocks']),'整组排除')


def compact(out):
    z=out['optimum']['graph']
    seen={0,1}
    root=out['optimum']['best']['root']
    seen.add(root)
    for j in range(len(z['nodes'])+1,1,-1):
        if j in seen:seen.update(z['nodes'][j-2][1:])
    taken={j:i for i,j in enumerate(sorted(seen))}
    return dict(order=z['order'],root=taken[root],nodes=[
        [k,taken[l],taken[h]] for j,(k,l,h) in enumerate(z['nodes'],2) if j in seen])


def distribution(graph,reference):
    result=directions.query(dict(family=graph,reference=reference))['all']
    return dict(count=result['count'],high=round(result['worst']['degrees'],7),
                low=round(result['best']['degrees'],7))


def similarity(pred,gold):
    a=Counter(pred);b=Counter(gold)
    return Fraction(sum(v*b[k] for k,v in a.items())**2,
        sum(v*v for v in a.values())*sum(v*v for v in b.values()))


def angle(x):return math.degrees(math.acos(math.sqrt(float(x))))


def trial(pipe,source,alternate=False,whole=False,prior=False):
    rows=subjects(source,alternate)
    by_id={str(i):m for i,_,_,m in rows}
    answers=[]
    for i,signs,b,reference in rows:
        options=dict(sources=[source],alternate=alternate,prior=prior,omit=[i],books=[b] if whole else [])
        q=dict(facts=sorted(signs),options=options)
        raw=pipe.call('extrapolate',q)
        evidence,score=weights(rows,signs,i,b if whole else None,prior)
        check(raw['weights']==evidence and {x['id']:x['weight'] for x in raw['direction']['terms']}==score,source,i,'先例遮蔽')
        best_check(raw)
        x=dict(id=i,book=b,contributors=len(score),status=raw['status'])
        if raw['direction']['nearest']:
            ids=[a.split('/',1)[1] for a in raw['direction']['nearest']]
            x['reference_ids']=ids
            original=[by_id[k] for k in ids]
            x['base']=round(mean(angle(similarity(y,reference)) for y in original),7)
        if 'optimum' in raw:
            target=raw['optimum']['best']
            predicted=target['witness']
            lengths=sorted(len(term['members']) for term in raw['direction']['terms'])
            typical=lengths[(len(lengths)-1)//2]
            preserved=min(raw['optimum']['by_size'],key=lambda t:(abs(t['k']-typical),t['k']))
            sized=preserved['witness']
            bound=distribution(compact(raw),reference)
            check(bound['count']==target['count'],i,'全部并列')
            similarity2=similarity(predicted,reference)
            threshold=angles.bound(i if source=='textbook' else None)
            theta=angle(similarity2)
            wrong=[angle(similarity(predicted,v)) for j,_,_,v in rows if j!=i]
            x.update(chosen=predicted,k=len(predicted),possible=raw['legal']['common']['all_count'],
                     projected=round(target['degrees'],7),actual=round(theta,7),
                     inside=similarity2>=threshold,low=bound['low'],high=bound['high'],tied=target['count'],
                     wrong=round(mean(wrong),7),reference_size=len(reference))
            x['sized']=dict(center=typical,k=len(sized),items=sized,
                            actual=round(angle(similarity(sized,reference)),7),
                            wrong=round(mean(angle(similarity(sized,v)) for j,_,_,v in rows if j!=i),7))
            check(x['low']-1e-6<=theta<=x['high']+1e-6,i)
        answers.append(x)
    return answers


def describe(items):
    source=[x for x in items if x.get('contributors')]
    live=[x for x in items if 'chosen' in x]
    result=dict(total=len(items),source=len(source),available=len(live),abstain=len(items)-len(live))
    if live:
        result['sized']={k:round(mean(r['sized'][k] for r in live),6) for k in ('actual','wrong','k')}
        for attr in ['low','high','base','projected','actual','wrong','k','reference_size']:
            result[attr]=round(mean(x[attr] for x in live),6)
        result.update(median=round(median(x['actual'] for x in live),6),within=sum(x['inside'] for x in live),
            ties=sum(int(x['tied'])>1 for x in live),smaller=sum(x['actual']<x['base'] for x in live),
            larger=sum(x['actual']>x['base'] for x in live),max_k=max(x['k'] for x in live))
    return result


def summary(arms):
    results={k:describe(t) for k,t in arms.items()}
    controls={}
    for a,b in [('history','prior'),('history','book'),('history','alternate'),('textbook','textbook_prior')]:
        ids={r['id'] for r in arms[a] if 'chosen' in r}&{r['id'] for r in arms[b] if 'chosen' in r}
        controls[f'{a}/{b}']={k:describe([r for r in arms[k] if r['id'] in ids]) for k in (a,b)}
    return dict(results=results,controls=controls,arms=arms)


def run(pipe):
    arms={}
    for name,args in [('history',{}),('alternate',dict(alternate=True)),('book',dict(whole=True)),
                      ('prior',dict(prior=True)),('textbook',{}),('textbook_prior',dict(prior=True))]:
        arms[name]=trial(pipe,'textbook' if name.startswith('textbook') else 'history',**args)
        print(name,describe(arms[name]),flush=True)
    return arms


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    op=parser.add_mutually_exclusive_group(required=True)
    op.add_argument('--check',action='store_true')
    op.add_argument('--write',action='store_true')
    op.add_argument('--replay',action='store_true')
    a=parser.parse_args()
    if a.check:
        arms=angle_cases.read(RESULT.name)['arms']
        for k,rows in arms.items():
            sample=subjects('textbook' if k.startswith('textbook') else 'history',k=='alternate')
            check(len(rows)==len(sample),k)
            for row,(i,_,_,ref) in zip(rows,sample):
                check(i==row['id'],k,i)
                if 'chosen' in row:
                    check(abs(angle(similarity(row['chosen'],ref))-row['actual'])<=1e-6,k,i)
                    check(abs(angle(similarity(row['sized']['items'],ref))-row['sized']['actual'])<=1e-6,k,i)
        print('方向组',sum(map(len,arms.values())))
    else:
        with Pipe() as client:arms=run(client)
    data=summary(arms)
    if a.write:modern.store(RESULT,data)
    equal(data,angle_cases.read(RESULT.name),'方向外推')
