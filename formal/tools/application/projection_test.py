"""H6。逐题遮住同表现行，按整方极小族计算药名集可恢复界。"""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
import json
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[3]
sys.path.insert(0,str(ROOT/"formal/tools"))
from verify_solver import Pipe,check,equal
from application import modern,principles

DATA=ROOT/"formal/application"
REPORT=DATA/"projection_test.json"
FIELDS=("literal","localized","unassisted","ingredients","loose","shared","observed","properties")
def read(path):
    return json.loads(path.read_text(encoding='utf8'))


def range_of(out,ref):
    """按选入项数保留与参照交集的最大与最小值，不展开每个成员。"""
    if not out:return dict(count=0)
    answer=out['common']
    z=answer['family']
    order=out['order']
    table=[Counter(),Counter({(0,0):1})]
    for k,lo,hi in z['nodes']:
        check(k%2==1,'非选择位置')
        increment=int(order[k//2] in ref)
        counts=table[lo].copy()
        for (n,j),v in table[hi].items():counts[n+1,j+increment]+=v
        table.append(counts)
    rows=table[z['root']]
    total=sum(rows.values())
    check(total==int(answer['count']) and total>=0,'极小族计数')
    if answer['minimal'] is not None:
        check(Counter((len(a),len(set(a)&ref)) for a in answer['minimal'])==rows,'极小族展开差异')
    if not rows:return dict(count=0)
    check((0,0) not in rows,'空方案不得充当作答')
    size=min(n for n,_ in rows)
    check(size==answer['size'],'最短组数')
    values=[Fraction(j,n+len(ref)-j) for n,j in rows]
    return dict(count=total, shortest=size, maximum=max(n for n,_ in rows),
                exact=bool(rows[len(ref),len(ref)]),
                subset=any(n==j for n,j in rows),superset=any(j==len(ref) for _,j in rows),
                any=any(j>0 for _,j in rows),all=all(j>0 for _,j in rows),
                high=str(max(values)),low=str(min(values)),edit=min(n+len(ref)-2*j for n,j in rows))


def fold(pipe,case,pool):
    members=set(case['members'])-{''}
    ident=case['id']
    labels=set(case['formula'].split('或'))
    omit=[r['id'] for r in pool if set(r['signs'])==set(case['signs'])]
    q=dict(facts=case['signs'],omit=omit,adapt=False)
    r=pipe.call('patient',q)
    check(r['record']['facts']==q['facts'],ident,'输入表')
    row=dict(id=ident,omit=omit,status=r['status'],reference=len(members))
    if 'reasoning' not in r:
        for field in FIELDS: row[field]=dict(count=0)
        return row
    lib=r['reasoning']['library']['result']
    check(all(a['id'] not in omit for k in ['full','near','opposed'] for a in r['comparisons']['textbook'][k]),
          ident,'整案泄漏')
    check(all(int(i) not in omit for i in r['profiles']['rows']),ident,'近案泄漏')
    for k,v in r['comparisons']['mapping'].items():
        check(set(omit)<=set(v['query']['omit']),k,ident)
    names=read(ROOT/'solver/data/patient.json')['interpret_names']
    for field,results in [
        ('literal',{names.get(k,k) for k in lib['textual']['possible']}),
        ('localized',{v['name'] for v in r['plans']['versions'].values() if v['status']=='有据'})]:
        row[field]=dict(count=len(results),exact=bool(results&labels),subset=bool(results) and results<=labels,
                        superset=labels<=results,names=sorted(results))
    a=r['ingredients']
    strict=pipe.call('synthesis',dict(facts=a['query']['facts'],assumptions=[],loosen=False))
    for field,v in [('unassisted',strict.get('exact')),('ingredients',a['solutions'].get('exact')),
                    ('loose',a['solutions'].get('relaxed')),
                    ('shared',r['profiles'].get('shared')),('observed',r['profiles'].get('observed')),
                    ('properties',r['profiles'].get('formulation',{}).get('exact'))]:
        row[field]=range_of(v['answer'] if v else None,members)
    check(row['shared']['count']<=row['observed']['count']<=row['properties']['count'],ident,'子菜单极小族')
    return row


def metrics(rows):
    out={}
    for field in FIELDS:
        present=[r[field] for r in rows if r[field]['count']]
        d=dict(available=len(present),abstain=len(rows)-len(present),
               total=sum(v['count'] for v in present),single=sum(v['count']==1 for v in present),
               max_count=max((v['count'] for v in present),default=0))
        for k in ('exact','subset','superset','any','all'):
            if any(k in x for x in present):d[k]=sum(bool(x.get(k)) for x in present)
        if present and 'high' in present[0]:
            for k in ('high','low','edit'):
                d[k]=round(float(sum(Fraction(x[k]) for x in present)/len(present)),6)
        out[field]=d
    return out


def load():
    rows=read(DATA/'modern_textbook.json')['rows']
    check(len(rows)==200,'题数')
    return rows


def run():
    many=load()
    with Pipe() as pipe:
        results=[]
        for i,case in enumerate(many):
            results.append(fold(pipe,case,many))
            if (i+1)%25==0:print(i+1,flush=True)
    return results


def verify(rows):
    many=load()
    check(len(many)==len(rows),'题数')
    for q,r in zip(many,rows):
        check(q['id']==r['id'] and r['omit']==[x['id'] for x in many if set(x['signs'])==set(q['signs'])],'遮蔽')
        check(len(set(q['members'])-{''})==r['reference'],'参照分母')
    common=[r for r in rows if r['shared']['count']]
    return dict(all=metrics(rows),same_scope=metrics(common),records=rows)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    g=parser.add_mutually_exclusive_group(required=True)
    g.add_argument('--write',action='store_true')
    g.add_argument('--check',action='store_true')
    g.add_argument('--replay',action='store_true')
    a=parser.parse_args()
    value=verify(read(REPORT)['records'] if a.check else run())
    if a.write:modern.store(REPORT,value)
    equal(value,read(REPORT),'H6')
    for k,v in value['all'].items():print(k,v)
    print('同可答范围', {k:value['same_scope'][k] for k in ('shared','observed','properties')})
