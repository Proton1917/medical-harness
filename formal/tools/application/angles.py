"""对冻结的外推药列求方向分布。给证与计分使用不同入口。"""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import product
import json
from math import acos, degrees, sqrt
from pathlib import Path
from statistics import mean
import sys

ROOT=Path(__file__).resolve().parents[3]
sys.path.insert(0,str(ROOT/"formal/tools"))
from application import angle_baseline,angle_cases,directions,dimensions,modern
from verify_solver import check,equal,Pipe

REPORT=ROOT/'formal/application/angles.json'
NAMES=('name','properties','effects','indications')
BASIS=('base','edits','near','exact','relaxed','shared','observed')


@lru_cache(None)
def projections():
    keys,cols,_=dimensions.materia()
    lookup={}
    for (_,_,name),bag in zip(keys,cols):
        fields=defaultdict(set)
        for field,tag in bag:
            fields[dict(pair='properties',effect='effects',indication='indications')[field]].add(tag)
        check(name not in lookup,name)
        lookup[name]=fields
    links=json.loads((ROOT/'solver/data/vector_terms.json').read_text(encoding='utf8'))['links']
    return lookup,{k:v['key'][2] for k,v in links.items()}


@lru_cache(maxsize=18000)
def vector(members,linked):
    lookup,links=projections()
    parts={'name':Counter(members)}
    totals={'name':Counter(members)}
    for key in NAMES[1:]:
        displayed=Counter()
        loss=Counter()
        for m in members:
            row=lookup.get(links.get(m,m) if linked else m,{})
            features=row.get(key)
            if features:displayed.update(('known',v) for v in features)
            else:loss['unavailable',m]+=1
        parts[key]=displayed
        totals[key]=displayed+loss
    return parts,totals


def cosine(a,b):
    if not a or not b:return None
    dot=sum(v*b.get(k,0) for k,v in a.items())
    return dot/sqrt(sum(v*v for v in a.values())*sum(v*v for v in b.values()))


def angles(left,right,linked):
    x,a=vector(tuple(left),linked)
    y,b=vector(tuple(right),linked)
    out={k:cosine(x[k],y[k]) for k in NAMES}
    out['joint']=mean(cosine(a[k],b[k]) for k in NAMES) if left and right else None
    return out


def deg(c):
    return degrees(acos(min(1.,max(0.,c)))) if c is not None else None


def near(x,y):
    return x is y or (x is not None and y is not None and abs(x-y)<1e-12)


@lru_cache(None)
def bound(i,dedup=False):
    if i is None:
        sides,_=angle_baseline.groups(None,False,dedup,'all')
        hist=Counter(angle_baseline.pair_score(x,y) for x,y in angle_baseline.same_pairs(sides))
        q=angle_baseline.order_statistic(hist,90)
    else:q=angle_baseline.training_quantiles(i,dedup=dedup)['bounds']['p90']
    return Fraction(*q['cos2'])


def basis_values(case,label):
    data=case['candidates']
    if label=='near':
        return [x['items'] for x in data['edits'] if x['near']]
    if label in ('edits','base'):
        return [x['items'] for x in data[label]]
    if label not in data:return []
    z=data[label]['minimal']
    def find(u):
        if u<2:return [[]] if u else []
        i,l,h=z['nodes'][u-2]
        return find(l)+[[data[label]['order'][i//2],*v] for v in find(h)]
    out=find(z['root'])
    check(len(out)==int(data[label]['min_count']),label)
    return out


def rounded(values):
    return round(mean(values),7) if values else None


def stats(matrix,addresses,refs,i,thresholds):
    out={}
    for key in (*NAMES,'joint'):
        angles_=[deg(matrix[n][i][key]) for n in addresses]
        present=[v for v in angles_ if v is not None]
        if not present:continue
        wrong=[deg(matrix[n][j][key]) for n in addresses for j in range(len(refs))
               if i!=j and matrix[n][j][key] is not None]
        out[key]=dict(n=len(present),avg=rounded(present),low=round(min(present),7),
                      high=round(max(present),7),wrong=rounded(wrong),mismatches=len(wrong))
        if key=='name':
            lo,hi=min(present),max(present)
            for gate,limit in zip(['standard','dedup'],thresholds):
                cut=deg(sqrt(float(limit)))
                out[key][gate]=[int(lo<=cut+1e-9),int(hi<=cut+1e-9)]
    return out


def groups(rows):
    h={r['id']:r for r in angle_cases.read('history_reference.json')}
    t={r['id']:r for r in angle_cases.read('modern_textbook.json')['rows']}
    for group in ('四门','H1','旧案','教材','旧案去疑','旧案制品另读'):
        selected=[r for r in rows if r['cohort']==group or
                  (group.startswith('旧案') and r['cohort']!='教材' and (group!='旧案去疑' or r['id']!='C05'))]
        data=t if group=='教材' else h
        field='comparable' if group=='旧案制品另读' else 'members'
        yield group,selected,[[v for v in data[r['id']][field] if v] for r in selected]


def score(group,records,refs,pipe):
    index={}
    addresses=defaultdict(list)
    for i,r in enumerate(records):
        for k in BASIS:
            for items in basis_values(r,k):
                order=tuple(items)
                addresses[i,k].append(index.setdefault(order,len(index)))
    left=[list(a) for a in index]
    results=[dict(id=r['id']) for r in records]
    for linked in (False,True):
        if linked and group not in ('教材','旧案'):continue
        table=pipe.call('angle',dict(left=left,right=refs,matrix=True,alignment='linked' if linked else 'exact'))
        check(len(table)==len(left),group)
        for row,source in zip(table,left):
            check(len(row)==len(refs),group)
            for cell,label in zip(row,refs):
                expected=angles(source,label,linked)
                check(cell.keys()==expected.keys() and all(near(x,cell[k]) for k,x in expected.items()),
                      '向量差异',group,source,label,expected,cell)
        for i,r in enumerate(records):
            thresholds=[bound(r['id'] if group=='教材' else None,d) for d in (False,True)]
            results[i]['linked' if linked else 'exact']={k:stats(table,addresses[i,k],refs,i,thresholds)
                for k in BASIS if addresses[i,k]}
    return results


def aggregate(rows,align):
    out={}
    for k in BASIS:
        chosen=[r[align][k] for r in rows if k in r[align]]
        result=dict(available=len(chosen),abstain=len(rows)-len(chosen))
        for axis in (*NAMES,'joint'):
            views=[x[axis] for x in chosen if axis in x]
            if not views:continue
            summary={t:rounded([v[t] for v in views if v[t] is not None]) for t in ('avg','low','high','wrong')}
            if axis=='name':
                for read in ('standard','dedup'):
                    summary[read]=[sum(r[read][j] for r in views) for j in range(2)]
            result[axis]=dict(summary,n=len(views),plans=sum(x['n'] for x in views))
        out[k]=result
    return out


def families(pipe):
    values=defaultdict(list)
    for cohort,ident,label,query in directions.cases():
        actual=pipe.call('directions',query)
        directions.compare(directions.query(query),actual)
        limit=bound(ident if cohort=='教材' else None)
        for kind in ('all','minimal'):
            profile=actual[kind]
            n=int(profile['count'])-int(profile['undefined'])
            if not n:continue
            v=actual['reference_norm2']
            score=[(Fraction(b*b,a*v),int(c)) for a,b,c in profile['distribution'] if a and v]
            check(sum(c for _,c in score)==n,'分母')
            row=dict(id=ident,n=str(n),best=round(profile['best']['degrees'],7),
                     worst=round(profile['worst']['degrees'],7),within=str(sum(c for s,c in score if s>=limit)),
                     avg=round(sum(deg(sqrt(float(s)))*(c/n) for s,c in score),7))
            key='教材' if cohort=='教材' else '旧案'
            values[key+'/'+label+'/'+kind].append(row)
    return dict(values)


def collect():
    rows=angle_cases.read('angle_predictions.json')
    result={}
    with Pipe() as pipe:
        for group,selected,ref in groups(rows):
            print(group,len(selected),flush=True)
            result[group]=score(group,selected,ref,pipe)
        counted=families(pipe)
    return result,counted


def totals(data,counts):
    summary={k:{a:aggregate(rows,a) for a in ('exact','linked') if a in rows[0]} for k,rows in data.items()}
    bounds={k:dict(n=len(rows),count=str(sum(int(r['n']) for r in rows)),
        avg=rounded([r['avg'] for r in rows]),best=rounded([r['best'] for r in rows]),worst=rounded([r['worst'] for r in rows]),
        some=sum(int(r['within'])>0 for r in rows),every=sum(int(r['within'])==int(r['n']) for r in rows),
        share=rounded([int(r['within'])/int(r['n']) for r in rows])) for k,rows in counts.items()}
    return dict(groups=summary,bounds=bounds,data=data,counts=counts)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    mode=parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--check',action='store_true')
    mode.add_argument('--replay',action='store_true')
    mode.add_argument('--write',action='store_true')
    mode.add_argument('--case')
    a=parser.parse_args()
    if a.case:
        q=json.loads(a.case)
        print(json.dumps(angles(q['left'],q['right'],q.get('alignment')=='linked'),ensure_ascii=False))
        return
    if a.check:
        old=angle_cases.read(REPORT.name)
        new=totals(old['data'],old['counts'])
    else:new=totals(*collect())
    if a.write:modern.store(REPORT,new)
    equal(new,angle_cases.read(REPORT.name),'夹角')
    for cohort in ('旧案','教材'):
        print(cohort)
        for x in BASIS:
            r=new['groups'][cohort]['exact'][x];print(x,r.get('name'),r.get('joint',{}).get('avg'))

if __name__=='__main__':main()
