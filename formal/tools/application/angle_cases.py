"""先用病历输入产生药列，再把原列交给单独的夹角计算；同题和同表现组不得参与检索。"""
import argparse
from collections import Counter
import json
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[3]
sys.path.insert(0,str(ROOT/"formal/tools"))
from verify_solver import Pipe,check,equal
from application import modern

DATA=ROOT/"formal/application"
PREDICT=DATA/"angle_predictions.json"

def read(file):
    return json.loads((DATA/file).read_text(encoding="utf8"))


def menu(d):
    """只传回闭包与选择所需的图、极小组、已触发制本和改变量，不带参照方。"""
    versions=[]
    for k,v in d.get('plans',{}).get('versions',{}).items():
        if v['status']=='有据':
            versions.append(dict(key=k,items=v['ingredients'],changed=v['changed']))
    guides,edits=[],[]
    for v in d.get('adaptation',{}).get('items',[]):
        if 'revision' not in v or v['revision']['count']==0:continue
        rev=v['revision']
        guides.append(dict(id=v['id'],near=v['near'],items=v['members']))
        z=rev['changes']['common']
        order=rev['changes']['order']
        def convert(u):
            if u<2:return [[]] if u else []
            j,l,h=z['family']['nodes'][u-2]
            return convert(l)+[[order[j//2],*tail] for tail in convert(h)]
        toggles=convert(z['family']['root'])
        check(len(toggles)==int(z['count']),'改列群数')
        for steps in toggles:
            delta=set(steps)
            out=[x for x in v['members'] if x not in delta]+sorted(delta-set(v['members']))
            edits.append(dict(id=v['id'],near=v['near'],items=out))
    answer=dict(versions=versions,base=guides,edits=edits)
    def save(label,s):
        if not s or not s['common']['root']:return
        cert=s['certificate']
        nodes=[]
        remap={0:0,1:1}
        def visit(u):
            if u not in remap:
                j,l,h=cert['nodes'][u-2]
                new=[j,visit(l),visit(h)]
                remap[u]=2+len(nodes)
                nodes.append(new)
            return remap[u]
        root=visit(s['common']['root'])
        answer[label]=dict(order=s['order'],root=root,nodes=nodes,count=s['common']['all_count'],
                           minimal=s['common']['family'],min_count=s['common']['count'])
    plans=d.get('ingredients',{}).get('solutions',{})
    for key in ('exact','relaxed'):
        save(key,plans.get(key,{}).get('answer'))
    profile=d.get('profiles',{})
    for key in ('shared','observed'):
        save(key,profile.get(key,{}).get('answer'))
    save('properties',profile.get('formulation',{}).get('exact',{}).get('answer'))
    return answer


def inputs():
    history=read('history_input.json')
    check(len(history)==len({p['group'] for p in history})==120,'病组')
    for r in history:yield r['cohort'],r['id'],dict(facts=r['facts'])
    table=[(t['id'],t['signs']) for t in read('modern_textbook.json')['rows']]
    for i,signs in table:
        omit=[j for j,u in table if set(u)==set(signs)]
        yield '教材',i,dict(facts=signs,omit=omit)


def run():
    records=[]
    with Pipe() as pipe:
        for cohort,i,q in inputs():
            try:
                d=pipe.call('patient',q)
                if 'comparisons' in d:
                    check(all(j['id'] not in q.get('omit',[]) for kind in ('near','full','opposed')
                              for j in d['comparisons']['textbook'][kind]),'同题泄漏')
                records.append(dict(cohort=cohort,id=i,candidates=menu(d)))
            except Exception:
                print('核对未通过',cohort,i,flush=True)
                raise
            if len(records)%40==0:print(len(records),flush=True)
    return records


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    g=p.add_mutually_exclusive_group(required=True)
    g.add_argument('--freeze',action='store_true')
    g.add_argument('--replay',action='store_true')
    g.add_argument('--check',action='store_true')
    a=p.parse_args()
    rows=read(PREDICT.name) if a.check else run()
    if a.freeze:modern.store(PREDICT,rows)
    equal(rows,read(PREDICT.name),'逐案预测')
    equal([[c,i] for c,i,_ in inputs()],[[x['cohort'],x['id']] for x in rows])
    for c in sorted(set(r['cohort'] for r in rows)):
        group=[r['candidates'] for r in rows if r['cohort']==c]
        print(c,len(group),Counter(k for d in group for k,v in d.items() if v))
