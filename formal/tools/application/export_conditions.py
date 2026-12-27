"""从首题独立原型抽取输入域、条件、释读差异与原文分项。没有病例推理结果。"""
import argparse
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0,str(ROOT/"formal/tools"))
from application import paths, engine, examples, materia
from application.diagram import require


def stage(phase, refs):
    flags = tuple(paths.OPTIONS)
    # 同一条规则至多有一组互斥的异读。逐开关比较，只存差异。
    seventh = [k for k in flags if k.startswith("第七注")]
    full = tuple(t for t in flags if t not in seventh and t!="渴甚不接渴")
    union = paths.build(phase, full)
    base = paths.build(phase)
    variants = {opt:paths.build(phase,(opt,)) for opt in flags}
    profiles = {s:paths.build(phase,full,s) for s in engine.SCHOOLS}
    for profile in [base,union,*variants.values()]:
        refs.update(profile["sources"])
    def rows(profile):
        return {(tuple(profile["links"][int(k[4:])-1]) if k.startswith('link') else k): r
                for k,r in profile['rules'].items() if r['kind']!='决定投影' and k!='noAction'}
    plain = rows(base)
    delta = {k:rows(v) for k,v in variants.items()}
    rules = []
    for k, r in rows(union).items():
        entry = dict(schools=[s for s,v in profiles.items() if k in rows(v)])
        if isinstance(k,tuple):
            entry['link'] = k
        else:
            entry['id'] = k
        entry['rule']=plain.get(k,r)
        if k not in plain:
            on = [opt for opt,v in delta.items() if k in v]
            require(len(on)==1, '启用条件不唯一')
            entry['if']=on[0]
        else:
            off = [opt for opt,v in delta.items() if k not in v]
            if off:
                entry['unless']=off
            change = {t:v[k]['any'] for t,v in delta.items() if k in v and plain[k]!=v[k]}
            if change:
                require(all(dict(plain[k],any=terms)==delta[t][k] for t,terms in change.items()),
                        ('除前件外另有变化',k))
                entry['read']=change
        if k in union['plans']:
            entry['plan']=union['plans'][k]
            entry['name']=paths.VERSIONS[k][2] if k in paths.VERSIONS else (
                '银翘散' if k in {'nextY','lessY'} else k)
        rules.append(entry)
    return dict(rules=rules, empty=base['rules']['noAction'] | {'any':[]})


def generate():
    refs={}
    stages={p:stage(p,refs) for p in ('初诊','复察')}
    config=dict(options=paths.OPTIONS, exclusive=[[t for t in paths.OPTIONS if t.startswith('第七注')]],
        schools=list(engine.SCHOOLS), joint='joint', first='初诊', stages=stages, sources=refs,
        binding={k:engine.CONDITIONS for k in ('WB','joint')}, previous=engine.PREVIOUS,
        versions=paths.VERSIONS, methods={'WB100':materia.WARM,'WB103':materia.COOL},
        forwarding={'Wsite':'太阴','!恶寒':'不恶寒','口渴':'渴'},
        changes={'WB103':dict(trigger='W4Y',intact='WYbase',group='加减',
                              excluded='方名有据，原列须按所见另查加减',pending='方名有据，是否照原列未定')},
        after={'WB103':dict(trigger='W5name', tests=['W5Y','W5less'], field='fifth',
            decision={'lessY':'第五条有减制依据，幅度未定','nextY':'第五条有转方依据，仍须另核制法与加减'},
            otherwise='第五条指向银翘散，减制与否未定')},
        limits='制本比对、主列重复和甘草四对检索。药物所指、累计实服、风险与疗效未由此确定。')
    inputs={p:{k:paths.domain_kind(k) for k in paths.build(p)['inputs']} for p in stages}
    inputs['amounts']=paths.source_refs("S196.4,7,14 W118.4,5")
    return {'conditions':config,'inputs':inputs,'examples':examples.cases()}


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check',action='store_true')
    args=parser.parse_args()
    for name,d in generate().items():
        path=ROOT/'solver/data'/(name+'.json')
        encoded=json.dumps(d,ensure_ascii=False,indent=2)+'\n'
        if not args.check:
            path.write_text(encoded,encoding='utf8')
        require(path.read_text(encoding='utf8')==encoded,name+' 条文、顺序或输入不符')
        print(name,len(encoded))
