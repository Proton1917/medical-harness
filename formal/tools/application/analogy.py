"""H2 已揭示材料上的事后检索。先在同诊签名上比较，再查原选和有条件的药位差。"""
import argparse
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0,str(ROOT/'formal/tools'))
from application import external as h
DATA = ROOT/'solver/data/analogy.json'


def build():
    inputs, answers, drugs = map(h.indexed, ('input','answer','drugs'))
    source = h.read('source')
    sh = (ROOT/'corpus/伤寒杂病论.txt').read_text(encoding='utf8').splitlines()
    wb = (ROOT/'corpus/温病条辨.txt').read_text(encoding='utf8').splitlines()
    signs = json.loads((ROOT/'solver/data/inputs.json').read_text(encoding='utf8'))['初诊']
    eligible = [k for k,v in signs.items() if v in ('四诊','病类','切','时相')]
    profiles, cases = {}, {}
    for k,row in inputs.items():
        a = answers[k]
        terms = h.words(row['观察签名']) | h.words(row['病类签名'])
        h.ensure(all(x.lstrip('!') in eligible for x in terms), k)
        profiles[k] = dict(facts=sorted(terms),group='C' if 'C' in a['层'] else 'R',
                           removal=a['判读'] if a['取名']=='排' else None)
        d = drugs.get(k)
        originals = [r for r in source if r['案号']==k]
        references = [int(r['全书段']) for r in originals
                      if any(word in r['原段'] for word in a['选择原句'].split('|'))]
        cases[k] = dict(当诊=row['当诊'],病类原词=row['病类原词'],书号=a['书号'],篇题=originals[0]['篇题'],
                        决定=a['决定'],原选=a['选择原句'],方名=sorted(h.words(a['方名'])),取名=a['取名'],
                        选择段=references,药位=d)
    versions = []
    for code,(base,slots) in h.VERSIONS.items():
        raw = (wb if code[:2]=='WB' else sh)[int(code[2:])-1].split('　')
        h.ensure(len(raw)==len(slots),code)
        versions.append(dict(code=code,base=base,slots=dict(zip(slots,raw))))
    branches=[dict(path=p,base=('白虎汤' if name=='禁白虎汤' else name),ban=name=='禁白虎汤',
                   needs=sorted(h.words(scope)|h.words(other))) for p,name,scope,other in h.branches()]
    branches.extend(dict(path=label,base='桂枝汤',ban=True,needs=needs)
                    for label,needs in [('伤寒15',['太阳病','下后','!气上冲']),
                        ('伤寒16脉',['脉浮紧','发热','!汗出']),('伤寒17',['酒客病'])])
    case03=next(r['原段'] for r in source if r['案号']=='A03' and r['全书段']=='59')
    edits=[dict(base='桂枝汤',case='A03',path=['伤寒13'],needs=['鼻鸣','干呕'],add=['光杏仁'],
                source='1087/59',quote=case03.split('繼用')[0],limit='原医解释，按鼻鸣干呕同见试读。未证明两症足以转用。')]
    for needs,add,quote in [(['咳'],['杏仁'],'咳者，加杏仁利肺氣；'),
                             (['胸膈闷'],['藿香','郁金'],'胸膈悶者，加藿香三錢、鬱金三錢：護膻中；'),
                             (['渴甚'],['花粉'],'渴甚者，加花粉；'),
                             (['项肿','咽痛'],['馬勃','元參'],'項腫咽痛者，加馬勃、元參，')]:
        h.ensure(quote in wb[103], quote)
        edits.append(dict(base='银翘散',case=None,path=[r['path'] for r in branches if r['base']=='银翘散'],
                          needs=needs,add=add,source='WB104',quote=quote,
                          limit='吴氏原方后单支。对变方继续沿用属假说，异名、制法、剂量、并用与风险须另核。'))
    quote='衄者，去芥穗、豆豉，加白茅根三錢、側柏炭三錢、梔子炭三錢；'
    h.ensure(quote in wb[103],quote)
    edits.append(dict(base='银翘散',case=None,path=[r['path'] for r in branches if r['base']=='银翘散'],
                      needs=['衄'],add=['白茅根','側柏炭','梔子炭'],remove=['芥穗','豆豉'],
                      source='WB104',quote=quote,limit='衄后不作当下衄。淡豆豉待核，未核齐去味时不拆取加味。'))
    return dict(full='列',pools={'C':'近案','R':'另收审方案'},allowed=eligible, implications={'自汗':'汗出','大汗':'汗出'}, profiles=profiles,
                cases=cases, versions=versions, branches=branches, edits=edits,
                notice='H2 事后检索。按同诊签名，方名、处方与后诊不参与排序。另收审方案按方名富集。')


def closure(facts,data):
    result=set(facts)
    h.ensure(all(x.removeprefix('!') in data['allowed'] for x in result),'只接受初诊签名')
    while True:
        new={b for a,b in data['implications'].items() if a in result}-result
        if not new:break
        result.update(new)
    h.ensure(all(h.neg(x) not in result for x in result),'当诊输入正反相抵')
    return result


def assess(needs,facts,data):
    missing,opposed=[],[]
    for x in sorted(needs):
        if any(h.neg(y) in facts for y in closure([x],data)):opposed.append(x)
        elif x not in facts:missing.append(x)
    return dict(未给=missing,明反=opposed,齐备=not missing and not opposed)


def retrieve(data,facts):
    pools={'C':{},'R':{}}
    excluded, unknown, dominated = {}, [], {}
    for k,r in data['profiles'].items():
        if r['removal']:
            excluded[k]=r['removal']
            continue
        seen=closure(r['facts'],data)
        opposite=sorted(x for x in facts if h.neg(x) in seen)
        if opposite:
            excluded[k]=opposite
        elif seen & facts:
            pools[r['group']][k]=seen
        else:
            unknown.append(k)
    winners=[]
    for group in ('C','R'):
        fields=pools[group]
        matches=[]
        for k,seen in fields.items():
            better=sorted(j for j,other in fields.items() if facts&seen < facts&other)
            if better:
                dominated[k]=better
            else:
                matches.append(dict(案号=k,同证=sorted(seen&facts),原案未记=sorted(facts-seen),本诊未给=sorted(seen-facts)))
        winners.append(sorted(matches,key=lambda x:x['案号']))
    return dict(近案=winners[0],另收审方案=winners[1],排除=excluded,未共享=sorted(unknown),同证被包含=dominated)


def disclose(data,facts,row):
    k = row['案号']
    case = data['cases'][k]
    row.update(case)
    d=case['药位']
    observed, extra = {}, []
    if d:
        for token in d['药位'].split():
            if token=='.':continue
            raw,sep,code = token.partition(':')
            if sep:observed[code.lstrip('?')]=(raw,code.startswith('?'))
            else:extra.append(raw)
    delta={}
    for v in data['versions']:
        if not d or v['base'] not in case['方名']:continue
        aligned,uncertain={},[]
        for pos,orig in v['slots'].items():
            slot,trial=observed.get(pos,(None,False))
            aligned[pos]=[orig,slot]
            if slot and (trial or not slot.startswith(orig.split('（')[0])):uncertain.append(pos)
        delta[v['code']]=dict(原位与案位=aligned,待核身份=sorted(uncertain),列外或待核=sorted(extra),
                              全列未见或待核=sorted(set(aligned)-set(observed)) if d['明细']=='列' else None)
    row['制本差值']=delta
    paths={b['path']:dict(禁例=b['ban'],**assess(b['needs'],facts,data)) for b in data['branches'] if b['base'] in case['方名']}
    trial=[]
    for edit in data['edits']:
        if edit['base'] not in case['方名'] or edit['case'] not in (None,k):continue
        tested=assess(edit['needs'],facts,data)
        supports=[p for p in edit['path'] if paths[p]['齐备']]
        blocked=[p for p,v in paths.items() if v['禁例'] and v['齐备']]
        ok = bool(supports and tested['齐备'] and not blocked and d and d['明细']=='列')
        raw=[token.partition(':')[0] for token in d['药位'].split()] if d else []
        present=[a for a in edit['add'] if any(a in t.split('（')[0] for t in raw)]
        missing=[a for a in edit.get('remove',[]) if a not in [t.split('（')[0] for t in raw]]
        ok=ok and not missing
        trial.append(dict(去味未核齐=missing,试去药位=edit.get('remove',[]) if ok else None,依据=edit['source'],原句=edit['quote'],前件=edit['needs'],核对=tested,
                          基方支=supports,禁例支=blocked,原案已见=present,
                          试加药位=[a for a in edit['add'] if a not in present] if ok else None,边界=edit['limit']))
    row['本诊复核']=dict(各支=paths,加减=trial)


def query(data,facts):
    known=closure(facts,data)
    result=retrieve(data,known)
    for r in result['近案']+result['另收审方案']:disclose(data,known,r)
    return dict(说明=data['notice'],本诊=sorted(known),**result)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--export',action='store_true')
    parser.add_argument('--check',action='store_true')
    parser.add_argument('facts',nargs='*')
    args=parser.parse_args()
    data=build()
    if args.export:DATA.write_text(json.dumps(data,ensure_ascii=False,indent=2)+'\n',encoding='utf8')
    if args.check:
        h.ensure(json.loads(DATA.read_text(encoding='utf8'))==data,'回读差异')
        for p in data['profiles'].values():
            known=closure(p['facts'],data)
            a=retrieve(data,known)
            h.ensure(sum(map(len,a.values()))==len(data['profiles']),'遗漏案组')
            blinded=dict(profiles=data['profiles'],allowed=data['allowed'],implications=data['implications'])
            h.ensure(retrieve(blinded,known)==a,'检索混入后验资料')
        trials=h.audit(h.indexed('drugs'),h.indexed('answer'))
        for k,versions in trials.items():
            row={'案号':k}
            disclose(data,set(),row)
            for code,m in row['制本差值'].items():
                h.ensure(all(versions[code][field]==value for field,value in m.items()),(k,code))
        print('H2 同诊签名',len(data['profiles']),'药列回代',len(trials),'逐本对读',sum(map(len,trials.values())))
    elif not args.export: print(json.dumps(query(data,args.facts),ensure_ascii=False,indent=2))


if __name__=='__main__':main()
