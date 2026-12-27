"""从分项核对病机、治法与性味目标，再按同一主体反查本草。"""
import argparse
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[3]
sys.path.insert(0,str(ROOT/'formal/tools'))
from application.materia import Materia
from application.schools import RULES,require
from lookup import read_document,sources
from outline import BOOKS

CONFIG=ROOT/'solver/data/principles.json'
FIELDS={'flavour':'味','nature':'性','effect':'功效','indication':'主治'}
DEFAULT=['食味对读药味','所候作所治','所属作所治','药类对读药性']
ASSUMPTIONS={
    '食味对读药味':'只把所宜食味作同字药味的检索条件。食物和药物不互相替代，食味所述功用不随检索转入。',
    '所候作所治':'本次络脉所候与本次寒热治法的对象同一。复色、部位另指或病程已变时不能据此接通。',
    '所属作所治':'本条所属寒热就是本次所治之寒热，已另审虚实和五胜。仅有归属不能保证此项。',
    '药类对读药性':'本次正治取药物途径，并试按本草序录的治寒、治热药类，检索同字的性。热不自动含大热，寒不含微寒、小寒。',
    '脾属湿转脾苦湿':'仅就湿肿满所归之脾，另认湿为本次脾所苦。没有把所有属脾者都判为脾苦湿。',
    '肺候整组逆读':'同一时段具足肺病本句五项表现，暂列肺病为可比读法。原句本从肺病说到各表现，没有保证逆向成立。',
    '肺病逆气作肺苦气上逆':'本次逆气确为气上逆且为肺所苦。与肺病禁苦的食法对象和适用情形仍须分别核对。',
    '兼查止痛':'以所候之痛另立止痛目标，限本草功效栏的完整原分项。不把痛的部位、性质和病因补成同一。',
    '兼查腹痛主治':'本诊另有腹痛，要求同一主体的主治栏还明记腹痛。胀腹大本身没有给出痛，主治也不补作作用。'
}


@lru_cache(None)
def material():
    doc=read_document()
    return Materia(doc), sources(doc)


def build():
    m,loc=material()
    rules=[]
    evidence={}
    books={}
    def source(ref):
        if ref in evidence:return evidence[ref]
        row=loc[ref.partition('@')[0]]
        item,=[i for i in row['items'] if i['id']==ref]
        path='corpus/'+BOOKS[ref[:2]]+'.txt'
        if path not in books:books[path]=(ROOT/path).read_text(encoding='utf8').splitlines()
        text=books[path][row['line']-1]
        require(text==row['text'] and text[item['start']:item['end']]==item['quote'],ref)
        evidence[ref]={field:row[field] for field in ('book','chapter','clause','line','readings')}
        evidence[ref].update({field:item[field] for field in
                             ('id','subject','relation','object','mode','conditions','exceptions','quote','speaker','layer')})
        evidence[ref].update(location=f"{path}#L{row['line']}",text=text)
        return evidence[ref]

    def rule(key,needs,kind,title,refs,assume=(),**target):
        for ref in refs:source(ref)
        row=dict(id=key,needs=needs,kind=kind,title=title,sources=refs,assumptions=list(assume))
        if target:row['target']=target
        rules.append(row)
        return '@'+key

    # 原文把小脉及处置列在同一支。病机读数保留，不把它升级为一切甘药的必要条件。
    rule('small.sign',['小脉'],'病机','血气皆少，阴阳形气俱不足',['LS04.8@5','LS04.8@21'])
    rule('small.avoid',['小脉'],'治法','勿取以针',['LS04.8@22'])
    rule('small.method',['小脉'],'治法','甘药调之',['LS04.8@23'])
    rule('small.sweet',['@small.method'],'要求','药味甘',['LS04.8@23'],flavour=['甘'])
    rule('strain.ls',['形苦','志苦'],'病机','《灵枢》病生于咽喝',['LS78.6@10'])
    rule('strain.treat',['形苦','志苦','@strain.ls'],'治法','《灵枢》治以甘药',['LS78.6@11'])
    rule('strain.sweet',['@strain.treat'],'要求','药味甘',['LS78.6@11'],flavour=['甘'])
    rule('strain.sw',['形苦','志苦'],'病机','《素问》病生于咽嗌',['SW21.53@7'])
    rule('strain.other',['形苦','志苦'],'治法','《素问》治以百药',['SW21.53@8'])

    # 病机十九条复用已有逐句条件。属火和属热不作同一命题。
    links=[]
    refs=[f'SW74D.{i}@{j}' for i,n in [(2,8),(3,8),(4,3)] for j in range(1,n+1)]
    require(len(refs)==len(RULES['病机']),'十九条')
    for i,(r,ref) in enumerate(zip(RULES['病机'],refs),1):
        item=source(ref)
        sign,=r['gives']
        require(sign=='属'+item['object'] and item['relation']=='皆属',ref)
        premise=rule(f'attribution.{i}',r['needs'],'病机',sign,[ref])
        if sign in ('属寒','属热'):links.append((premise,sign[1:],'所属作所治',ref))

    for j,label in [(8,'寒'),(9,'热')]:
        ref=f'LS10.25@{j}'
        item=source(ref)
        key=rule(f'vessel.{j}',[item['subject']],'辨证','络脉所候为'+item['object'],[ref])
        links.append((key,label,'所候作所治',ref))
    rule('mild',['病势微'],'治法','逆之，正治',['SW74D.10@11','SW74D.12@1'])
    rule('severe',['病势甚'],'治法','从之，反治，另审所主与所因',['SW74D.10@12','SW74D.12@2','SW74D.14@5','SW74D.14@6'])
    for key,quality,bridge,ref in links:
        method='热' if quality=='寒' else '寒'
        sw,bc=('SW74D.10@9','BC000.13@1') if quality=='寒' else ('SW74D.10@10','BC000.13@2')
        require(source(sw)['subject']==quality+'者' and source(bc)['conditions']==[quality],key)
        path=rule(key[1:]+'.method',[key,'@mild'],'治法',quality+'者'+method+'之',
                  [ref,sw,'SW74D.4@7','SW74D.4@8'],[bridge])
        rule(key[1:]+'.nature',[path],'要求','药性'+method,[sw,bc,'BC000.13@9'],['药类对读药性'],nature=[method])
    rule('pain.search',['@vessel.8'],'要求','兼查止痛功效',['LS10.25@8','BC011.12@7'],['兼查止痛'],effect=['止痛'])
    rule('abdomen.search',['@attribution.12','腹痛'],'要求','兼查腹痛主治',
         ['SW74D.3@4','BC064.24@7','BC161.20@11','BC216.8@10','BC346.38@8'],['兼查腹痛主治'],indication=['腹痛'])

    def food(key,needs,title,flavour,refs,assume=()):
        path=rule(key,needs,'治法',title,refs,assume)
        rule(key+'.taste',[path],'要求','按食味查'+flavour+'味',refs,['食味对读药味'],flavour=[flavour])
    for i in range(23,28):
        ref=f'LS56.4@{i}'
        s=source(ref)
        food(f'colour.{i}',[s['subject']],s['subject']+'宜'+s['object'],s['object'],[ref])
    for j,organ,colour,sw,ls,want,bitter,method,taste in [
      (1,'肝','青',1,28,'SW21.23@13','SW21.20@4','甘缓','辛'),
      (2,'心','赤',6,34,'SW21.24@14','SW21.21@4','酸收','咸'),
      (3,'脾','黄',16,40,'SW21.25@16','SW21.21@8','苦燥','甘'),
      (4,'肺','白',11,46,'SW21.26@14','SW21.22@4','苦泄','酸'),
      (5,'肾','黑',21,52,'SW21.27@14','SW21.22@8','辛润','苦')]:
        refs=[f'SW21.34@{sw}',f'LS56.5@{ls}']
        label=organ+'色'+colour
        flavour=source(refs[0])['object']
        require(source(refs[1])['object']==flavour and source(refs[1])['subject']==label,label)
        food(f'organ.{j}.colour',[label],label+'宜食'+flavour,flavour,refs)
        want_row,distress=source(want),source(bitter)
        require(want_row['subject']==distress['subject']==organ and distress['object']==method,organ)
        food(f'organ.{j}.desire',[organ+want_row['conditions'][0]],want_row['object'],taste,[want])
        food(f'organ.{j}.distress',[organ+distress['conditions'][0]],organ+'所苦用'+method,method[0],[bitter])
        ban=f'LS56.5@{[22,23,24,26,25][j-1]}'
        require(source(ban)['subject']==organ+'病' and source(ban)['mode']=='禁',ban)
        rule(f'organ.{j}.avoid',[organ+'病'],'治法',organ+'病禁食'+source(ban)['object'],[ban])
    rule('spleen.damp',['@attribution.4'],'辨证','试认本次脾苦湿',['SW74D.2@4','SW21.21@8'],['脾属湿转脾苦湿'])
    food('spleen.dry',['@spleen.damp'],'急食苦以燥之','苦',['SW21.21@8'])
    lung=[f'SW21.32@{i}' for i in range(1,6)]
    signs=[source(k)['object'] for k in lung]
    rule('lung.read',signs,'辨证','肺病候选',lung,['肺候整组逆读'])
    rule('lung.limit',['@lung.read'],'治法','《灵枢》肺病禁食苦',['LS56.5@26'])
    rule('lung.up',['@lung.read','逆气'],'病机','试认肺苦气上逆',['SW21.32@2','SW21.22@4'],['肺病逆气作肺苦气上逆'])
    food('lung.discharge',['@lung.up'],'《素问》急食苦以泄之','苦',['SW21.22@4'])
    return dict(rules=rules,assumptions=ASSUMPTIONS,default=DEFAULT,sources=evidence)


@lru_cache(None)
def inverse(field,value):
    return frozenset(material()[0].match(**{FIELDS[field]:value}))


def solve(data,facts,assumptions=()):
    facts=set(facts)
    enabled=set(assumptions)
    require(enabled<=set(data['assumptions']),'未收的转用条件')
    require(all(x and not x.startswith(('@','!@','!!')) and
                ('!'+x not in facts) for x in facts),'外给不得伪作已证分支或同项正反并给')
    known=set(facts)
    while True:
        add={'@'+r['id'] for r in data['rules'] if set(r['needs'])<=known and
             set(r['assumptions'])<=enabled}-known
        if not add:break
        known.update(add)
    active=[r for r in data['rules'] if '@'+r['id'] in known]
    targets={}
    for r in active:
        if 'target' in r:
            hits=[inverse(f,v) for f,terms in r['target'].items() for v in terms]
            targets[r['id']]=sorted(frozenset.intersection(*hits))
    joint=sorted(set.intersection(*(set(t) for t in targets.values()))) if targets else []
    return dict(facts=sorted(facts),assumptions=sorted(enabled),
                fired=[r['id'] for r in active],targets=targets,joint=joint)


def check(data):
    require(json.loads(CONFIG.read_text(encoding='utf8'))==data,'运行表与当前分项不一致')
    m,_=material()
    require(len(m.fields)==446 and len(m.main)==365,'本草主体范围')
    rules={r['id']:r for r in data['rules']}
    require(len(rules)==len(data['rules']),'重复规则')
    all_terms=set()
    counts={}
    # 每条取本身与依赖所需的外给并集。逐一撤去观察和假设，分别检查此支是否仍触发。
    def deps(key,trail):
        require(key in rules and key not in trail,('依赖',key))
        row=rules[key]
        facts=set()
        switches=set(row['assumptions'])
        for term in row['needs']:
            if term.startswith('@'):
                f,s=deps(term[1:],trail|{key})
                facts.update(f)
                switches.update(s)
            else:facts.add(term)
        return facts,switches
    withdrawn=0
    for k,r in rules.items():
        require(r['sources'] and all(i in data['sources'] for i in r['sources']),k)
        reachable,toggles=deps(k,set())
        require(k in solve(data,reachable,toggles)['fired'],k)
        for x in reachable:
            require(k not in solve(data,reachable-{x},toggles)['fired'],(k,x))
            withdrawn+=1
        for x in toggles:
            require(k not in solve(data,reachable,toggles-{x})['fired'],(k,x))
            withdrawn+=1
        for field,values in r.get('target',{}).items():
            require(field in FIELDS and values,k)
            all_terms.update((field,v) for v in values)
    # 核对端不调 match，直接按各主体绑定的原分项重算各栏。
    for field,value in sorted(all_terms):
        direct={k for k,rows in m.fields.items() if any(f['relation']==FIELDS[field] and
                    f['object'][1]==value for _,f in rows)}
        require(direct==inverse(field,value),(field,value))
        counts[field+'='+value]=len(direct)
    cases=[
        (['小脉'],[],87),(['形苦','志苦'],[],87),
        (['络脉赤','病势微'],DEFAULT,101),(['络脉青','病势微'],DEFAULT,0),
        (['络脉青'],['兼查止痛'],12),(['黄色','络脉赤','病势微'],DEFAULT,16),
        (['小脉','络脉赤','病势微'],DEFAULT,16),
        (['湿肿满','胀腹大','病势微'],DEFAULT+['脾属湿转脾苦湿'],51),
        (['湿肿满','胀腹大','病势微','腹痛'],DEFAULT+['脾属湿转脾苦湿','兼查腹痛主治'],1)]
    for i,(fs,a,n) in enumerate(cases):
        out=solve(data,fs,a)
        require(out['targets'] and len(out['joint'])==n,(fs,n))
        rev=solve(dict(data,rules=data['rules'][::-1]),fs,a)
        require(out['joint']==rev['joint'] and set(out['fired'])==set(rev['fired']),fs)
        if i==len(cases)-1:
            require(out['joint']==[(170,'main','黄连')],fs)
            require(not solve(data,fs,['脾属湿转脾苦湿'])['targets'],fs)
    # 留下相同主体集的全部极小目标组，同时验证两个双项组各不可再减。
    hits=out['targets']
    minimal=[]
    for size in range(1,len(hits)+1):
        for part in combinations(hits,size):
            answer=set.intersection(*(set(hits[k]) for k in part))
            if answer==set(out['joint']) and not any(set(t)<=set(part) for t in minimal):
                minimal.append(part)
    require({frozenset(t) for t in minimal}=={frozenset(('abdomen.search',t)) for t in
            ('attribution.12.nature','spleen.dry.taste')},minimal)
    require((89,'part','胡麻的叶') in inverse('flavour','甘') & inverse('nature','寒') and
            (89,'main','胡麻') not in inverse('nature','寒'),'胡麻与叶')
    require(inverse('nature','大热')=={(323,'main','礜石')} and
            (323,'main','礜石') in m.match(毒性='有毒'),'不得隐加大热')
    for fs in (['形苦'],['志苦'],['络脉赤'],['络脉赤','病势甚'],['肝病'],
               ['汗出'],['属脾'],['火'],['热瞀瘛','病势微']):
        require(not solve(data,fs,DEFAULT)['targets'],fs)
    lung=rules['lung.read']['needs']
    require('lung.read' not in solve(data,lung,DEFAULT)['fired'],lung)
    trial=solve(data,lung,DEFAULT+['肺候整组逆读','肺病逆气作肺苦气上逆'])
    require({'lung.limit','lung.discharge.taste'}<=set(trial['fired']),lung)
    require('lung.up' not in solve(data,lung,['肺候整组逆读'])['fired'],lung)
    print(json.dumps(dict(规则=len(rules),出处=len(data['sources']),目标支=sum('target' in r for r in rules.values()),
                           逐撤=withdrawn,本草主体=len(m.fields),逐栏=counts,混合例极小组=minimal),ensure_ascii=False))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--export',action='store_true')
    p.add_argument('--check',action='store_true')
    p.add_argument('--case',type=json.loads)
    args=p.parse_args()
    data=build()
    if args.export:
        CONFIG.write_text(json.dumps(data,ensure_ascii=False,indent=2)+'\n',encoding='utf8')
    if args.check:check(data)
    if args.case is not None:
        print(json.dumps(solve(data,**args.case),ensure_ascii=False,indent=2))


if __name__=='__main__':main()
