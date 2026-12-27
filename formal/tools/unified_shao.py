"""后出医案独立留出。默认复算所附摘本，可选以已获原页复核。分诊并复查七问与九问的联合投影。"""
from pathlib import Path
import re
from collections import Counter
from itertools import combinations
from global_ledger import require
from global_closure import accepted,consequences
from global_conflicts import legal,relevant
from global_named import joined
from global_solver_trials import _solve,_audit
from lookup import read_document
from unified_reading import build,scope
from unified_reading_family import variant
from unified_tongue import source_rows

# 本门各诊按原段号排列。方药、服法各随本诊两段。“又”只接紧邻的原案。
READINGS = [
    (1,'遺風漏','元月二十九日','風溫發熱咳嗽','邵氏风温，未指吴氏分型。脉弦数。'),
    (5,'安昌徐','','舌白滑，嗆咳面浮','面浮不作脉浮。'),
    (10,'白馬山李','二月二十七日','溫邪上郁','本案脉数，少阳阳明之说在按语。'),
    (14,'遺風龐','四月十七號三月初二日','脈滑數，口燥','初录便闭。'),
    (17,'又','三月初四日','大便稍下，熱猶不解','复诊宜清上焦，大便稍下不作实施下法。'),
    (21,'漁莊沈（婦）','杏月十一日','脈浮大，舌紅','兼称浮大，不拆为单称。'),
    (25,'安昌顧','四月二十四號甲辰初八日','溫熱言譫','邵氏温热，脉促数。'),
    (29,'盛陵龍','五月三號甲辰十七日','濕溫雜受，中焦格拒','保留邵氏当诊中焦原句，不据此认吴氏阳明温病。'),
    (33,'盛陵徐','五月十號甲辰二十四日','濕熱溫邪雜受','不能表、不能下见介按，不归邵氏。'),
    (37,'道墟陶','五月二十三號乙巳初七日','濕溫雜受','保留湿温，未见阳明温病原称。'),
    (41,'盛陵蔣','六月二十一號丙午初七日','熱入血室','原案未列主动汗法。'),
    (44,'又','六月念四號丙午初十日','血舍已清，瀉痢較差','续诊，脉濡数。'),
    (47,'又','七月四號丙午二十日','瀉痢已瘥，身熱亦退','再诊，脉濡细。'),
    (51,'西莊易','五月二十號乙巳初四日','血舍已清，脈數，氣口滑','另案，不因血舍已清接到蒋案。'),
    (55,'遺風徐','十月十二日','冬溫汗出發熱','一般汗出，不补自汗、无汗、主动发汗或许可。'),
    (58,'又','','右脅猶痛，脈滑數','续诊，原段无日期，不补前诊汗象。'),
]
COMMENTS = {4:'治法大忌辛溫汗散',8:'溫邪濕熱未淨',13:'溫病發出之途自少陽',
            20:'傳於陽明',24:'脈象浮大',28:'病由肺衛而逼入營分',
            32:'蘊伏中焦',36:'此症既不能表，又不能下',40:'濕熱相蒸',
            50:'則汗得遍身而蓄熱外泄',54:'表邪雖解',61:'然至次診'}
def windows(text):
    raw=re.sub('[^一-鿿]','',text)
    return {raw[i:i+20] for i in range(len(raw)-19)}

PREFACE = [
    (3,'史序','方上立案，案中擬方。'),
    (3,'史序','今不佞與曹炳章先生，兼搜並蓄，共得其方案約計二百餘十則'),
    (3,'史序','略分門類並附管窺之見'),
    (4,'史序','民國二十二年十月紹興史久華介生識於右軍祠畔之寓次'),
    (5,'凡例','只以治法注重何證作為標準'),
    (6,'凡例','案中有初診之方而無末診者，或有善後善養胃之方而無初診者'),
    (8,'凡例','此編時病，尚缺傷寒以及火病兩類。')]
# 同段内的重要旁证，统一用门内段。无原页时只复核摘句，不声称重查未摘文字。
ADDITIONAL = {4:'風溫先傷肺分',8:'則咳嗽面浮',13:'熱病發出之途由陽明',
              50:'伏熱由陽明而陷入血室，血下則陽熱上浮，而神識不清，語言譫妄。張仲景屢有刺期門之訓'}
ERRATUM='惟丹參恐是元參之誤。'
PRIORITY='傷寒 風溫 溫病 溫熱 時病 春溫 時溫 溫疫 暑溫 濕溫'.split()

def check_source(page=None,previous=(),detail=False):
    chosen='卷一/溫熱'
    if page is not None:
        page=Path(page)
        raw=page.read_text()
        rows=source_rows(page)
        require('<title>邵蘭蓀醫案</title>' in raw and '公元1937年' in raw and len(rows)==1021,
                '版本或书名有变')
        for n,title,s in PREFACE:
            require(title==rows[n-1][0] and s in rows[n-1][2],('序例',n))
        require(chosen==next(h for word in PRIORITY for h,_,_ in rows if word in h),'按题选门变化')
        subset={n:(i,text) for i,(h,n,text) in enumerate(rows,1) if h==chosen}
        require(list(subset)==list(range(1,62)) and
                all(i==227+n for n,(i,_) in subset.items()),'连续范围或顺序有变')
        require({n for n,(_,s) in subset.items() if s.startswith('介按')}==COMMENTS.keys(),
                '按语段数有变')
        for n,q in ADDITIONAL.items():
            require(q in subset[n][1],('按语引文错位',n))
        print('带页核查，逐段据原页重检。')
    else:
        require(not previous,'跨书核对还须提供邵书原页')
        subset={n:(227+n,'') for n in range(1,62)}
        for n,_,_,q,_ in READINGS:
            subset[n]=(227+n,q)
        for n,q in COMMENTS.items():
            subset[n]=(227+n,q+'…'+ADDITIONAL.get(n,''))
        subset[9]=(236,ERRATUM)
        print('离线摘本，仅据原段定位、引词和判读复算，未复检原页。')
    detailrows={}
    group=0
    for n,name,date,excerpt,meaning in READINGS:
        i,line=subset[n]
        if page is not None:
            require(line.startswith(name+'　') and date in line and excerpt in line and
                    (bool(date) or not re.search(r'日[。)）]|號',line)),('原文或日期',n))
        if name!='又':group+=1
        detailrows[n]=(group,'复诊' if name=='又' else '本案首录',name,date or '未记',excerpt,meaning)
        for k,label in ((1,'方文'),(2,'用法或帖数')):
            detailrows[n+k]=(group,label,'','','','')
    for n,q in COMMENTS.items():
        require(q in subset[n][1],('按语错位',n))
        detailrows[n]=(detailrows[n-1][0],'编者按','','',q,'不归邵氏本诊')
    require(subset[9][1]=='惟丹參恐是元參之誤。','校语有变')
    detailrows[9]=(2,'校语','','',subset[9][1],'药名存疑')
    require(len(READINGS)==16 and len(COMMENTS)==12 and set(detailrows)==set(subset) and group==12 and
            Counter(v[0] for v in detailrows.values() if v[1]=='复诊')=={4:1,10:2,12:1},'诊次归组')
    # 带页时查全门，无页时只查已存摘句。原诊的判读仍以人工记录为准。
    checks={'[傷伤]寒':[], '表[實实]':[], '[陽阳]明[溫温]病':[], '自汗|[無无]汗|汗不出':[],
            '[脈脉]浮':[21], '汗出':[55], '[風风][溫温]':[1,4], '[溫温]病':[13],
            '浮':[5,8,21,24,50], '中焦':[29,32], '陽明':[13,20,50], '汗':[4,50,55],
            '[發发]汗|可汗|宜汗|[當当]汗|汗法|禁汗|忌汗|[發发]其汗|麻[黃黄][湯汤]':[]}
    for word,expect in checks.items():
        require([n for n,(_,s) in subset.items() if re.search(word,s)]==expect,('查词',word))
    print(chosen,'全书段228至288，12个书面案组，16诊，复诊4，按语12，另校语1，方文用法32。')
    if previous:
        seen=set();phrases=set()
        for path in previous:
            for h,n,text in source_rows(Path(path)):
                seen.add(text)
                phrases.update(windows(text))
        repeats=[n for n,(_,text) in subset.items() if text in seen]
        require(repeats==[3,19,23,27,43,49,53,57,60] and
                all(not windows(s)&phrases for _,s in subset.values()),'跨三书重合改变')
        print('与三部既有原页仅重合九处帖数，未见连续相同20个汉字。')
    if detail:
        for n,h,q in PREFACE:print('序例',n,h,q,sep='\t')
        for n,q in ADDITIONAL.items():print('按语补引',n,n+227,q,sep='\t')
        print('门内段','全书段','案组','角色','案首','日期','定位短句','判读',sep='\t')
        for n,k in sorted(detailrows.items()): print(n,subset[n][0],*k,sep='\t')
    return detailrows

def compare(g,reading,columns):
    qs=(34667,reading['indication'],reading['general'],33957,33854,35713,16561,48727,71933)
    fixed,shared=reading['fixed'],reading['shared']
    # 仅复用同一组给证的计算，不跨患者、跨诊合取事实。
    require(qs==(34667,71972,71974,33957,33854,35713,16561,48727,71933) and
            reading['topic']==2503 and set(qs).isdisjoint(shared),'问项、受诊者或共同量变动')
    require(len(set(columns))==len(columns) and set(columns)<={(),(3289,),(35505,)},'给证类型变化')
    programs=reading['table']['program']
    active=reading['table']['profiles']['joint']['active']
    require(set().union(*columns)<=relevant(programs['laws'],active)[0], '输入超出外给项')
    tests=[frozenset(seq) for n in range(10) for seq in combinations(qs,n)]
    inputs=[sorted(fixed|{reading['topic']}|set(facts)|s) for facts in columns for s in tests]
    limited=scope(g,reading)
    signatures={f:[] for f in columns}
    for i in range(64):
        p=variant(g,limited if i&32 else reading,i%32)
        laws=p['laws'];active=list(accepted(laws,'joint'))
        require(all(not (-setitem in laws[j][0] or laws[j][1]==-setitem)
                    for j in active for setitem in qs),'明否不再能自由加入')
        live,_,bad=consequences(laws,active,inputs)
        require(all(o['trigger'] not in live or not live[o['trigger']] for o in p['options']
                    if o['mask']&4 and o['operator']=='any'),'可达真析取须另查')
        plan=_solve(p,active,inputs)
        _audit(p,active,dict(plan,inputs=inputs))
        require({b['input'] for b in plan['bad']}==set(bad),'正推与模型核对不符')
        for j,facts in enumerate(columns):
            keep=set()
            offset=j*len(tests)
            require(plan['model'][offset],('按诊给证无解',facts,i))
            for idx,positive in enumerate(tests):
                k=offset+idx
                model=plan['model'][k]
                if not model:continue
                require(legal(p['atoms'],model) and {x for x in model if abs(x) in shared}==fixed,
                        '共享量或合法性')
                require(set(model)&set(qs)=={x for x in qs if k in live[x]},'所取项超出正推')
                if set(model)&set(qs)==positive:keep.add(positive)
            require(bool(keep),'本诊没有满足投影的补全')
            seven=frozenset(s.intersection(qs[:7]) for s in keep)
            signatures[facts].append((seven,frozenset(keep)))
    for facts,sigs in signatures.items():
        types=(len({k[0] for k in sigs}),len({k[1] for k in sigs}))
        require(types==((3,6) if facts==(3289,) else (1,2)),('读法分组有变',facts,types))
        print('受诊者另给',facts,'64套均有补全。七问、九问联合答集分类数',types)
    return signatures

def run(g,reading,page=None,previous=(),detail=False):
    records=check_source(page,previous,detail)
    signatures=compare(g,reading,[()])[()]
    require(len({k[0]for k in signatures})==1 and len({k[1]for k in signatures})==2 and
            len(set(signatures[:32]))==len(set(signatures[32:]))==1,'读法组有变')
    print('64种读法各自可补全部16诊，七问联合答集1类，九问联合答集2类。')
    print('七问及九问正项子集数，原范围、限读',tuple(map(len,signatures[0])),tuple(map(len,signatures[32])))
    return records,signatures

if __name__=='__main__':
    import argparse
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('page',type=Path,nargs='?',help='可选邵书原页，省略时仅使用随附摘本')
    ap.add_argument('--previous',nargs=3,type=Path)
    ap.add_argument('--detail',action='store_true')
    args=ap.parse_args()
    g=joined(read_document()['global'])
    run(g,build(g),args.page,args.previous,args.detail)

