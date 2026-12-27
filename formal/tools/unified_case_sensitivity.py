"""同一诊、脉语、按语和跨案的控误试算。默认核摘本，--pages 核已存五页，绝不联网。"""
from collections import defaultdict
from functools import reduce
from operator import and_
from itertools import product
from pathlib import Path
import re
from global_closure import accepted
from global_conflicts import legal,relevant
from global_ledger import require
from global_named import joined
from global_solver_trials import _solve,_audit
from lookup import read_document
from unified_reading import build,scope
from unified_reading_family import variant
from unified_tongue import source_rows

RANGES={990:(228,288),991:(1,427),1003:(1,387),1038:(1,451),1040:(167,178)}
PATTERN='脈(?:見|來|象)?浮|風溫|自汗|溫病|不能表|不能下|辛溫汗散|宜汗|宜以萬靈丹汗之|汗出即解|少汗|中焦|傷寒|表實|陽明溫病|無汗'
# 判读只用于本轮压力试验。续诊和他案不继承，非连续引文分列。各行按全书段定位。
EVIDENCE={
    990: [
        (228, '卷一/溫熱', 1, '本诊', '遺風漏　風溫發熱咳嗽，氣急不耐，脈弦數，舌厚膩。症勢非輕，宜治防變（元月二十九日。）'),
        (231, '卷一/溫熱', 4, '介按', '介按：風溫先傷肺分，肺氣不舒，以致咳嗽氣急，脈數舌膩。治法大忌辛溫汗散，宜與辛涼輕劑，肅降肺氣，清解表邪。姜半夏雖能消痰止咳，尚宜慎用。'),
        (232, '卷一/溫熱', 5, '本诊', '舌白滑，嗆咳面浮'),
        (237, '卷一/溫熱', 10, '本诊', '白馬山李　溫邪上郁，頭目不爽，脈數，舌微黃，身熱肢楚。宜清解為主（二月二十七日。）'),
        (240, '卷一/溫熱', 13, '介按', '介按：溫病發出之途自少陽，熱病發出之途由陽明，此病由少陽而上郁清竅，則頭目不爽，漸次由陽明而化熱，故身熱肢楚。今以少陽、陽明同治，參用地龍、竹葉，借清胃絡之熱。'),
        (248, '卷一/溫熱', 21, '本诊', '漁莊沈（婦）　癸水色尚紫，正夾溫邪，咳嗽尤甚，脈浮大，舌紅，頭疼身熱。邪熱已極營絡，宜清解消痰（杏月十一日。）'),
        (251, '卷一/溫熱', 24, '介按', '介按：陰虛內熱則癸水色紫，更感溫邪，上犯於肺，致咳嗽身熱頭疼，而脈象浮大，足氣分熱熾，已屬顯然。但兩熱相併，易入營分，故此方於清肺止咳之中，兼顧營熱為治。'),
        (252, '卷一/溫熱', 25, '本诊', '溫熱言譫，脈促數'),
        (256, '卷一/溫熱', 29, '本诊', '盛陵龍　濕溫雜受，中焦格拒，脈澀滯，舌厚嫩'),
        (259, '卷一/溫熱', 32, '介按', '素盛，更感溫邪，蘊伏中焦，化痰而阻其氣化之流', '以小陷胸湯加味，藉除中焦之濕熱以化痰。'),
        (260, '卷一/溫熱', 33, '本诊', '盛陵徐　濕熱溫邪雜受，寒熱交作，脈濡數，大便自利，舌心灰黃。宜防昏蒙之變。候正。（五月十號甲辰二十四日。）'),
        (263, '卷一/溫熱', 36, '介按', '介按：濕熱凝滯，大便自利，感受溫邪，寒熱交作，最怕濕阻氣機，挾痰而上蒙清竅，變現神識昏憒。此症既不能表，又不能下，故治法以宣竅而清濕熱為首要。'),
        (277, '卷一/溫熱', 50, '介按', '張仲景屢有刺期門之訓', '則汗得遍身而蓄熱外泄'),
        (282, '卷一/溫熱', 55, '本诊', '遺風徐　冬溫汗出發熱，脈數右勁，舌心黃厚。咳逆吸短，右脅刺痛，神識乍憒。症勢重險，宜防厥閉，候正（十月十二日。）'),
        (285, '卷一/溫熱', 58, '另诊', '又　右脅猶痛，脈滑數，舌黃，吸粗，咳逆痰阻，神色乍憒，還防變幻。'),
    ],
    991: [
        (84, '肝風', 47, '原诊', '郁久生風，風甚生痰，中焦清竅不利也。須戒葷及'),
        (148, '咳嗽', 17, '自汗', '，現在腠理空疏，嗆咳自汗，幸陽明氣旺，不致大'),
        (181, '咳嗽', 50, '原诊', '中虛表弱也，以致盜汗'),
        (187, '咳嗽', 56, '原诊', '熱咳嗆，痰中帶血，此中焦熱鬱，非陰虛所發，不'),
        (269, '吐血', 68, '原诊', '達，惟重按少力，可見中焦氣機稍舒，命門真火未'),
        (310, '肺痿', 7, '自汗', '咳血，延久不痊，表虛自汗，並神色光白，症屬肺'),
        (316, '虛勞', 1, '自汗', '氣虛表弱，色脈少神，自汗屬泄，法當培本。'),
        (326, '虛勞', 11, '自汗', '氣喘咳血，惡寒自汗，脈數腹痛，大便不結'),
        (337, '虛勞', 22, '自汗', '失血兼精滑，肝腎虛損，筋拘而坐臥不寧，六脈細軟無力，屬下虛。而血不養肝，並泄自汗，此大虛候也。須重劑培補。'),
        (350, '虛勞', 35, '自汗', '素體陰虧，近兼咳逆，自汗脾泄，六脈虛數無力，'),
        (370, '遺精', 8, '自汗', '坎離不交，驚恐自汗，近兼精滑，精氣神俱'),
        (372, '遺精', 10, '同337', '失血兼精滑，肝腎虛損，筋拘而坐臥不寧，六脈細軟無力，屬下虛而血不養肝。並泄自汗，此大虛候也，須重劑培補。'),
    ],
    1003: [
        (122, '石疽', 26, '自汗', '脈來弦強，動勞喘氣，自汗盜汗，肝陰傷，腎氣不'),
        (283, '麻風論', 1, '通论', '移，肌膚瘍腐。始時均宜汗解，開通腠理，用萬靈', '於經絡之見證。初起亦宜汗解，次以蒺藜丸、苦參'),
        (357, '風注', 1, '通论', '不行。有腫及頭半者，宜以萬靈丹汗之，內服疏風流氣飲，外'),
        (364, '風注', 8, '本诊', '又將破潰，夜分發熱，汗出即解，虛中夾邪，先為和解'),
    ],
    1038: [
        (25, '二、濕熱', 1, '气机', '阻清道，肺金清肅之令不能下行。嗆咳喉痛，牽引胸'),
        (29, '二、濕熱', 5, '兼脉', '於外，肺氣清肅下行。脈來浮滑。治宜清化濕熱，兼'),
        (35, '二、濕熱', 11, '已减', '。嗆咳、內熱、口乾、自汗較前已減，惟遺精便血'),
        (48, '三、濕痰', 12, '气机', '積濕生痰，阻塞胃氣，不能下降。胸脘痞悶不舒，飲'),
        (59, '三、濕痰', 23, '气机', '積濕生痰，阻塞胃氣，不能下降。胸腹脅肋脹痛，納'),
        (65, '三、濕痰', 29, '气机', '，阻塞肺氣，清肅之氣不能下行。嗆咳氣喘，脘悶鼻'),
        (72, '四、咳', 1, '重出', '（案1）（咳兼遺泄）本案重出，見「濕熱」（案6）。'),
        (74, '四、咳', 3, '气机', '從宣泄，肺金清肅之令不能下行。嗆咳喉痛，牽引胸'),
        (76, '四、咳', 5, '兼脉', '胸腹賁響，食入疼脹，脈來浮弦而滑。治宜泄邪肅肺'),
        (105, '四、咳', 34, '兼脉', '臟氣不和則府氣不宣，脈來浮弦。治宜生津泄邪，兼'),
        (122, '五、外感', 1, '重出', '（案1）本案重出，見「咳」（案4）。'),
        (131, '五、外感', 10, '兼脉', '肢節陰酸，神倦力乏，脈來浮弦。治宜泄邪化痰，肅'),
        (133, '五、外感', 12, '重出', '（案7）本案重出，見「咳」（案21）。'),
        (136, '五、外感', 15, '兼脉', '濕痰阻胃，氣不通降，脈來浮弦。治宜泄邪肅肺，化'),
        (262, '二十三、遺精', 1, '重出', '（案1）本案重出，見「濕熱」（案6）。'),
    ],
    1040: [
        (167, '卷上/十七、風溫', 1, '兼脉', '（案1）楊，左。身熱不解，頭痛口渴，溫邪鬱蒸，勢將發㾦，脈見浮弦。治以分泄。'),
        (169, '卷上/十七、風溫', 3, '本案', '（案2）王，左。身熱咳喘，便溏脘悶，濕溫互感。再從分泄。'),
        (171, '卷上/十七、風溫', 5, '兼脉', '（案3）吳，左，廿四。舊傷新感，寒熱咳嗆，脅旁引痛，脈見浮弦。治以和降。'),
        (173, '卷上/十七、風溫', 7, '单称', '（案4）葉，左。身熱少許，脘痛便秘，表解而里未通，仍防神志昏迷，脈浮。擬以清泄。'),
        (175, '卷上/十七、風溫', 9, '本案', '（案5）張，左。風溫之邪，首先犯肺，鬱熱蒸痰，煽爍不解，咳嗽喉鳴，氣逆脅痛，關係者在舌苔罩灰質紅起腐，勢將劫津為變，脈兩手弦數。擬以清解。'),
        (177, '卷上/十七、風溫', 11, '本案', '（案6）孔，左。脈兩手數大，舌尖絳且有芒削，肌灼少汗，脘腹脹痛，痛而拒按，便閉口渴，譫語手痙。此乃邪入營分，食滯中焦，頗為棘手，難許無虞。'),
    ],
}

Q=(34667,71972,71974,33957,33854,35713,16561,48727,71933)
PULSE,SELF,LARGE,SLIP,STRING=3289,35505,34178,34114,16712
WIND,WARM,BAN,SWEAT,DOWN=49490,48727,33957,16561,16562
SPLITS={(990,248):'脈浮大',(1038,29):'脈來浮滑',(1038,76):'脈來浮弦而滑',
        (1038,105):'脈來浮弦',(1038,131):'脈來浮弦',(1038,136):'脈來浮弦',
        (1040,167):'脈見浮弦',(1040,171):'脈見浮弦'}
def evidence(pages=None,detail=False):
    if pages is not None:require(len(pages)==5,'按邵、何、马、费、陈传入五页')
    quotes={}
    print('已存五页逐条核查。' if pages is not None else '默认仅据随附摘本复算。')
    for j,(book,records) in enumerate(EVIDENCE.items()):
        left,right=RANGES[book]
        for i,h,n,label,*qs in records:
            require((book,i) not in quotes and left<=i<=right and qs,(book,i))
            quotes[book,i]='…'.join(qs)
            if detail:print(book,i,h,n,label,'…'.join(qs),sep='\t')
        if pages is not None:
            rows=source_rows(Path(pages[j]))
            require(len(rows)==(1021,427,387,451,1023)[j],(book,'全书段数'))
            for i,h,n,label,*qs in records:
                require((h,n)==rows[i-1][:2] and all(q in rows[i-1][2] for q in qs),
                        (book,i,'原段或引句有变'))
            for i in range(left,right+1):
                s=rows[i-1][2]
                require(re.findall(PATTERN,s)==re.findall(PATTERN,quotes.get((book,i),'')),
                        (book,i,'筛查词有变'))
    def hits(pattern):
        return {x for x,s in quotes.items() if re.search(pattern,s)}
    require(all(s in quotes[x] for x,s in SPLITS.items()) and
            hits('脈(?:來|見|象)?浮')==SPLITS.keys()|{(990,251),(1040,173)} and
            '脈浮。擬以清泄' in quotes[1040,173],'兼脉、按语与单称边界')
    require(hits('風溫')=={(990,228),(990,231),(1040,175)} and
            hits('溫病')=={(990,240)} and not hits('傷寒|表實|陽明溫病|無汗'),'病名或无汗有变')
    require(hits('不能下[行降]')=={(1038,i)for i in (25,48,59,65,74)} and
            hits('不能下。|不能下，')=={(990,263)} and hits('辛溫汗散')=={(990,231)},
            '禁语与气机用词有变')
    require(hits('自汗')=={(991,i) for i in (148,310,316,326,337,350,370,372)}|
            {(1003,122),(1038,35)} and '自汗較前已減' in quotes[1038,35] and
            re.sub('[^一-鿿]','',quotes[991,337])==re.sub('[^一-鿿]','',quotes[991,372]),
            '自汗重录或已减有变')
    for i,j in ((228,231),(237,240),(248,251),(260,263)):
        require(quotes[990,j].startswith('介按') and not quotes[990,i].startswith('介按'),
                (i,j,'按语未分'))
    return quotes

# 名称仅用于压力表索引。除实际给证外的每一列均为数学试问。
COLS={
    '本':(), '自':(SELF,), '浮':(PULSE,), '浮自':(PULSE,SELF),
    '脉浮大':(LARGE,), '脉浮大另浮':(LARGE,PULSE), '浮大短名':(3957,),
    '脉浮滑':(SLIP,), '脉浮滑另浮':(SLIP,PULSE,), '脉浮滑另浮自':(SLIP,PULSE,SELF),
    '浮滑短名':(37192,), '浮弦':(STRING,), '浮弦另浮':(STRING,PULSE,),
    '禁下':(DOWN,), '浮禁下':(PULSE,DOWN), '脉浮大禁下':(LARGE,DOWN),
    '宜汗':(13263,), '宜发汗':(33854,),
}
for name,fact in (('禁发',BAN),('禁汗',SWEAT),('吴风温',WIND),('吴温病',WARM)):
    for prefix in ('本','浮','脉浮大','脉浮大另浮'):
        COLS[('' if prefix=='本' else prefix)+name]=COLS[prefix]+(fact,)

def project(g,reading):
    p=reading['table']['program']
    active=reading['table']['profiles']['joint']['active']
    fixed=reading['fixed']
    require(reading['topic']==2503 and reading['indication']==71972 and reading['general']==71974
            and set(Q).isdisjoint(reading['shared']),'受诊者、问项或固定量变化')
    terms={34178:['observed','脉浮大'],3957:['observed','浮大'],34114:['observed','脉浮滑'],
           37192:['observed','浮滑'],16712:['observed','浮弦'],3289:['observed','floating_pulse'],
           16562:['forbidden','act','下'],16561:['forbidden','act','汗'],
           13263:['advised','act','汗'],33854:['advised','act','induced_sweating'],
           33957:['forbidden','act','induced_sweating'],49490:['class','WB','风温'],
           48727:['class','WB','温病'],35505:['observed','自汗']}
    require(all(p['atoms'][k]==t for k,t in terms.items()),'原子词义变化')
    ext=relevant(p['laws'],active)[0]
    require(set(terms)-ext=={16561,16562,13263,33854,33957},'观察与另锁处置边界')
    require([p['laws'][j][:2] for j in (28531,38432,35792,46415,53687,53688)]==
            [[[34178],33854],[[3289],16562],[[49490],48727],[[49490],33957],
             [[33854,33957],0],[[33957,34667],0]],'结论路径变化')
    limited=scope(g,reading)
    width=1<<len(Q)
    names=list(COLS)
    # 每格独立一位。以不同号位实现批量传播，不把两人或两个问法合在一个模型里。
    low=(1<<width)-1
    full=(1<<(width*len(names)))-1
    masks={x:(full//low)*sum(1<<v for v in range(width) if v&(1<<k)) for k,x in enumerate(Q)}
    seed=defaultdict(int,{x:full for x in fixed|{2503}})
    for i,name in enumerate(names):
        for x in COLS[name]:seed[x]|=low<<(i*width)
    for x in Q:seed[x]|=masks[x]
    # 各列都另用全表求解回代。除原给证，逐问另加肯定、另加明否。
    signed=[0,*Q,*(-x for x in Q)]
    probes=[sorted(fixed|{2503}|set(COLS[name])|({x} if x else set())) for name in names for x in signed]
    signatures=defaultdict(list)
    forced=defaultdict(list)
    for mask in range(64):
        v=variant(g,limited if mask&32 else reading,mask%32)
        laws=v['laws']
        ids=list(accepted(laws,'joint'))
        # 所有可达项的上界。只删除此上界外、有至少一个前件不可能出现的律。
        # 明否不触发任何律或真析取，故每一未取的肯定都可独立选为明否或未定。
        forbidden={-x for x in Q}
        require(all(h not in forbidden and forbidden.isdisjoint(b)
                    for j in ids for b,h in [laws[j][:2]]),'所问项明否进入律')
        possible=set(seed)
        while True:
            nxt={laws[j][1] for j in ids if possible.issuperset(laws[j][0])}-possible
            if not nxt:break
            possible.update(nxt)
        require(not any(o['trigger'] in possible|forbidden and o['operator']=='any' and o['mask']&4
                        for o in v['options']),'真析取须另查')
        require({x for x in possible if x and -x in possible}==set() and
                all(v['atoms'][abs(x)][0] not in {'time','before','formulation'} for x in possible|forbidden if x)
                and {x for x in possible if abs(x) in reading['shared']}==fixed,
                '正反、时序或固定量须另查')
        rules=[laws[j][:2]for j in ids if possible.issuperset(laws[j][0])]
        live=defaultdict(int,seed)
        while True:
            changed=False
            for b,h in rules:
                new=reduce(and_,(live[x] for x in b),full)&~live[h]
                if new:
                    live[h]|=new
                    changed=True
            if not changed:break
        valid=full&~live[0]
        for x in Q:valid&=~(live[x]^masks[x])
        plan=_solve(v,ids,probes)
        _audit(v,ids,dict(plan,inputs=probes))
        for i,name in enumerate(names):
            pos=i*width
            bits=valid>>pos&low
            model=plan['model'][i*len(signed)]
            require(bool(bits)==bool(model)==(not bool(live[0]>>pos&1)),(name,mask,'补全'))
            require(not model or (legal(v['atoms'],model) and
                    set(model)=={x for x in possible if live[x]>>pos&1} and
                    {x for x in model if abs(x) in reading['shared']}==fixed),(name,mask,'强制项'))
            for j,x in enumerate(signed[1:],1):
                m=masks[abs(x)]&low
                require(bool(bits&(m if x>0 else low^m))==bool(plan['model'][i*len(signed)+j]),
                        (name,mask,x,'正负试问'))
            signatures[name].append(bits)
            forced[name].append(frozenset(set(model)&(set(Q)|{DOWN})) if model else None)
    print('压力输入',len(names),'九问正项子集总列',len(names)*64*width,'另求解回代列',len(probes)*64)
    return signatures,forced

def report(s,f):
    # 七问和三问一律由全九问取像，不能把各问边际答集合成联合答集。
    def project_bits(bits,n):
        if n==9:return bits
        out=0
        while bits:
            i=(bits&-bits).bit_length()-1
            out|=1<<(i%(1<<n))
            bits&=bits-1
        return out
    p={(x,n):tuple(project_bits(bits,n)for bits in s[x])for x in COLS for n in(3,7,9)}
    def counts(cols):
        fit=[k for k in range(64) if all(s[x][k] for x in cols)]
        def rank(n,indices):
            return len({tuple(p[x,n][k]for x in cols)for k in indices})
        return (len(fit),*(rank(n,range(64))for n in (3,7,9)),*(rank(n,fit)for n in (7,9)))
    def same(items):
        for x in items[1:]:
            require(s[x]==s[items[0]],(x,items[0],'九问答集有变'))
    same(['本','自','浮大短名','脉浮滑','浮滑短名','浮弦','禁下'])
    same(['浮','浮自','脉浮滑另浮','脉浮滑另浮自','浮弦另浮','浮禁下'])
    same(['脉浮大','脉浮大禁下','宜发汗'])
    require(s['本']!=s['脉浮大'] and s['脉浮大另浮']!=s['浮'] and
            s['宜汗']!=s['宜发汗'],'相同分组不能视为相同答集')
    print('各列\t给值\t可补套数\t三问类\t七问类\t九问类\t可补七问类\t可补九问类\t各组代表的必得项，另看禁下')
    for x,ids in COLS.items():
        for k in range(64):
            r=(1 if k&1 else 2 if k&2 else 0)+(k&32)
            require(s[x][k]==s[x][r] and f[x][k]==f[x][r],(x,k,'其余开关非空'))
            forced={q for q in ids if q in Q or q==DOWN}
            if PULSE in ids:
                forced.add(DOWN)
                if not k&1:forced.update([35713,71972 if k&2 else 34667])
            if LARGE in ids:forced.add(33854)
            if WIND in ids:forced.update([WARM,BAN])
            if WARM in forced and not k&32:forced.update([BAN,SWEAT])
            if BAN in forced and (33854 in forced or 34667 in forced):expected=None
            else:expected=frozenset(forced)
            require(f[x][k]==expected,(x,k,'必得路径或冲突变化'))
        marks=['无解' if f[x][k] is None else ','.join(map(str,sorted(f[x][k]))) or '无'
               for k in(0,2,1,32,34,33)]
        print(x,','.join(map(str,ids))or '仅受诊者',*counts([x]),*marks,sep='\t')
    # 三个操作相互独立。移按时仅把“不能下”试锁禁下，不扩大汗法。
    # 每书省略其他仅有受诊者的同值行。混合只在所列同门内作，原诊不得继承。
    print('析读\t移按\t混案\t书号\t可补套数\t三问类\t七问类\t九问类\t可补七问类\t可补九问类')
    for split,editor,mix in product((False,True),repeat=3):
        rows=defaultdict(dict)
        for book,records in EVIDENCE.items():
            for i,h,n,label,*q in records:
                if label in {'通论','重出','同337','介按'}:continue
                row=set()
                if label=='自汗':row.add(SELF)
                if (book,i)==(1040,173) or split and (book,i) in SPLITS:row.add(PULSE)
                if editor and (book,i)==(990,260):row.add(DOWN)
                rows[book][i]=(h,row)
        if mix:
            for book,a,b in ((990,248,228),(990,248,260),(990,248,237),
                             (1038,29,35),(1040,173,175)):
                h,prior=rows[book][a]
                other,added=rows[book].pop(b)
                require(h==other and a!=b,'错合对越出一门')
                prior.update(added)
        labels={frozenset(xs):k for k,xs in COLS.items()}
        for book,record in rows.items():
            cols={labels[frozenset(seq)] for h,seq in record.values()}
            pulse=book==1040 or split and book in (990,1038)
            require(counts(cols)==((64,3,3,6,3,6) if pulse else (64,1,1,2,1,2)),(book,cols))
            print(int(split),int(editor),int(mix),book,*counts(cols),sep='\t')
    # 每对先分诊保存有序答集，再查两者合为单列的后果。病名错接与扩大禁语分别试。
    print('第一列\t第二列\t合并列\t分诊结果\t合并结果。各列序为可补套数、三七九问类、可补七九问类')
    for x,y,z in (('浮','本','浮'),('浮','自','浮自'),('浮','禁下','浮禁下'),
                  ('脉浮大','禁下','脉浮大禁下'),('浮','禁发','浮禁发'),
                  ('脉浮大','禁发','脉浮大禁发'),('浮','禁汗','浮禁汗'),
                  ('脉浮大','禁汗','脉浮大禁汗'),('浮','吴风温','浮吴风温'),
                  ('脉浮大','吴风温','脉浮大吴风温'),('浮','吴温病','浮吴温病'),
                  ('脉浮大','吴温病','脉浮大吴温病'),('脉浮大另浮','吴温病','脉浮大另浮吴温病')):
        require(set(COLS[x])|set(COLS[y])==set(COLS[z]) and counts([x,y])[0]==64,(x,y,z))
        print(x,y,z,counts([x,y]),counts([z]),sep='\t')
    require(counts(['浮','吴风温'])==(64,3,6,6,6,6) and
            counts(['浮吴风温'])==(48,3,5,5,4,4) and counts(['浮吴温病'])==(56,6,6,6,5,5) and
            counts(['脉浮大吴温病'])==(32,2,2,2,1,1) and counts(['脉浮大禁发'])==(0,1,1,1,0,0),
            '负对照分组变化')

def run(g,reading,pages=None,detail=False):
    excerpts=evidence(pages,detail)
    s,f=project(g,reading)
    report(s,f)
    return excerpts,s,f

if __name__=='__main__':
    import argparse
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--pages',type=Path,nargs=5,help='邵、何、马、费、陈原页')
    ap.add_argument('--detail',action='store_true')
    args=ap.parse_args()
    g=joined(read_document()['global'])
    run(g,build(g),args.pages,args.detail)
