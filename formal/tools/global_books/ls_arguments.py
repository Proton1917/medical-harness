"""《灵枢》《难经》动作、部位、条件与适用范围。引用只作索引，实参不以条号命名。"""

import re
from collections import Counter
from copy import deepcopy

from global_ledger import require

# 按原关系列出经复读的范围。一个名称可在不同句子充当病候、操作、部位或论说对象。
_PORTIONS={
    "守":"LS01.4@8-9,13-14 LS33.11@37 LS37.6@30 LS47.28@11",
    "所宜":"LS01.7@9 LS04.25@2","调整":"LS11.35@22,24",
    "补":("LS19.5@1-2 LS19.24@6,12 LS19.34@27 LS26.14@16 LS26.15@10 LS26.16@6 LS26.17@5 "
         "LS26.18@5-7 LS26.19@6 LS26.20@6 LS26.21@17 LS26.23@7 LS26.24@6-7 LS26.25@6 "
         "LS26.26@18,20-25,30-33 LS74.12@19 LS78.20@7 NJ69.3@1 NJ75.2@2"),
    "攻":"LS19.30@14-15","索":"LS19.37@24-25,31-32,36-37,41-42,46-47,51-52,68",
    "针数":"LS19.37@35,50","调":"LS19.40@3 LS33.4@28 LS47.23@8 LS78.3@42-43 LS78.20@5",
    "引":"LS26.14@10-11",
    "泻":"LS26.14@15 LS26.15@11 LS26.16@7 LS26.26@19 LS33.10@41 LS47.23@10 LS56.17@8-12 LS78.20@6 NJ69.3@2 NJ75.2@1",
    "补并留针":"LS26.22@6-8 LS26.26@27-29",
    "取":"LS33.8@7-17,19-22 LS42.11@22-29 LS47.26@13-14 LS47.27@20 NJ01.4@15",
    "用":"LS37.7@35 LS37.15@4-8 LS47.28@2-4,6,10 LS47.35@2-3 LS81.3@8",
    "操作":"LS42.16@24-26 LS50.6@15-19 LS50.10@14 LS56.12@6-7 LS71.6@21,27-30 LS78.3@10,22-23,58-59,63 LS78.4@16,35",
    "治":"LS47.32@11-12,14-15 LS55.3@17-18 NJ77.2@1-2",
    "宜味":"LS56.4@23-27","宜食":"LS56.5@1-8,10-21,28,34,40,46,52",
    "刺法":"LS56.12@2-5 LS56.18@27-30 NJ69.8@2-3,6-7 NJ69.11@1-3",
    "取穴":"LS56.17@13-14 LS71.15@25,30-31 LS74.9@12,14 LS74.12@17-18 NJ42.15@11 NJ62.17@9 NJ69.3@6 NJ69.19@1-5",
    "所调":"LS64.18@1-12","法":"LS71.16@30-33,38-45 NJ16.21@7,9,11",
    "刺处":"LS74.8@8,10,12-13","避":"LS77.10@27-28 LS77.11@43",
    "反实":"NJ08.14@1-2","反补":"NJ08.15@2,4","断句":"NJ14.8@10 NJ57.7@12",
    "显现":"NJ14.30@7","用以":"NJ22.8@23-24","治所":"NJ30.6@5,9,14",
    "当归":"NJ30.13@2-3","替作":"NJ69.17@5-6","取气于":"NJ75.6@1","置气于":"NJ75.6@2",
    "手法":"NJ78.3@6-7","入针":"NJ78.3@9","造成":"NJ78.11@1-2",
}


def _expand(spec):
    for clause in spec.split():
        base,ranges=clause.split("@")
        for span in ranges.split(","):
            a,_,b=span.partition("-")
            for j in range(int(a),int(b or a)+1):
                yield f"{base}@{j}"


_KEYS={k:r for r,spec in _PORTIONS.items() for k in _expand(spec)}
_QUOTED={"LS47.28@2","LS47.28@3","LS47.28@4","LS47.28@6","NJ08.14@1","NJ08.14@2",
         "NJ69.17@5","NJ69.17@6","NJ75.2@1","NJ75.2@2","NJ77.2@1","NJ77.2@2","NJ78.11@1","NJ78.11@2",
         *(f"NJ69.19@{j}" for j in range(1,6))}
_POINTS={"阴陵泉","大迎","天突","三里","气街","天柱","大杼","眉本","客主人","天容","廉泉","下陵三里"}
_PHASE={"火":"心","水":"肾","木":"肝","金":"肺","土":"脾"}
_FOOD={
    "脾":["粳米饭","牛肉","枣","葵"],"心":["麦","羊肉","杏","薤"],
    "肾":["大豆黄卷","猪肉","栗","藿"],"肝":["麻","犬肉","李","韭"],"肺":["黄黍","鸡肉","桃","葱"],
}
_EVIDENCE=(
    ("類經","诸热病死生刺法","苛軫鼻，索皮於肺，不得，索之火，火者心也。"),
    ("黃帝內經靈樞註證發微","热病","苛軫鼻，索皮於肺；不得，索之火。火者，心也。"),
    ("黃帝內經太素","热病相关注","不得求於肝輸穴也。以肝為木，剋土故名也。"),
    ("黃帝內經太素","热病相关注","血脈索於心輸，不得索之腎輸者，水剋火也。"),
    ("類經","九针十二原相关注","二十七經絡所行之氣，皆在五腧之間也。"),
    ("類經","本输相关注","故足有太陽膀胱經，則手有太陽小腸經；足有陽明胃經，則手有陽明大腸經；足有少陽膽經，則手有少陽三焦經"),
    ("黃帝內經太素","十二邪","故二陰一陽並須留針以緩。"),
    ("類經","口问相关注","手少陰，心經也。心主，手厥陰經也。足少陽，膽經也。"),
    ("類經","刺有五节振埃","無過一里，如人行一里許也"),
    ("黃帝內經太素","十二邪","肺主為噦，取手太陰、足少陰。唏者，陰與陽絕"),
    ("類經","顺气一日分为四时相关注","故凡經滿而血者、病在胃及因飲食內傷者，當取各經之合也。"),
)


def _site(word):
    from global_terms import components
    if word in _POINTS:
        return dict(type="point",name=word)
    if word in ("井","荥","俞","经","合"):
        return dict(type="point_class",kind=word)
    if word.startswith("其") and word[1:] in ("阳明荥","阳明输","少阳荥","少阳输"):
        return dict(type="channel",channel=word[1:3],limb=None,limb_from="臂足所病",point_class=word[3])
    if m:=re.fullmatch("(手太阴|手少阴|足少阴|足太阳|心主)(输|荥)(眉本)?",word):
        return dict(components(m[1]) or dict(type="channel",channel=m[1],limb=None),
                    point_class=m[2],site=m[3])
    if word=="足太阳眉本":
        return dict(components("足太阳"),site="眉本")
    if word=="天柱经夹颈":
        return dict(type="site",name="天柱",region="夹颈")
    if word=="手大指爪甲上与肉交":
        return dict(type="site",limb="手",digit="大指",region="爪甲上与肉交")
    if word in ("主病者","视主病者","所在分肉间","其会之气穴","其原","本经"):
        return dict(type="relative_site",selector=word,selected=None)
    if word in ("气","虚实"):
        return dict(type="attribute",name=word)
    if word in ("心主","诸阳"):
        return dict(type="channel" if word=="心主" else "collection",name=word)
    return components(word) or dict(type="site",name=word)


def _food(s,v):
    if s in ("黄色","青色","黑色","赤色","白色"):
        return dict(operator="preference",basis="color",color=s[0],taste=v)
    if "色" in s:
        return dict(operator="preference",basis="organ_color",organ=s[0],color=s[-1],taste=v)
    group=_FOOD[s[0]]
    return dict(operator="preference",basis="organ_disease",organ=s[0],food=v,
                category=["谷","畜","果","菜"][group.index(v)],quantity=None)


def _seek(f,v):
    if "于" in v:
        feature,place=v.split("于")
        return dict(operator="seek",feature=feature,target=_site(place),stage="initial")
    previous=f["args"]["preceding_target"]
    feature,origin=previous.split("于")
    return dict(operator="seek",feature=feature,target=_site(_PHASE[v]),phase=v,stage="subsequent",
                prior=dict(feature=feature,site=origin,result="不得"),
                rival=dict(strength="forbidden",target=_site(_PHASE[v]),after_failure=False))


def _limits(base,n,s,v):
    # 每个限定附于其所说明的动作、处或时间，不向同名对象传播。
    if base=="LS19.5":
        if n==1:
            return dict(type="relative_site",name=v,selected=None,readings=["三阴交","足太阴之上"])
    if base=="LS19.24":
        return dict(_site(v),associated_site="三阳之络" if n==6 else "三阳于下")
    if base=="LS26.26" and n in (18,19):
        return dict(_site(v),preceding_term="足少阴",attached_to="本句唏" if s=="足少阴唏者" else "上句哕")
    if base=="LS33.8" and n in (13,16,17):
        return dict(_site(v),previous=["足太阴","足阳明"] if n==13 else ["天柱","大杼"],
                    response="气不下" if n==13 else "不应")
    if base=="LS56.17":
        if n==14:
            return dict(type="relative_site",origin="季胁",direction="下",
                        distance=dict(numerator=1,denominator=1,unit="cun",dimension="length"))
        if n==13:
            return dict(type="collection",members=["上","下"])
    if base=="LS71.15" and n in (30,31):
        return dict(type="channel",channel="阴跷" if n==30 else "阳跷",region="两跷之下")
    if base=="LS74.12":
        if n==17:
            return dict(type="collection",members=["天府","大杼"],count=3,unit="痏",distribution=None)
        if n==18:
            return dict(type="site",name="中膂",after=["天府","大杼"])
        return dict(type="collection",members=[_site("足太阴"),_site("手太阴")])
    if base=="NJ69.3" and n!=6:
        return dict(type="relative_site",relation="母" if n==1 else "子",relative_to="病经",selected=None)
    if base=="NJ75.2":
        return dict(type="direction",name=v,element="火" if v=="南方" else "水")
    return _site(v)


def _treatment(base,n,s,r,v):
    if base=="LS64.18":
        side,limb,channel,segment=re.fullmatch("(左|右)(手|足)(太阳|阳明|少阳)(上|下)",v).groups()
        return dict(operator="selection",basis="paired_tones",pair=s.split("与"),
                    action="调",target=dict(type="channel",side=side,limb=limb,channel=channel,segment=segment))
    if base=="LS19.30":
        return dict(operator="selection",action="攻",observed_side="左" if n==14 else "右",
                    target=dict(type="side",side=v),selection="contralateral",stop="血变")
    if base=="NJ01.4":
        return dict(operator="examination",method="候脉",site="寸口",channel=_site("手太阴"))
    if base=="NJ69.19":
        return dict(operator="selection",action="取穴",season=s,target=_site(v),source_role="quoted_question")
    if base=="NJ75.2":
        return dict(operator="selection",action=r,target=_limits(base,n,s,v),
                    regional_states=[dict(region="东方",state="实"),dict(region="西方",state="虚")])
    if base=="NJ75.6":
        return dict(operator="movement",action=s,theme="气",relation=r,
                    reference=v,role="source" if r=="取气于" else "placement")
    if base=="NJ69.17":
        return dict(operator="substitution",original=s,replacement=v,allowed=False)
    if base=="NJ78.11":
        # 保留一条禁令的两个分量，不反推发生了其中任何操作。
        return dict(operator="restriction",action=s,prohibited=(
            [["实","再实"],["虚","再虚"]] if n==1 else [["不足","损"],["有余","益"]]))
    if base in ("NJ08.14","NJ08.15"):
        return dict(operator="action",actor=s,action=r.removeprefix("反"),
                    target=([_site(x) for x in v] if r=="反补" else [dict(type="region",name=v)]),
                    assessment="contrary",recommended=False)
    if base in ("LS55.3","NJ77.2"):
        return dict(operator="action",actor=s,action="治",stage=v,
                    context="刺其未病" if base=="LS55.3" else "问中引经",positive=n!=18)
    if base=="LS47.32":
        return dict(operator="sequence",action="治",origin=s.removeprefix("病生于"),
                    order=list("阴阳" if n in (11,12) else "外内"),position=1 if n in (11,14) else 2,target=v)
    if base=="LS47.35":
        return dict(operator="action",action="和",instrument=v[0],target=v[-1],basis="分部")
    if base=="LS81.3":
        return dict(operator="action",action="合用",material=v,preparation=None,amount=None,
                    episode="猛疽化脓",after="排脓")
    if base=="LS19.37" and r=="针数":
        return dict(operator="measurement",instrument=dict(type="needle",ordinal=6 if n==35 else 4),
                    count=dict(dimension="count",value=59,unit="刺"),site="肤肉" if n==35 else "骨")
    if r=="调" and v=="虚实":
        return dict(operator="action",action="调",axis=["虚","实"],
                    bearer="四海" if base=="LS33.4" else "经脉",actor="刺者" if s=="刺者" else None)
    if r in ("取","取穴","泻","补","补并留针","调","刺处"):
        x=dict(operator="selection",action="补" if r=="补并留针" else r,target=_limits(base,n,s,v))
        if r=="补并留针":
            x.update(additional_action="留针",duration=None)
            if v=="心主":
                x["target"]=dict(_site("手厥阴"),source_name="心主")
        if s=="医者":
            x["actor"]=s
        if base=="LS56.17":
            x.update(region={8:"上",9:"上",10:"上",11:"下",12:"下"}.get(n,"上下"))
        if base=="LS19.5":
            x.update(duration="久留",stop="热行")
        if base=="LS33.10":
            x.update(count_by_distance={"近":1,"远":3},unit="下",speed="疾")
        if base=="LS19.24":
            x["layer"]="皮" if n==6 else "肌"
        if base=="LS74.9":
            x["limit"]=dict(relation="不超过",reference=dict(event="人行",distance=1,unit="里")) if n==12 else dict(stop="血变")
        return x
    return None


def _operation(base,n,s,r,v):
    if base=="LS42.16":
        return dict(operator="action",context="比喻",actor="匠人",action=["磨","砺","削斫"][n-24],
                    target=["斧斤","刀","材木"][n-24],clinical=False)
    if base=="LS50.6":
        return dict(operator="action",method="灸",intent=s[-1],action=v,
                    target="艾" if n==18 else "火",endpoint=n in (16,19),speed="疾" if n==17 else None)
    if base=="LS50.10":
        return dict(operator="sequence",method="毫针",site="气街",after="按其处良久",action=v)
    if base=="LS56.12":
        return dict(operator="sequence",condition=s,order=["泻胀之血络","调经"],
                    position=2 if v=="调经" else 1,action=v,restatement=n>=6)
    if base=="LS56.18":
        return dict(operator="adjustment",severity="间" if n<=28 else "甚",value=v,
                    axis="深浅" if n in (27,29) else "多少")
    if base=="LS71.6":
        return dict(operator="action",method=s,action=v,hand="左" if n==28 else None,
                    target={21:"肉",27:"分肉",28:"肤",29:"针",30:"神"}[n])
    if base=="LS71.16":
        # 药物方圆和针法方圆不能互用。次序只在原句明确先后时加入。
        row=dict(operator="action",method=s,action=v,pattern="圆" if s=="泻" else "方")
        if n==39:
            row.update(hands={"左":["引","枢"],"右":["推","肤"]})
        if n in (30,31,32,38,40,43,44,45):
            row["steps"]={30:["切","转"],31:["疾","徐出"],32:["伸","迎"],38:["外引皮","当门"],
                          40:["微旋","徐推"],43:["微留"],44:["疾出"],45:["推皮","盖外门"]}[n]
        if n==44:
            row["trigger"]="气下"
        return row
    if base in ("LS78.3","LS78.4"):
        instrument=({"第一针":1,"第三针":3,"第七针":7}.get(s) if base=="LS78.3"
                    else {"鍉针":3,"圆利针":6}[s])
        return dict(operator="action",instrument=dict(type="needle",ordinal=instrument),
                    action=v,axis={10:"深浅",22:"按脉",23:"陷入",58:"进速",59:"留时",63:"出针",
                                   16:"按脉",35:"深浅"}[n],amount=None)
    if base=="LS37.15":
        return dict(operator="adjustment",phase=s,value=v,axis={4:"深浅",5:"留时",6:"深浅",7:"出速",8:"数"}[n])
    if base=="LS47.28":
        return dict(operator="action",method=v.removeprefix("单"),sole=v.startswith("单"),source="大数")
    if base=="LS37.7":
        return dict(operator="sequence",action="引导",instrument="言语",next="切而验之")
    if base=="NJ69.8":
        spring=n in (2,3)
        row=dict(operator="action",season=list("春夏" if spring else "秋冬"),goal="一阴" if spring else "一阳",
                 stage="initial" if n in (2,6) else "after_qi")
        if n in (2,6):
            row.update(depth="沉" if spring else "浅浮",region=list("肾肝" if spring else "心肺"))
        else:
            row.update(action="引持" if spring else "推内",direction="阳" if spring else "阴",
                       paired_variant="阴" if spring else "阳",trigger="得气")
        return row
    if base=="NJ69.11":
        return dict(operator="action",context=s,action=v,hand="左" if n==2 else None,
                    site="所针营俞" if n!=1 else None,trigger="气散" if n==3 else None)
    if base=="NJ78.3":
        return dict(operator="action",action=v,site="所针营俞",previous="左手按所针处",
                    trigger="气来如动脉" if n==9 else None,obtained_qi_required=False)
    raise ValueError((base,n,s,r,v))


def describe(key,f):
    if key not in _KEYS:
        return None
    base,position=key.split("@")
    n=int(position)
    s,r,v=f["subject"][1],f["relation"],f["object"][1]
    require(r==_KEYS[key],key)
    if r in ("宜食","宜味"):
        value=_food(s,v)
    elif r=="守":
        value=dict(operator="attention",actor=s,focus=v,role="诊察" if base=="LS01.4" else "守则")
    elif r=="所宜":
        value=dict(operator="suitability",domain=s,memberwise=True,axis="病形" if s=="病" else "九针形制",
                   assignments=None)
    elif r=="调整":
        value=dict(operator="adjustment",method=s,criteria=["少长","大小","肥瘦"],
                   transferred_from="针刺" if n==24 else None,amount=None)
    elif r=="索":
        value=_seek(f,v)
    elif r=="引":
        value=dict(operator="movement",agent=s,direction=v)
    elif s=="律":
        value=dict(operator="association",basis="六与律",source=s,aspect=v)
    elif r=="避":
        value=dict(operator="avoidance",agent=s,exposure=v.split("如")[0],comparison="矢石" if "如" in v else None)
    elif r=="断句":
        value=(dict(operator="reading",exhale=2,inhale=2,beats=1,unit="至") if n==10 else
               dict(operator="reading",after=["阴阳俱浮","温病之脉"],punctuation="句号"))
    elif r=="显现":
        value=dict(operator="assessment",bearer=s,feature="独见",positive=False,condition="平和")
    elif base=="NJ16.21":
        value=dict(operator="association",division=s,model=v,region={"上部":"胸以上至头","中部":"膈以下至脐","下部":"脐以下至足"}[s])
    elif r=="用以":
        value=dict(operator="purpose",carrier="别络",count=15,sites=["寸口","人迎"],goal=v)
    elif r=="治所":
        value=dict(operator="location",source=s,site=v,landmark="玉堂" if n==5 else "脐",
                   offset={5:dict(direction="下",unit="fen",numerator=16,denominator=1,dimension="length"),
                           9:dict(direction="旁",distance=None),
                           14:dict(direction="下",unit="cun",numerator=1,denominator=1,dimension="length")}[n])
    elif r=="当归":
        value=dict(operator="association",domain="天干",from_stem=s,to_stem=v,relation="当归")
    else:
        value=_treatment(base,n,s,r,v) or _operation(base,n,s,r,v)
    value.update(context=s,relation=r,modality=f["strength"],direction_of_rule="forward",
                 role="variant" if f["mode"]=="异文" else "quotation" if key in _QUOTED else
                 "commentary" if r=="断句" else "main")
    if f["when"]!=["and"]:
        value["conditions"]=deepcopy(f["when"])
    if f["time"]:
        value["timing"]=dict(role=f["time_role"],term=deepcopy(f["time"]))
    return value


# 同一行的代词补引，保留底本分项的原先引文。
CORRECTIONS={}
SUPPLEMENT={
    "LS01.4@5":("小鍼之要，易陳而難入","请言其道引出下句题目。"),
    "LS01.15@62":("復下三里三寸，為巨虛上廉","大肠属上的上回指上廉。"),
    "LS01.15@63":("復下上廉三寸，為巨虛下廉也","小肠属下的下回指下廉。"),
    "LS01.20@15":("三焦者，中瀆之府也","水道出焉的焉承三焦。"),
    "LS04.26@2":("病在皮膚無常處者，取以鑱鍼於病所","肤白勿取承本句病处和针名。"),
    "LS19.26@2":("臂陽明有入頄徧齒者，名曰大迎","下齿龋取之承前句大迎。"),
    "LS26.13@3":("黃帝曰：願聞口傳。","下次问话始说口传，本句口问与之有别。"),
    "LS33.2@19":("海有東南西北，命曰四海。","凡此四者是人身四海，此处另明所应四海。"),
    "LS33.10@8":("夫氣之令人脹也，在於血脈之中邪，藏府之內乎。","三者皆存焉回指血脉、脏、腑。"),
    "LS37.7@14":("夫衝脈者，五藏六府之海也","皆禀焉回指冲脉。"),
    "LS42.9@16":("春生夏長，秋收冬藏，是氣之常也","人亦应之承四时各有所主。"),
    "LS47.22@21":("坐私傳之也","先师所禁的对象承后句私传。"),
    "LS64.2@11":("願聞二十五人之形，血氣之所生別","不能明之承所问二十五人之形。"),
    "LS71.3@23":("天有晝夜。人有臥起。","昼夜、卧起成对。"),
    "LS78.12@9":("風雨從南方來者，為虛風","弗犯指上文虚风。"),
    "LS78.14@56":("余唯獨為東苑勞神乎，何其異也。","不然所否的是黄帝的独为东苑劳神之问。"),
    "LS78.20@9":("治此諸邪，奈何。","取治对象来自本段所问。"),
    "LS81.2@18":("血氣已調，形氣乃持。","切而调之所调据下文血气已调。"),
}


def _ordering(read):
    orders=[]
    for first,last in (("LS47.32@11","LS47.32@12"),("LS47.32@14","LS47.32@15"),
                       ("LS56.12@2","LS56.12@4"),("LS56.12@3","LS56.12@5")):
        a,b=[describe(k,read(k)) for k in (first,last)]
        require(a["order"]==b["order"] and a["context"]==b["context"] and
                (a["position"],b["position"])==(1,2) and
                all(r["timing"]["role"]=="result" for r in (a,b)),(first,last))
        orders.append(dict(items=[first,last],context=a["context"],order=a["order"]))
    return orders


def _search_trials(read):
    cases=[]
    for j in (25,32,37,42,47,52):
        a,b=[f"LS19.37@{t}" for t in (j-1,j)]
        x,y=read(a),read(b)
        entry=describe(b,y)
        failed="索"+x["object"][1]+"不得"
        common=x["when"][1:]
        require(x["subject"]==y["subject"] and y["when"]==["and",*common,failed] and
                entry["prior"]["feature"]==describe(a,x)["feature"] and
                read(f"LS19.37@{j+1}")["object"][1]==entry["target"]["organ"],b)
        cases.append(dict(first=a,next=b,requires=[*common,failed],
                          primary="先索不得且本支条件齐，才触发续索。",
                          rival="按不得索断句，禁止另索。" if j in (25,37,47) else
                                "依同句型试读禁止，未以其他位置的注文代本处证据。",
                          relation="若把两种读法合用于同案、同次、同一对象，宜索与禁索相反。"))
    return cases


def _distribution(read):
    bindings={}
    for k,size in (("LS01.8@14",27),("LS01.17@3",6),("LS01.17@4",6),
                   ("LS01.25@2",2),("LS26.23@2",2),("LS33.15@1",2),("LS15.14@11",11),("LS37.7@14",11),
                   ("NJ08.18@2",5),("NJ08.18@3",5),("NJ08.18@4",5)):
        f=read(k)
        members=f["args"]["members"]
        require(f["quantifier"]=="forall" and len(members)==size and
                len({str(m) for m in members})==size,k)
        bindings[k]=dict(size=size,distribution=f["args"]["distribution"])
    require(Counter(x["kind"] for x in read("LS01.8@14")["args"]["members"])=={"经脉":12,"络脉":15}
            and read("LS01.8@14")["args"]["targets"]==["井","荥","腧","经","合"],"五腧")
    require(read("LS01.17@3")["args"]["paired_channels"]==read("LS01.17@4")["args"]["paired_channels"]
            and read("NJ08.18@2")["args"]["members"]==list("青赤黄白黑") and
            all(read(k)["strength"]=="expected" for k in ("NJ08.18@3","NJ08.18@4")),"合手及应脉")
    return bindings


def _queries(rows):
    def matches(value,query):
        if isinstance(query,dict):
            return isinstance(value,dict) and all(k in value and matches(value[k],v) for k,v in query.items())
        return query==value
    output=[]
    for subset,query,want in (
        ("LS19.30@14-15",dict(observed_side="左",target=dict(side="右")),["LS19.30@14"]),
        ("LS19.30@14-15",dict(observed_side="左",target=dict(side="左")),[]),
        ("LS19.37@35,50",dict(instrument=dict(ordinal=6),count=dict(value=59)),["LS19.37@35"]),
        ("LS19.37@35,50",dict(instrument=dict(ordinal=59)),[]),
        ("LS26.22@6-8",dict(target=dict(limb="手"),additional_action="留针"),["LS26.22@6","LS26.22@7"]),
        ("LS33.8@13,16-17",dict(target=dict(response="气不下")),["LS33.8@13"]),
        ("LS33.8@13,16-17",dict(target=dict(response="不应")),["LS33.8@16","LS33.8@17"]),
        ("LS47.32@11-12,14-15",dict(origin="内",position=1,target="阳"),[]),
        ("LS56.4@23-27 LS56.5@28,34,40,46,52",dict(basis="color",color="青",taste="酸"),["LS56.4@24"]),
        ("LS56.4@23-27 LS56.5@28,34,40,46,52",dict(basis="organ_color",color="青",taste="酸"),[]),
        ("LS64.18@1-12",dict(target=dict(side="左",limb="手",channel="阳明",segment="上")),
            ["LS64.18@2","LS64.18@3"]),
        ("NJ69.8@2-3,6-7",dict(stage="initial",direction="阳"),[]),
        ("NJ69.8@2-3,6-7",dict(trigger="得气",direction="阴"),["NJ69.8@7"]),
        ("NJ75.6@1-2",dict(action="补",reference="营"),[]),
        ("NJ08.15@2,4",dict(recommended=True),[]),
    ):
        keys=list(_expand(subset))
        hits=[k for k in keys if matches(rows[k],query)]
        require(hits==want,(query,hits))
        output.append(dict(scope=keys,query=query,hits=hits))
    return output


def generate(research,read,overrides):
    locs={l["key"]:l for l in research["locations"]}
    rows={}
    original={}
    for k,relation in _KEYS.items():
        base,n=k.split("@")
        loc=locs[base]
        i=loc["items"][int(n)-1]
        f=read(k)
        require(i["id"]==k and i["quote"]==loc["text"][i["start"]:i["end"]] and relation==i["relation"]
                and (i["subject"],i["object"],i["mode"])==(f["subject"][1],f["object"][1],f["mode"])
                and (i["layer"]=="引文")==(k in _QUOTED),k)
        rows[k]=describe(k,f)
        if alt:=overrides.get(k,{}).get("original"):
            other=describe(k,alt)
            if other!=rows[k]:
                original[k]=other
    require(Counter(k[:2] for k in rows)=={"LS":234,"NJ":48} and
            set(original)=={"LS26.26@18","LS26.26@19"},"原读与采用的动作对象")
    for k,(q,_) in SUPPLEMENT.items():
        require(q in locs[k.split("@")[0]]["text"],k)
    return dict(applications=rows,original=original,orders=_ordering(read),search=_search_trials(read),
                queries=_queries(rows),
                distribution=_distribution(read),operators=dict(Counter(v["operator"] for v in rows.values())),
                witnesses=[dict(book=b,section=s,quote=q,url=f"https://jicheng.tw/tcm/book/{b}/index.html")
                           for b,s,q in _EVIDENCE])


def verify(research,read,overrides,data):
    require(data==generate(research,read,overrides),"灵枢难经实参重放")
    rows=data["applications"]
    for k,app in rows.items():
        f=read(k)
        require(app["modality"]==f["strength"] and ("timing" in app)==bool(f["time"]) and
                app.get("conditions",["and"])==f["when"],k)
    for i in (18,19):
        k=f"LS26.26@{i}"
        require(rows[k]["context"]=="唏" and data["original"][k]["context"]=="足少阴唏者",k)
    require([rows[k]["instrument"]["ordinal"] for k in ("LS19.37@35","LS19.37@50")]==[6,4] and
            all(rows[k]["count"]["value"]==59 for k in ("LS19.37@35","LS19.37@50")),"针序与刺数")
    require(rows["LS19.37@32"]["conditions"]==["and","寒汗出","索脉于心不得"] and
            rows["LS19.37@52"]["conditions"]==["and","啮齿耳青","索骨于肾不得"],"承前")
    require(rows["LS19.30@14"]["target"]["side"]=="右" and rows["LS19.30@15"]["target"]["side"]=="左",
            "左右强与所攻")
    require(rows["LS56.4@24"]["taste"]=="酸" and rows["LS56.5@28"]["taste"]=="甘" and
            rows["LS56.5@10"]["food"]=="大豆黄卷","色、脏色与病宜食")
    require(rows["LS64.18@2"]["target"]==rows["LS64.18@3"]["target"] and
            rows["LS64.18@2"]["pair"]!=rows["LS64.18@3"]["pair"],"同处不反推同一音对")
    require(rows["NJ69.8@3"]["direction"]==rows["NJ69.8@7"]["paired_variant"]=="阳" and
            rows["NJ69.8@7"]["direction"]==rows["NJ69.8@3"]["paired_variant"]=="阴","方向异读")
    require(rows["NJ69.17@5"]["allowed"] is False and rows["NJ08.15@2"]["recommended"] is False
            and rows["NJ30.13@2"]["domain"]=="天干","禁令、反治与天干")
