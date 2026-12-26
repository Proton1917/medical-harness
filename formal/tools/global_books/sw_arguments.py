"""《素问》论元与适用范围。只对列明出处赋角色，查询结果不补逆命题。"""
from collections import Counter
from global_ledger import require

# 分项位置只界定已核范围，不作施事、对象或病者编号。
_SCOPE="""
03.18:3-7 03.28:1,5,12-13 03.29:4,11 03.30:4 03.31:4,11 03.32:4,11 05.5:11 05.6:13-14 05.8:9-10
05.10:10,16-19 05.12:7,9,18-21,23-30 05.13:7,12-15,17-24 05.14:7,17,19-24 05.15:7,12-15,17-24
05.16:7,12-15,17-24 05.32:1-3 05.39:9-12 08.8:1 08.27:1-5 08.40:12 08.43:2-3,5-6 08.44:2-3,5-6,8-9
08.46:1-5 08.55:1-4 08.61:1 08.62:1 12.4:13 12.5:11 12.6:7 12.7:8 12.55:9,12-13 17.11:2-3 17.12:10
17.16:1-2 17.26:1-5 17.40:1,10 19.37:9,13,17,21,25,27 19.46:1,4 19.74:9 21.4:3,5,7 21.5:1-5
21.20:1-3 21.21:1-3,5-7 21.22:1-3,5-7 21.28:1 21.34:1,6,11,16,21 21.40:2-6 21.41:2-6 21.48:2-6
21.52:1 25.3:2 25.6:1 25.9:9 25.43:1 29.7:1 31.34:1-2 35.55:12-16 35.59:17 39.14:1 39.39:3
42.23:10-14 42.42:13 42.43:10 46.16:1 46.42:2 46.45:8 46.47:3-4 50.4:12-17 50.13:2-5 50.36:5
56.4:3 56.5:2,10,14,20,24 56.6:2 60.4:13 60.11:3 60.14:1,3,5-9 60.15:1-6 60.16:1-5 60.19:5-6
60.23:11 60.28:6 62.69:1 62.70:8-9 63.6:6 63.17:4 63.22:1-5 65.3:9-12 65.5:16-17 66.11:4-5 66.49:8
66.50:8 66.51:10 66.52:1-7 66.53:10 66.54:10 66.55:2-8 66.58:3-8 66.59:10 66.60:10 66.61:2-8
66.62:10 66.63:10 66.64:2-8 69.22:5,11,17,23,29 69.23:2-5 70A.10:2 70A.13:2 70A.16:2 70A.19:2
70A.21:2 71B.10:1-2,4-6 71B.19:1-2 71C.8:2 71C.27:1-2 71C.29:3-4 71C.57:11-12,16-17 74A.31:6
74B.22:2-3,5-6,8-9,11-12,14-15,17-18 74C.20:1-2 74C.21:1,3,5,7,9 74C.33:4,7,10,13,16 74C.40:8-9
74C.44:4-9 74C.52:2-5 74D.18:1-2,5 74D.21:1-2 75.4:5 75.30:4-5 79.4:4 79.14:4 79.26:5 79.36:16
72.6:2,5,8,11,14 72.8:2-3,11,17,23,29 72.16:11,14 72.17:14,19 72.18:13,23 72.19:27 72.22:22-23
72.26:37-38 73.19:4,15,35
"""


def _keys():
    for group in _SCOPE.split():
        row,parts=group.split(":")
        for p in parts.split(","):
            bounds=p.split("-")
            for j in range(int(bounds[0]),int(bounds[-1])+1):
                yield f"SW{row}@{j}"


KEYS=tuple(_keys())
_INDEX=frozenset(KEYS)
_DIRECTIONS=dict(zip(("SW05.12","SW05.13","SW05.14","SW05.15","SW05.16",
                      "SW66.52","SW66.55","SW66.58","SW66.61","SW66.64"),
                     ["东方","南方","中央","西方","北方"]*2))
_DOMAIN={w:kind for kind,terms in [
    ("season","春 夏 长夏 秋 冬"),("taste","酸 苦 甘 辛 咸"),
    ("affect","喜 怒 忧 思 悲 恐 喜怒 暴喜 暴怒"),("climate","风 寒 热 湿 燥 寒暑"),
    ("viscus","肝 心 脾 肺 肾 胃 胆 五脏 六腑"),("exposure","天邪 水谷寒热 地湿"),
    ("activity","久视 久卧 久坐 久立 久行"),("tissue","皮毛 筋 肉 骨 皮肉筋脉"),
    ("substance","精 气 血 味 形"),("yin_yang","阴 阳")] for w in terms.split()}

# 槽位按句法和方向共用，输入词形保留。非对称关系不作自动反向替换。
_ROLES={
    "星":("correspondence","region","star"),"春气所在":("correspondence","region","site"),
    "实":("action","agent","filled_site"),"因":("dependence","process","season"),
    "取决于":("dependence","dependent","decider"),"荣":("manifestation","organ","site"),
    "欲":("preference","organ","taste"),"出自":("origin","method","region"),
    "禀于":("origin","received","supplier"),"散于":("distribution","distributed","organ"),
    "禀气于":("supply","recipient","supplier"),"至":("movement","bearer","destination"),
    "汗出于":("attribution","circumstance","organ"),"食味":("diet","organ","taste"),
    "恶":("aversion","organ","object"),"化液":("correspondence","organ","fluid"),
    "关于":("association","condition","organ"),"痹聚":("localization","circumstance","organ"),
    "或在":("localization","condition","possible_site"),"先起于":("origin","condition","initial_site"),
    "本":("localization","condition","root"),"末":("localization","condition","branch"),
    "气量":("extent","bearer","level"),"调":("action","condition","regulated_site"),
    "中":("action","method","struck_structure"),"痏数依据":("count","condition","basis"),
    "后继":("sequence","prior","following"),"调节":("action","condition","response"),
    "畏":("aversion","organ","feared_qi"),"同化":("correspondence","phenomenon","season"),
    "取数":("count","condition","number_family"),"化时":("timing","condition","relative_phase"),
    "差":("extent","severity","displacement"),"泻味":("drain","host","taste"),
    "病出":("origin","disease_pattern","organ"),"度":("assessment","activity","examined"),
    "补":("supplement","case","site"),"可出":("release","reservoir","substance"),
}
_FACETS={"在人":"human","在色":"color","在音":"tone","在声":"voice","在变动":"movement",
         "在味":"taste","在志":"affect","志":"affect","在气":"qi","眚":"calamity"}
_POSITIONS={"生于":"生","藏于":"藏","部于":"部","治于":"治"}
_SETS={"脑髓骨脉胆女子胞":["脑","髓","骨","脉","胆","女子胞"],
       "胃大肠小肠三焦膀胱":["胃","大肠","小肠","三焦","膀胱"]}
_SITES={"项大椎":("项","大椎"),"两季胁间":("季胁","两间"),"肩上陷处":("肩","上陷处"),
        "背俞陷处":("背俞","陷处"),"齐下三寸关元":("脐","关元"),"膝下三寸分间":("膝","分间"),
        "巅上一处":("巅","上"),"足阳明跗上动脉":("足阳明","跗上动脉"),"膺中陷骨间":("膺","中陷骨间")}
_METHODS={
    "昼夜五分":dict(period=["昼","夜"],parts=5,equal_parts=None),
    "去踝五寸按再当踝弹":dict(anchor="踝",steps=[dict(hand="左",act="按",distance=5,unit="寸"),
                                          dict(hand="右",act="弹",distance=0,unit="寸")]),
    "折半两乳间距，另取草度去半以两隅相拄":dict(baseline="两乳间距",fold_ratio=[1,2],second_removed=[1,2],corners=2),
    "入一旁四":dict(center=1,adjacent=4,total=5),
    "疾出去盛血":dict(speed="疾",act="出",effect_sought="去盛血"),
    "指别":dict(instrument="指",features=["小","大","滑","涩","浮","沉"]),
    "目察":dict(instrument="目",feature="五色"),
}


def _roles(key,f):
    block=key.split("@")[0]
    r=f["relation"]
    s,v=f["subject"][1],f["object"][1]
    if r in ("胜","伤"):
        require(s in _DOMAIN and v in _DOMAIN,key)
        local=dict(domain=_DOMAIN[s],region=_DIRECTIONS.get(block))
        if r=="胜":
            require(_DOMAIN[s]==_DOMAIN[v],key)
            return dict(operator="dominates",winner=s,defeated=v,**local)
        return dict(operator="injury",factor=s,affected=v,affected_type=_DOMAIN[v],**local)
    if r=="主":
        if v in ("目","耳","鼻","舌","口"):
            return dict(operator="governs",controller=s,opening=v)
        # “其主肾也”是心以肾为主。髓以脑为主不据此纳入五脏制胜循环。
        return dict(operator="governs",controller=v,governed=s,domain="marrow" if s=="髓" else "viscera")
    if r=="收受":
        return dict(operator="correspondence",bearers="五脏",cycle="四时",distributor="各",affirmed=v=="有")
    if r=="藏精于":
        return dict(operator="storage",region=s,substance="精",repository=v)
    if r in _FACETS:
        return dict(operator="correspondence",region=s,facet=_FACETS[r],value=v)
    if block=="SW50.13":
        return dict(operator="localization",organ=s,aspect=_POSITIONS[r],position=v,
                    axis="left_right" if v in ("左","右") else "exterior_interior")
    if r=="生于":
        return dict(operator="origin",origin=v,products=_SETS.get(s,[s]))
    if r=="化":
        if s=="非司岁物":return dict(operator="extent",bearer=s,property="化",variation=["浅","深"])
        return dict(operator="transformation",source=s,product=v)
    if r=="方式":
        return dict(operator="method",purpose=s,procedure=v,**_METHODS.get(v,{}))
    if r=="转为":
        return dict(operator="transition",initial=s,final=v,domain="seasons" if block=="SW17.11" else "course")
    if r=="至而死":
        return dict(operator="transition",origin=s,terminal_organ=v,phase="逆行",outcome="死")
    if r in ("淫气病","淫气害","淫气伤"):
        return dict(operator="injury",circumstance=s,factor="淫气",affected=v,affected_type="viscus")
    if r=="主时":
        if v=="七十二日":return dict(operator="duration",organ=s,amount=72,unit="日",basis="主时")
        return dict(operator="correspondence",organ=s,season=v)
    if r=="主治经":
        return dict(operator="correspondence",organ=s,limb=v[0],channels=[v[1:3],v[3:]])
    if r=="日":
        return dict(operator="timing",organ=s,stems=list(v),match="any")
    if r=="先受邪":
        return dict(operator="sequence",condition=s,first_affected=v,phase=f["time"])
    if r=="使":
        return dict(operator="service",agent=v,principal=s,alternative=["肝","胆"])
    if r=="灸":
        if v=="三壮":return dict(operator="action",procedure="灸",site=s,count=3,unit="壮")
        q=dict(operator="action",procedure="灸",condition=s,site=v)
        if v in _SITES:q.update(anchor=_SITES[v][0],location=_SITES[v][1])
        if "下三寸" in v:q.update(direction="下",distance=3,unit="寸")
        if v=="巅上一处":q.update(count=1,unit="处")
        return q
    if r=="另取":
        return dict(operator="action",condition=s,channels=["巨阳","少阴"],site_class="荥",alternative=True)
    if r=="涉及":
        return dict(operator="membership",group=s,limb=v[0],channel=v[1:],structure="络")
    if r=="取效方式":
        return dict(operator="method",purpose=s,procedure=v,scope="some_cases",outcome="得")
    if r=="治":
        if s=="雷公":return dict(operator="action",practitioner=s,recipients=v,procedure=r)
        if s=="升降":return dict(operator="timing",processes=["升","降"],position="先",activity=r)
        if s in ("寒","热"):return dict(operator="action",condition=s,thermal_property=v,procedure=r)
        return dict(operator="action",condition=s,procedure=r,target=v)
    if r=="所藏":
        if s=="膀胱":return dict(operator="storage",repository=s,substance=v)
        return dict(operator="correspondence",movement=s[0],level="不及",organ=v)
    if r=="远避":
        return dict(operator="avoidance",use=v[1],avoid=v[-1],domain="时气")
    if r=="化归":
        return dict(operator="dominates",condition=s,winner="他气",defeated="己气",returns_to="他气",
                    alternative=dict(winner="己气",defeated="他气"))
    if r=="纪":
        # 原句只有分，分母及在本位/迁移的解释按《直解》另存。
        n={"五分":5,"七分":7}[v]
        return dict(operator="measure",severity=s,amount=n,unit="分",
                    commentary=dict(total=10,retained=n,displaced=10-n))
    if r in ("治以","佐以"):
        require(len(f["when"])==2 and f["when"][1].endswith("反胜之"),key)
        return dict(operator="action",sky=s[0],counteracting=f["when"][1][0],
                    role="primary" if r=="治以" else "assistant",tastes=list(v[:-1] if r=="治以" else v),
                    thermal_property=v[-1] if r=="治以" else None)
    if r=="生病":
        return dict(operator="injury",factor=s[:-2],intensity="大来",affected=v[:-1],outcome=v)
    if r=="四塞候":
        return dict(operator="assessment",season=s[0],structure="脉",quality=v[1:],present=False)
    if r=="共凑":
        return dict(operator="movement",sources=["志","心精"],destination=v)
    if r=="受阻于":
        return dict(operator="obstruction",movement=s[0],intended=s[-1],blocker=v.removesuffix("窒抑"))
    if r in ("补泻","刺法"):
        return dict(operator="cross_reference",case=s,procedure=r,referent=v.removeprefix("同"),
                    independent_prescription=False)
    if r=="另法":
        return dict(operator="method",purpose=s,alternative=True,
                    **(dict(procedure="药浴",count=3,unit="次",purpose_of_bath="泄汗") if v.startswith("药浴")
                       else dict(procedure="吐")))
    if r=="同虚":
        return dict(operator="conjunction",context=s,conditions=["人气虚","天气虚"])
    op,left,right=_ROLES[r]
    return {"operator":op,left:s,right:v}


def describe(key,f):
    if key not in _INDEX:return None
    a=_roles(key,f)
    a.update(mode=f["mode"],strength=f["strength"],quantifier=f["quantifier"],
             when=f["when"],unless=f["unless"],time=f["time"],time_role=f["time_role"])
    return a


# 分项原句未明写的所指只回看同一行，不以邻近同形词取代已经确定的引句。
CORRECTIONS={}
SUPPLEMENT={
    "SW00.10@7":("《黃帝內經》十八卷，《素問》即其經之九卷也，兼《靈樞》九卷","其数承十八卷和两部各九卷。"),
    "SW12.61@8":("刺腫搖鍼。","经刺勿摇承前省针字，勿字仍在原句。"),
    **{f"SW21.45@{j}":("名曰「陰出之陽」","末句为前列五种脉候的总名。") for j in range(2,7)},
    "SW31.15@3":("病熱少愈，食肉則復","此其禁之一，承少愈时食肉。"),
    "SW31.15@4":("病熱少愈，食肉則復，多食則遺","此其禁之二，承少愈时多食。"),
    "SW31.38@3":("巨陽主氣故先受邪","其指上句巨阳。"),
    **{f"SW56.5@{j}":(f"皆{name}之絡也。","络盛各承本段所属，不随相同尾句互换经名。")
       for j,name in ((4,"少陽"),(12,"太陽"),(16,"少陰"),(22,"心主"),(26,"太陰"))},
    "SW62.12@9":("神不足者，視其虛絡，按而致之，刺而利之","其血承神不足虚络，不能移接前段神有余。"),
    "SW66.13@7":("寒暑燥濕風火，天之陰陽也","上奉之承天之阴阳。"),
    "SW66.13@9":("木火土金水火，地之陰陽也。","下应之承地之阴阳。"),
    "SW66.43@1":("天地之變，無以脈診。","原句不形于诊，紧接引文明确脉诊。"),
    "SW74A.10@2":("司天同候","皆然就所候而言，不以间气即司天。"),
    "SW72.26@38":("膀胱者，州都之官，精液藏焉","气化则能出所指承前，非当前已出。"),
}
_TEXTS=[
    ("類經","类经","五脏生成","心屬火，受水之制，故以腎為主。"),
    ("類經","类经","奇病论","是肝膽之脈皆會於咽，故咽為之使。"),
    ("黃帝素問直解","黄帝素问直解","奇病论","肝脈上循喉嚨，故咽為之使，"),
    ("類經","类经","六元正纪大论","己勝者，己被勝也，如春反肅、夏反寒、秋反熱、冬反雨之類是也。"),
    ("黃帝素問直解","黄帝素问直解","六元正纪大论","不及者歸其已勝，如春時雨濕，木勝土也。冬時溫熱，水勝火也。皆歸其已勝之氣也。"),
    ("黃帝素問直解","黄帝素问直解","六元正纪大论","微紀七分，謂七分在於本位，而三分降遷也。"),
    ("類經","类经","六节藏象论","十干六竟，則六十日也，是為花甲一周。甲復六周，則六六三百六十也，是為一歲日法之常數，而氣盈朔虛不與焉，故云日法也。"),
]


def entries():
    for src,title,part,q in _TEXTS:
        yield dict(scope="sw_arguments",archive=src,title=title,section=part,quote=q,
                   url="https://jicheng.tw/tcm/book/"+src+"/index.html",evidence="注文")


def generate(research,read,overrides):
    rows={p["key"]:p for p in research["locations"] if p["book"]=="素问"}
    for k,(extra,_) in SUPPLEMENT.items():
        require(extra in rows[k.split("@")[0]]["text"],k)
    forms={k:describe(k,read(k)) for k in KEYS}
    originals={k:describe(k,x["original"]) for k,x in overrides.items() if k in _INDEX and "original" in x}
    def hits(op,**criteria):
        return [k for k,x in forms.items() if x["operator"]==op and
                all(x.get(name)==value for name,value in criteria.items())]
    queries={
        "spring":hits("dominates",winner="春",defeated="长夏"),
        "converse":hits("dominates",winner="长夏",defeated="春"),
        "transitive":hits("dominates",winner="春",defeated="冬"),
        "wind":hits("injury",factor="风",region="东方"),
        "sweet":hits("injury",factor="甘",region="中央"),
        "heart":hits("governs",controller="肾",governed="心"),
        "heart_inverse":hits("governs",controller="心",governed="肾"),
        "hand":hits("correspondence",limb="手",channels=["少阴","太阳"]),
        "foot":hits("correspondence",limb="足",channels=["少阴","太阳"]),
        "diet":hits("diet",organ="肝",taste="甘"),
        "reverse_cold":hits("action",role="primary",counteracting="寒"),
    }
    guards=[]
    for k in KEYS:
        a=forms[k]
        if a["when"]==["and"]:continue
        needs=a["when"][1:]
        require(all(isinstance(n,str) for n in needs),k)
        guards.append(dict(item=k,needs=needs,tests=[dict(omit=n,fires=set(needs)<=set(x for x in needs if x!=n))
                                                 for n in [None,*needs]]))
    six=read("SW08.14@1")["args"]
    day={name:six[name] for name in ("days_per_period","ten_day_periods_per_cycle","days_per_cycle",
                                      "cycles_per_year","days_per_year","year_basis")}
    return dict(count=len(forms),operators=dict(Counter(x["operator"] for x in forms.values())),
                queries=queries,guards=guards,originals=originals,day_standard=day,sources=list(entries()),
                scope="仅查所列分项。无匹配不作反命题。胜不自动倒转或传递，伤的对象不随五行对应换词。"
                      "术式、引述及预期仍依原分项的时间、前件、语气和层次使用。")


def verify(research,read,overrides,data):
    require(data==generate(research,read,overrides),"素问论元读回")
    require(len(_INDEX)==len(KEYS)==data["count"]==429,"论元覆盖")
    rows={l["key"]:l for l in research["locations"] if l["book"]=="素问"}
    for k in KEYS:
        b,n=k.split("@")
        l=rows[b]
        i=l["items"][int(n)-1]
        f=read(k)
        a=describe(k,f)
        require(i["id"]==k and l["text"][i["start"]:i["end"]]==i["quote"] and
                f["relation"]==i["relation"] and a["mode"]==i["mode"],k)
        subject={"SW03.28@1":"五脏应四时","SW60.23@11":"肾汗逢风所传胕肿"}.get(k,i["subject"])
        target="地晶窒抑" if k=="SW72.8@3" else i["object"]
        require(f["subject"][1]==subject and f["object"][1]==target and
                a["when"]==["and",*i["conditions"]] and a["unless"]==["or",*i["exceptions"]],k)
        if i["relation"] in ("伤","胜"):
            first,last=("winner","defeated") if i["relation"]=="胜" else ("factor","affected")
            require(a[first]==i["subject"] and a[last]==i["object"] and
                    a["when"]==["and",*i["conditions"]],k)
        if i["relation"]=="受阻于":
            require(a["intended"]==("升" if b=="SW72.6" else "降") and
                    a["blocker"]==f["object"][1][:2],k)
    q=data["queries"]
    require(q["spring"]==["SW03.18@3","SW08.27@1"] and not q["converse"] and not q["transitive"],"四时胜")
    require(q["wind"]==["SW05.12@27","SW66.52@4"] and
            [read(k)["object"][1] for k in q["wind"]]==["筋","肝"] and
            [read(k)["object"][1] for k in q["sweet"]]==["肉","脾"],"五方分读")
    require(q["heart"]==["SW08.43@3"] and not q["heart_inverse"] and
            q["hand"]==["SW21.21@2"] and q["foot"]==["SW21.22@6"],"所主与手足")
    require(q["diet"]==["SW21.34@1"] and read(q["diet"][0])["when"]==["and","色青"] and
            q["reverse_cold"]==["SW74B.22@5","SW74B.22@11"],"食味与反胜")
    for row in data["guards"]:
        require([t["fires"] for t in row["tests"]]==[True]+[False]*len(row["needs"]),row["item"])
    require(read("SW03.28@1")["subject"][1]==read("SW03.28@1")["args"]["bearer"]==
            read("SW03.27@1")["subject"][1]=="五脏应四时","各有收受")
    d=data["day_standard"]
    require("cardinality" not in read("SW08.14@1")["args"] and d["year_basis"]=="day_standard" and
            d["days_per_period"]*d["ten_day_periods_per_cycle"]==d["days_per_cycle"]==60 and
            d["days_per_cycle"]*d["cycles_per_year"]==d["days_per_year"]==
            read("SW08.14@6")["args"]["quantity"]["value"]==360,"六六日法")
    for k,field,old,new in [("SW50.36@5","purpose","阴刺","阳刺"),("SW72.6@14","blocker","天内","天芮"),
                            ("SW72.8@3","blocker","地皛","地晶")]:
        require(data["originals"][k][field]==old and describe(k,read(k))[field]==new,k)
