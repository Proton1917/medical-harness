"""辨证体系内的分类词与患者身上的观察分列。
不把同名经脉、司天、病位当作疾病名。病名是关系的值，不能作患者身份。
"""
from global_ledger import require
import global_subjects
from global_books import sw_roles,ls_roles,sh_roles,jg_roles,wb_roles

ROLE_MODULES=(sw_roles,ls_roles,sh_roles,jg_roles,wb_roles)
OBSERVED_SUBJECT={k:v for m in ROLE_MODULES for k,v in m.BIND.items()}
require(len(OBSERVED_SUBJECT)==sum(len(m.BIND) for m in ROLE_MODULES),"主体对应重复")
require(not OBSERVED_SUBJECT.keys()&global_subjects.OBSERVATIONS.keys(),"观察主体已有绑定")
OBSERVED_SUBJECT.update(global_subjects.OBSERVATIONS)

SIX=("太阳","阳明","少阳","太阴","少阴","厥阴")
WARM=("风温","温热","温疫","温毒","暑温","湿温","秋燥","冬温","温疟")
TAGS={
    "SH":"仲景六经与病类","WB":"吴氏病类","NJ":"五十八难总称与分称",
    "NJ16":"十六难假令得脉例的受病归脏","WB.site":"三焦病位或所至","SW31":"热论受病阶段"}
NJ_CONTEXT=("case_domain","obtained_pulse")
PROJECTIONS={
    "SH08A.5@5":("class","SH","阳明"),
    "SH08A.8@6":("class","SH","阳明"),
    "SH09.4@1":("class","SH","少阳"),
    "SH10.7@1":("class","SH","太阴"),
    "SH10.9@1":("class","SH","太阴"),
    "SH11A.4@2":("class","SH","少阴"),
    "SH07A.45@9":("class","SH","少阴"),
    "WB01A.10@1":("class","WB","温病"),
    "WB01A.7@1":("site","WB","onset","上焦"),
    "WB01A.7@2":("site","WB","onset","手太阴"),
    "WB02A.3@1":("site","WB","current","中焦"),
    "WB02A.3@2":("class","WB","阳明温病"),
    "WB02A.27@2":("site","WB","hiccup","中焦"),
    "WB02A.27@3":("site","WB","hiccup","下焦"),
    "WB02A.5@24":("site","WB","later","中焦胃脾"),
    "WB02A.5@25":("site","WB","later","下焦肝肾"),
    "WB01E.8@4":("class","WB","伤寒"),
    "WB01F.3@2":("class","WB","伤寒"),
}
ORGAN_CASES=(("NJ16.5","肝",12,"脐左"),("NJ16.6","心",9,"脐上"),
             ("NJ16.7","脾",14,"当脐"),("NJ16.8","肺",9,"脐右"),("NJ16.9","肾",12,"脐下"))
PRESSURE={key:site for key,_,_,site in ORGAN_CASES}
DIAGNOSIS={f"{key}@{pos+i}":label for key,label,pos,site in ORGAN_CASES for i in (0,1)}
SAME_NAME=[(("class","WB","伤寒"),("class","SH","伤寒"),["WB01A.8@3","SH09.4@1"]),
           (("class","WB","太阴病"),("class","SH","太阴"),["WB01A.10@1","SH10.3@1"]),
           (("class","WB","阳明温病"),("class","SH","阳明"),["WB02A.3@2","SH08A.5@5"])]

def classify_subject(k,s):
    if k.startswith(("SH","JG")) and s.endswith("病") and s[:-1] in SIX:
        return "class","SH",s[:-1]
    if k.startswith("SH") and s in SIX and k[2:4] in ("08","09","10","11","12"):
        return "class","SH",s
    if k.startswith("SH") and s in ("伤寒","中风"):return "class","SH",s
    if k.startswith("WB") and s in (*WARM,"伤寒","温病","太阴病","太阴温病","阳明温病","温病少阴",
                                     "上焦病","中焦病","下焦病","三焦俱急"):
        return "class","WB",s
    return None

def observation(k,text):
    if text in global_subjects.SCOPES.get(k,()):
        from global_math import SENSES
        return "scope",SENSES.get(text,text)
    if text in global_subjects.CLASSES.get(k,()):
        if k.startswith("SH"):
            label=classify_subject(k,text)
            require(label,("六经病类条件失去分类",k,text))
            return label
        require(k.startswith("WB") and text in WARM,("病类超出准入位置",k,text))
        return "class","WB",text
    if k.startswith("NJ57.9@") and text=="伤寒总称":
        return "class","NJ",text
    if text=="按之牢若痛" and k.split("@")[0] in PRESSURE:
        return "exam","pressure",PRESSURE[k.split("@")[0]],text
    if (k.startswith("WB02A.3@") or k in ("WB02A.4@31","WB03A.3@14","WB03A.3@15")) and text in WARM:
        return "class","WB",text
    return None

def register(table,read,links):
    """取实际已编译的正反判断才进入分类关系。合病与并病不共用全局异名替换。"""
    def add(name,sources,body,result,reason,mask=15):
        label="state."+name
        j=table.add(body,result,"link/"+label,mask,"bridge")
        links.append(dict(id=label,sources=sources,law=j,configs=mask,scope=reason))
    def heads(k):
        values={table.rules[j][1] for j in table.routes[k] if table.sources[j][k]&4 and
                table.rules[j][2] in ("direct","record","existence")}
        require(len(values)==1,("分类无原判据",k,values))
        return next(iter(values))
    for k,tag in PROJECTIONS.items():
        f=read(k)
        require(f["mode"] in ("陈述","否定") and f["object"][1].removesuffix("病")==tag[-1].removesuffix("病"),(k,f))
        source=heads(k)
        add(k,[k],[source],table.code(tag,source>0),"按本条当前、始病或传后所指作有向分类。不能用标签反推诊察记录。")
    # 164条“表未解”是明否。原恶寒与本次恶寒分开，不能凭病史把现在判为未解。
    add("exterior",["SH07B.40@1","SH07B.40@2","SH07B.40@4"],[heads("SH07B.40@1")],
        table.code(("observed","表解"),False),"第164条初次表未解，只用于同一时点的不可攻痞。")
    for dest in ("上焦","中焦"):
        add("coexisting."+dest,["WB02B.2@1"],[heads("WB02B.2@1")],table.code(("site","WB","current",dest)),
            "上焦未清而已入中焦，两部病位共用同一患者和当前阶段。")
    # 同一次观察中，面目俱赤包含面赤；反向缺眼部，不能据面赤补足面目俱赤。
    add("face",["WB02A.3@1","NJ16.6@1"],[table.code(("observed","面目俱赤"))],
        table.code(("observed","面赤")),"在同一面部、同次观察中取合取的一项。无逆向替换。",12)
    for key,label,pos,site in ORGAN_CASES:
        yes,no=(f"{key}@{j}" for j in (pos,pos+1))
        y,n=read(yes),read(no)
        require(n["mode"]=="否定" and y["mode"]=="设例" and
                y["args"]["required_signs"]==n["args"]["required_signs"],key)
        js=[j for j in table.routes[no] if table.rules[j][2]=="direct"]
        require(len(js)==1,key)
        neg,head,_=table.rules[js[0]]
        signs=y["args"]["required_signs"]
        require(head<0 and len(neg)==len(signs)+2 and
                table.names["exam","pressure",site,"按之牢若痛"] in {abs(a) for a in neg},key)
        scope=table.names[NJ_CONTEXT]
        took=table.names["observed",y["when"][1]]
        # 有是/无是逐项相反，假令得脉及同一次按诊的约束不反转。
        body=[x if x in (scope,took) else -x for x in neg]
        sources=[f"{key}@{j}" for j in range(1,pos+1) if read(f"{key}@{j}")["mode"]=="设例"]
        add("pulse."+label,sources,body,table.code(("class","NJ16",label)),
            "采用十六难假令、同次得脉且内外诸证全具时，支持受病归此脏。未定部分证候的门槛。",15)
        require(head==table.code(("class","NJ16",label),False),no)
        links.append(dict(id="state.pulse.excluded."+label,sources=[no],law=js[0],configs=15,
            scope="同次假令，已得相应脉且各证全被明否时排除受病归此脏，保留所得脉。不据漏证推出。"))
    for left,right,ids in SAME_NAME:
        for a,b in ((left,right),(right,left)):
            add("align."+a[1]+"."+a[2],ids,[table.code(a)],table.code(b),
                "强统一另试同名病类跨体系替换。不能由同字推出。",8)


def patients(program):
    """先定合并病例。只给临床输入与显式的适用条件，不向闭包预填三个目标标签。"""
    from global_math import freeze
    from global_program import TOPIC
    ids={freeze(v):j for j,v in enumerate(program["atoms"]) if j}
    by= {}
    for j,(xs,y,role,refs) in enumerate(program["laws"]):
        for key,mask in refs.items():
            if key.startswith("link/state.") or role in ("direct","existence","record") and mask&4:
                by.setdefault(key,[]).append(j)
    def body(k):
        j,=by[k]
        return set(program["laws"][j][0])
    face=ids["observed","面赤"]
    both=ids["observed","面目俱赤"]
    pulse=body("link/state.pulse.心")
    require(face in pulse and ids[NJ_CONTEXT] in pulse,"假令心脉缺证")
    first=body("SH08A.5@5")
    second=body("WB02A.3@2")
    require(second==body("WB02A.3@1") and both in second,"中焦与本证未绑定")
    mixed=first|second|(pulse-{face})
    point=ids["exam","pressure","脐上","按之牢若痛"]
    dry=ids["observed","thirst"]
    cold=ids["class","WB","伤寒"]
    same=body("SH09.4@1")|second
    cases={
        "共同状态/三系同诊":mixed,
        "共同状态/另有渴":mixed|{dry},
        "共同状态/另有不渴":mixed|{-dry},
        "共同状态/撤内实":mixed-{ids["observed","内实"]},
        "共同状态/撤面目俱赤":mixed-{both},
        "共同状态/只给面赤":(mixed-{both})|{face},
        "共同状态/脐上换脐左":(mixed-{point})|{ids["exam","pressure","脐左","按之牢若痛"]},
        "共同状态/无十六难假令":mixed-{ids[NJ_CONTEXT]},
        "共同状态/湿温未明":mixed-{-ids["class","WB","湿温"]},
        "共同状态/上焦未清已入中焦":{ids["class","WB","三焦俱急"]},
        "共同状态/病初上焦":{ids["class","WB","温病"]},
        "共同状态/两书伤寒分读":same,
        "共同状态/另给吴氏伤寒":same|{cold},
        "共同状态/阳明已知":{ids["class","SH","阳明"]},
        "共同状态/伤寒明否少阴":body("SH07A.45@9"),
        "共同状态/少阴同次对齐试验":body("SH07A.45@9")|body("SH11A.4@2"),
        "共同状态/表未解":body("SH07B.40@1"),
        "共同状态/表解后":body("SH07B.40@4"),
    }
    return {k:sorted(xs,key=lambda n:(abs(n),n)) for k,xs in cases.items()}
