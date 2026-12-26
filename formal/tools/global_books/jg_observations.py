"""同次病程中有明文承接的谓断。只从完整前件得到本次所断，不从病名倒取诸症。"""
from global_ledger import require

# 仅列同书、同句或同段、同一主体的直接去向。方证可查询不等于已实施。
_RULES={
    "JG02B.6@12":("头中寒湿",[13,14],"湿家身疼发热等整组加鼻塞而诊病在头中寒湿。后段鼻中纳药仍另查鼻塞，愈还须已纳药。"),
    "JG03.37@1":("咽干",[2],"承狐𧌒蚀于下部则咽干，只接本段苦参汤洗法，不据咽干逆推下部蚀。"),
    "JG07.44@1":("心下有水",[2],"肺胀、咳而上气、烦躁而喘及脉浮齐备。千金另列胁下痛，未补入正文。"),
    "JG10.2@4":("虚寒从下上",[5],"趺阳脉微弦且腹不满者，便难、两胠疼痛在此取已具分支。法当腹满不作实有。"),
    "JG15.37@4":("表和里实",[5,6],"黄疸腹满、小便不利而赤、自汗出，才承接当下与大黄硝石汤。"),
    "JG21.16@8":("阳旦证续在",[9],"限产后风数十日不解兼头微痛等同次证候。阳旦汤与桂枝汤只依本处括注对读。"),
    "JG22.2@4":("热入血室",[7],"妇人中风七八日续来寒热，发作有时，经水适断。后文其血必结不作为另一个已发生观察。"),
    "JG22.3@5":("热入血室",[6,7],"妇人伤寒发热，经水适来，白昼明了、暮则谵语如见鬼状。仅同一昼暮对照可接无犯胃气及上二焦。"),
    "JG22.5@1":("热入血室",[5],"阳明病下血谵语可得本判断。期门条另须但头汗出，不以濈然汗出替代。"),
    "JG22.28@4":("水与血具结血室",[5],"少腹满如敦状、小便微难且不渴，保留妇人生后限定。具为旧表释义字段，经文作俱。"),
}
BIND={k:(value,True) for k,(value,_,_) in _RULES.items()}

_CANDIDATES={
    "JG03.33@12":("JG03.33@14","底本声喝，采用支依一作嗄释声嘶哑。只在采用分支检验，不能两版无条件共用。"),
    "JG07.8@1":("JG07.8@5","不渴与服汤已渴分属前后，两次未对齐不把明否投射为整段持续。"),
    "JG15.11@7":("JG15.11@8","旧表将热在里与一身尽发热而黄、肚热并列为前件。另试把热在里读成前二者所推，暂不启用。"),
    "JG17B.3@1":("JG17B.3@2","灸后不温须有已灸及其后复查，不能从灸前手足厥冷无脉自动得到。"),
    "JG12B.65@5":("JG12B.65@6","血虚与麻黄发其阳是逆加后厥的解释，两项无独立起点不能自证。"),
    "JG20.7@1":("JG20.7@3","原式脉弦、发热和腹痛、恶寒分列，后式两处合记。须先在同条确认合取边界。"),
    "BC046.32@9":("JG06.28@1","石龙蒭主治小便不利，不说明虚劳患者本次已见此症，更不能单由药条得方。"),
    "BC046.16@13":("JG13.6@3","旋花根利小便是功效，不能充作五苓散条的当前小便不利或施治许可。"),
}


def _activation(source,target,term):
    # 限本次核实的合取分支。诊断以外的前件全部保留。
    require(source["subject"]==target["subject"] or source["subject"][1]==target["subject"][1],term)
    require(source["when"][0]==target["when"][0]=="and" and term in target["when"][1:]
            and source["unless"]==target["unless"]==["or"],term)
    need=source["when"][1:]
    more=[t for t in target["when"][1:] if t!=term and t not in need]
    facts=list(dict.fromkeys(need+more))
    require(need and term not in facts,term)
    def run(facts,same=True):
        known=set(facts)
        if same and set(need)<=known:
            known.add(term)
        return set(target["when"][1:])<=known
    checks=dict(input=facts,extra=more,full=run(facts),differentEpisode=run(facts,False),
                missing={x:run([z for z in facts if z!=x]) for x in facts})
    require(checks["full"] and not checks["differentEpisode"] and not any(checks["missing"].values()),term)
    return checks


def generate(research,read,overrides):
    raw={i["id"]:i for l in research["locations"] for i in l["items"]}
    evidence={}
    for k,(value,positions,basis) in _RULES.items():
        f=read(k)
        require(f["mode"]=="陈述" and f["strength"]=="actual" and f["time"] is None and
                f["object"][1]==value and "original" not in overrides.get(k,{}),k)
        uses={}
        for pos in positions:
            target=k.split("@")[0]+"@"+str(pos)
            uses[target]=_activation(f,read(target),value)
        evidence[k]=dict(quote=raw[k]["quote"],subject=f["subject"][1],basis=basis,uses=uses)
    candidates={k:dict(use=target,basis=why,quote=raw[k]["quote"]) for k,(target,why) in _CANDIDATES.items()}
    for k in ("JG15.11@7","JG03.33@12"):
        candidates[k]["trial"]=_activation(read(k),read(_CANDIDATES[k][0]),read(k)["object"][1])
    return dict(bindings={k:list(v) for k,v in BIND.items()},evidence=evidence,candidates=candidates,
                scope="转用同次观察的原判断。禁止由后条方名或同一分类补回原始症候。")


def verify(research,read,overrides,data):
    require(data==generate(research,read,overrides),"金匮谓断与当次观察")
    for k,entry in data["evidence"].items():
        require(all(t.split("@")[0]==k.split("@")[0] and data["bindings"][k][0] in read(t)["when"]
                    for t in entry["uses"]),k)
    require(data["evidence"]["JG22.5@1"]["uses"]["JG22.5@5"]["extra"]==["但头汗出"],"期门另有前提")
    require(overrides["JG03.33@12"]["original"]["object"][1]=="声喝" and
            read("JG03.33@12")["object"][1]=="声嘶哑","声喝与嗄")
    require(read("BC046.32@9")["predicate"]=="indication" and
            read("BC046.16@13")["predicate"]=="effect","本草层次")
