"""临床所见、条文选方、实际药列与本草所主的有向对读。各方次仅供比较。
方名既不证明已服，也不证明药列中任一药的部位、功效和所治可以转给整方。
"""
from itertools import product
from global_ledger import require
from global_math import normal_forms

# 只在指定原句中展开简写或整合到已有同义观察。每种疾病仍可有不同的分类。
_B=(False,True)
_DOORS={
    "SH08D.3@1":("阳明病",[],"SH08D.5"),
    "SH08D.7@1":("阳明病",[],None),
    "SH11B.64@1":("少阴",[],None),
    "JG13.30@1":(None,["脉浮"],"JG13.32"),
    "WB02D.6@1":("温病",[],None),
    "SH06A.12@3":("太阳病",[],"SH06A.14"),
    "SH07C.11@1":("伤寒",[],"SH07C.13"),
    "JG03.37@2":("狐𧌒",[],"JG03.39"),
}
# 以下只指字面药名或作用对象的对读，另列主药、附药、成方的不同证据。
_COLUMNS={
    "SH08D.5":("SH08D.6","猪苓汤"),
    "JG13.32":("JG13.33","猪苓汤"),
    "SH06A.14":("SH06A.15","葛根黄芩黄连汤"),
    "SH07C.13":("SH07C.14","黄连汤"),
    "JG03.39":("JG03.40","苦参汤"),
}
_CLAIMS={
    "猪苓":["BC181.26@9"],"茯苓":["BC064.14@16"],"泽泻":["BC011.20@10"],
    "滑石":["BC090.16@9"],"黄连":["BC161.20@11","BC161.20@12"],
    "黄芩":["BC121.41@9"],"葛根":["BC121.7@13"],
    "苦参":[f"BC121.11@{j}" for j in range(7,16)],
}


def _column(source,lines,read):
    post,name=_COLUMNS[source]
    members=[]
    for i in lines[source]["items"]:
        k=i["id"]
        if i["relation"] not in ("列药","组成"):
            continue
        f=read(k)
        a=f["args"]
        position=a["position"]
        require(a["prescription"]==name and position==len(members)+1,k)
        details=[]
        for x in lines[source]["items"]:
            if x["id"]==k:
                continue
            b=read(x["id"])["args"]
            if b.get("position")==position and b.get("material")==a["material"]:
                details.append(dict(item=x["id"],quantity=b.get("quantity"),preparation=b.get("preparation")))
        matches=[]
        for key in _CLAIMS.get(a["material"],[]):
            drug=read(key)
            args=drug["args"]
            require(args["material"]==a["material"],(key,k))
            matches.append(dict(item=key,scope=args["scope"],bearer=args["bearer"],
                                role=drug["predicate"],value=drug["object"][1],when=drug["when"],
                                mainNameMatch=args["bearer"]==a["material"] and args["scope"]=="main"))
        members.append(dict(source=k,wording=i["quote"],name=a["material"],details=details,lookups=matches))
    return dict(name=name,members=members,post=[i["id"] for i in lines[post]["items"]])


def _conditions(k,f):
    label,extra,recipe=_DOORS[k]
    require(f["subject"][1]=={"JG13.30@1":"脉浮","SH08D.7@1":"阳明"}.get(k,label),k)
    def local(t):
        if k=="SH08D.3@1" and t=="浮":
            return "脉浮"
        return t
    branches=[]
    for common,excluded in product(normal_forms(f["when"]),normal_forms(f["unless"],True)):
        yes=list(dict.fromkeys(extra+[local(v) for v,b in common+excluded if b]))
        no=list(dict.fromkeys(local(v) for v,b in common+excluded if not b))
        branches.append(dict(yes=yes,no=no))
    return dict(label=label,requires=branches,mode=f["mode"],role=f["predicate"],result=f["object"][1],
                days=(f["time"] or {}).get("days",[]),column=recipe)


def consult(data,labels=(),yes=(),no=(),day=None,*,same_thirst=False):
    """只评一个人的这次观察。病名作为输入独立给出。互相否定时不输出任何结论。"""
    known=set(yes)
    denied=set(no)
    if same_thirst and "渴欲饮水" in known:
        known.add("渴")
    if known&denied or set(labels)&denied or {"小便利","小便不利"}<=known:
        return dict(status="incompatible",citations=[],columns=[],comparisons=[])
    hits=[]
    columns=[]
    comparisons=[]
    for k,rule in data["rules"].items():
        if rule["label"] and rule["label"] not in labels:
            continue
        if rule["days"] and day not in rule["days"]:
            continue
        if not any(set(row["yes"])<=known and set(row["no"])<=denied for row in rule["requires"]):
            continue
        hits.append(k)
        if rule["column"]:
            col=rule["column"]
            columns.append(col)
            for m in data["columns"][col]["members"]:
                for a in m["lookups"]:
                    if a["mainNameMatch"] and a["role"]=="indication" and a["value"] in known and a["when"]==["and"]:
                        comparisons.append([k,m["source"],a["item"]])
    # 仅显示原条向所列方及本草词项的对照，不给出任何施治许可、实际服用或疗效。
    return dict(status="lookup",citations=hits,columns=columns,comparisons=comparisons)


def _examples(data):
    signs=["脉浮","发热","渴欲饮水","小便不利"]
    late=["下利","咳","呕","渴","心烦","不眠"]
    chuan=["桂枝证","反下","利不止","喘","汗出"]
    rows=[
        ("仅见渴和小便不利",[],["渴","小便不利"],[],None),
        ("同次四项无分类",[],signs,[],None),
        ("阳明、汗量未知",["阳明病"],signs,[],None),
        ("阳明、明排汗多",["阳明病"],signs+["渴"],["汗出多"],None),
        ("只给猪苓汤所引禁例",["阳明病"],["汗出多","渴"],[],None),
        ("两书并观，另给汗多而渴",["阳明病"],signs+["汗出多","渴"],[],None),
        ("同观温病禁淡渗",["温病"],signs,[],None),
        ("前次渴欲饮水",["阳明病"],signs[:3],["汗出多"],None),
        ("另次小便不利",["阳明病"],signs[3:],["汗出多"],None),
        ("少阴第六日",["少阴"],late,[],6),
        ("少阴日次不明",["少阴"],late,[],None),
        ("少阴第八日",["少阴"],late,[],8),
        ("伤寒胸热胃有邪气",["伤寒"],["胸热","胃有邪气","腹痛","欲呕吐"],[],None),
        ("仅据本草腹痛",["伤寒"],["腹痛"],[],None),
        ("反下后利不止",["太阳病"],chuan,[],None),
        ("另给同次下利",["太阳病"],chuan+["下利"],[],None),
        ("只给下利不替利不止",["太阳病"],["桂枝证","反下","下利","喘","汗出"],[],None),
        ("狐病下部蚀同见咽干",["狐𧌒"],["蚀于下部","咽干"],[],None),
        ("仅有咽干",["狐𧌒"],["咽干"],[],None),
        ("明否冲突",["阳明病"],signs+["汗出多"],["汗出多"],None)]
    return [dict(name=n,labels=l,positive=p,negative=q,day=t,answer=consult(data,l,p,q,t))
            for n,l,p,q,t in rows]


def _trial():
    # 设全有两书各自前件，跨书比较另须同决策、承接同方并把主之解释为本次许可。
    rows=[]
    for aligned,formula,license in product((False,True),repeat=3):
        models=[[a,b] for a,b in product((False,True),repeat=2)
                if not b and (not license or a) and (not (aligned and formula) or a==b)]
        require(bool(models)!=all((aligned,formula,license)),"猪苓汤强合假设")
        rows.append(dict(sameDecision=aligned,sameFormula=formula,impliesPermission=license,models=models))
    return dict(sources=["JG13.30@1","SH08D.7@1"],modelOrder=["金匮所指可用","伤寒所指可用"],
                choices=rows,basis="固定两书各自前件和禁例。另加同次决定、同一方及主之推出许可，三者共具才矛盾。不能把此试验当作原文强制。")


def _thirst(data):
    signs=["脉浮","发热","渴欲饮水","小便不利"]
    return [dict(moreSweat=sweat,thirst=thirst,aligned=aligned,
                 answer=consult(data,["阳明病"],signs+[x for x,v in states if v is True],
                                [x for x,v in states if v is False],same_thirst=aligned))
            for sweat,thirst,aligned in product((None,False,True),(None,False,True),_B)
            for states in [[("汗出多",sweat),("渴",thirst)]]]


def _inheritance():
    # 模型仅保留方中列药与药条记载。另把全方功效和本次实际结果作为不同的待验目标。
    return dict(sources=["BC064.14@16","BC090.16@9","SH08D.5@4","SH08D.5@10","SH08D.7@3"],
                known=["药条载利小便","方列该药","第224条以复利小便解释禁例"],
                questions=["所有同名方都具此功效","本次已有服药记录","本次小便状况已改善"],
                models=[list(x) for x in product(_B,repeat=3)],
                scope="解释限定在第224条。八种补全只核三个待验目标与已列文字能否同存，不作概率或独立性假设；未曾服用也可能自行改善。")


def generate(research,read,overrides):
    lines={l["key"]:l for l in research["locations"]}
    data=dict(columns={k:_column(k,lines,read) for k in _COLUMNS},
              rules={k:_conditions(k,read(k)) for k in _DOORS},
              diagnosis=dict(source="JG01B.18@2",mode=read("JG01B.18@2")["mode"],
                             scope="在脏病欲攻举例，不能由渴单项立方。"),
              mechanisms=["SH08D.7@2","SH08D.7@3"],reading="SH.859.1",
              modified=dict(source=["WB02D.7@3","WB02D.7@4","WB02D.7@5"],
                            remove=read("WB02D.7@3")["object"][1],
                            add=[read(k)["object"][1] for k in ("WB02D.7@4","WB02D.7@5")],
                            scope="吴氏转述吴又可改方。只取增减，不把转引误作吴氏采纳的原方。"),
              safeguards=dict(
                same="金匮第13.13条原分项主体脉浮发热者，现取脉浮为观察主体，发热列入前件。伤寒第223条浮限原句脉浮；仅在同病人同次观察共同给证时合查。阳明病仍单列。",
                symptoms="腹痛限第173条腹中痛的本处释义。利不止若另给同一次下利，可查黄连对应；泄利及下利十岁以上不凭词形转用。",
                effects="猪苓利水道、茯苓和滑石利小便、泽泻消水养五脏分别保留。整方复利小便出自第224条禁用理由，不能由其中一味导出。",
                history="少阴第319条按第六、七日检索，仅有方名，未将第223条的药列或禁例无条件搬入。"),
              strong=_trial())
    data["examples"]=_examples(data)
    data["thirst"]=_thirst(data)
    data["inheritance"]=_inheritance()
    # 回到本草原读、采用读法各自取本次所核的药条。其他校读不沿方名传播。
    claim_keys=[key for row in _CLAIMS.values() for key in row]
    data["materialReadings"]=[
        dict(item=k,adopted=read(k)["object"][1],
             original=overrides.get(k,{}).get("original",read(k))["object"][1])
        for k in claim_keys]
    data["scope"]="只检验同一人、同一观察和给定病史；方次中同名主药仅提供对读入口，不能据药名认定同物。"
    return data


def verify(research,read,overrides,data):
    require(data==generate(research,read,overrides),"方中作用对象或证据链变化")
    require(data["diagnosis"]["mode"]=="设例" and read("SH08D.7@3")["relation"]=="病机"
            and read("SH08D.7@3")["object"][1]=="猪苓汤复利小便","设例与禁例理由")
    source,=[it for loc in research["locations"] if loc["key"]=="JG13.30"
             for it in loc["items"] if it["id"]=="JG13.30@1"]
    require(source["subject"]=="脉浮发热者" and source["conditions"]==["渴欲饮水","小便不利"] and
            "脈浮發熱，渴欲飲水，小便不利者" in source["quote"],"第13.13条原分项")
    signs=["脉浮","发热","渴欲饮水","小便不利"]
    require(read("JG13.30@1")["subject"][1]=="脉浮" and
            read("JG13.30@1")["when"]==["and",*signs[1:]] and
            data["rules"]["JG13.30@1"]["requires"]==[dict(yes=signs,no=[])] and
            read("SH08D.3@1")["unless"]==["and","汗出多","渴"],"两方共同症候与例外")
    for mask in product(_B,repeat=4):
        seen=[x for x,on in zip(signs,mask) if on]
        hits=consult(data,yes=seen)["citations"]
        require(("JG13.30@1" in hits)==all(mask) and "SH08D.3@1" not in hits,("猪苓汤四候",mask))
    require(consult(data,yes=signs+["小便利"])["status"]=="incompatible","同次小便利与不利")
    require(read("JG03.40@3")["object"][1]=="薰洗" and read("SH06A.15@3")["object"][1]=="葛根",
            "单味洗法及先煮")
    require(all(x["adopted"]==x["original"] for x in data["materialReadings"]),"本草原读作用项差异")
    require([read(k)["object"][1] for k in ("BC181.26@9","BC064.14@16","BC090.16@9","BC011.20@10")]
            ==["利水道","利小便","利小便","消水养五脏"],"功效术语不可强行归并")
    for name in ("SH08D.5","JG13.32"):
        members=data["columns"][name]["members"]
        require(sorted(m["name"] for m in members)==sorted(["猪苓","茯苓","泽泻","阿胶","滑石"]),name)
        for m in members:
            quantities=[x["quantity"]["terms"] for x in m["details"] if x["quantity"]]
            require(quantities==[[dict(dimension="mass",unit="两",numerator=1,denominator=1)]],m["source"])
    require(data["modified"]["remove"]=="阿胶" and data["modified"]["add"]==["木通","车前"],"吴氏所引改方")
    for example in data["thirst"]:
        a=example["answer"]
        aligned=example["aligned"]
        t=example["thirst"]
        s=example["moreSweat"]
        if aligned and t is False:
            require(a["status"]=="incompatible" and not a["citations"],"渴的同一性")
            continue
        notes=a["citations"]
        require("JG13.30@1" in notes and ("SH08D.3@1" in notes)==(s is False or t is False)
                and ("SH08D.7@1" in notes)==(s is True and (aligned or t is True)),"余项未知不作明否")
    examples={e["name"]:e["answer"] for e in data["examples"]}
    require(not any(examples[n]["citations"] for n in
            ("仅见渴和小便不利","前次渴欲饮水","另次小便不利","少阴日次不明","少阴第八日",
             "仅据本草腹痛","只给下利不替利不止","仅有咽干","明否冲突")),"病程或诊名误接")
    require(examples["少阴第六日"]["citations"]==["SH11B.64@1"] and
            not examples["少阴第六日"]["columns"],"同方题不带入旧药列")
    require(examples["伤寒胸热胃有邪气"]["comparisons"]==
            [["SH07C.11@1","SH07C.13@1","BC161.20@11"]] and
            examples["另给同次下利"]["comparisons"]==
            [["SH06A.12@3","SH06A.14@8","BC161.20@12"]] and
            not examples["反下后利不止"]["comparisons"],"黄连作用对象")
    require(not examples["狐病下部蚀同见咽干"]["comparisons"] and
            examples["狐病下部蚀同见咽干"]["columns"]==["JG03.39"],"单味与主治逆推")
    require(sum(bool(x["models"]) for x in data["strong"]["choices"])==7,"附加假设范围")
    require(len({tuple(m) for m in data["inheritance"]["models"]})==8,"扩充模型")
