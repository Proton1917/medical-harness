"""第51条与温病下后脉浮的同人同诊比较。使用已有脉名，不再拆兼脉。
定位、治法许可、具体方剂、施行与汗出分列。候选限读不替换联合规则表。"""
from itertools import product
from global_ledger import require
from outline import FORMAL
from .sh_pulse import ARCHIVE,_parts
from .sh_limits import _hit

SITE="SH06A.45@1"
ALLOW="SH06A.45@2"
RECIPE="SH06A.45@3"
SILVER="WB02B.19@1"
AVOID="WB01A.20@1"
DIRECT=(SITE,ALLOW,RECIPE,SILVER,AVOID)
# 所用语气和分项以公共编译所给为准，条中主之不改写为必须使用。
SAMPLES="""
04.12:1-7 风湿问答 许可为问中所引医者之言；答辞以汗出程度区别后果。
05B.4:8,10-16 桂枝方后 热粥温覆、微似有汗、汗出病差而停及不汗更服分列。
05B.11:6-7 解肌与禁方 桂枝本为解肌，禁与另需脉浮紧发热汗不出。
05B.48:1 误治评价 浮、自汗等诸候齐而用桂枝攻表为误，不等于否定全部浮脉。
06A.16:1 麻黄汤证 太阳病头身痛等、无汗而喘，原句未写浮脉。
06A.19:10-12 麻黄方后 取微似汗，不须啜粥，其余将息依桂枝法。
06A.33:1-2 汗解 外证未解脉浮弱，言汗解而举桂枝汤。
06A.39:3,4 解外 先汗不解又下，今脉浮则仍在外，方举桂枝。
06A.40:1,7 当发其汗 浮紧无汗发热身疼及八九日不解表证仍在，方举麻黄。
06A.42:5 小发汗 二阳并病太阳证不罢的程度限定。
06A.43:2-3 自汗与禁汗 下后身重心悸禁发汗，自汗而解属预期。
06A.44:2,3 例外 尺中迟与前句一般汗解之宜不能无条件合为同次许可。
06A.45:1-3 定位与处置 第51条三项同一脉名入口，判断对象分别为部位、治法、方剂。
06A.46:1,2 兼脉 第52条有而数的条件，不是浮即可得数。
06A.47:6-8 常自汗 本来常自汗仍可再有治疗，不能用自汗替代施治和营卫和。
06A.48:2-4 自汗与施治 时发热自汗不愈的病例另有先其时发汗的时机。
06B.3:1,2 再汗 已解半日许又烦才可更汗，原文未明说前方名。
06C.16:1 禁汗 咽喉干燥为禁汗所需，不能从未记干燥便默认没有。
06B.44:3 汗后用方 太阳病发汗后脉浮、小便不利、微热消渴为五苓散支，不判所有脉浮者有这些症候。
06D.29:8 汗解 脉浮宜以汗解，未在本句指定麻黄。
07C.2:1 禁方 脉浮发热无汗表不解禁白虎，并非禁止所有表法。
08D.3:1 阳明用猪苓 “若脉浮”的浮指所诊脉名。另须发热、渴欲饮水、小便不利及除外条件。
08D.24:1-3 同法异方 阳明迟脉汗多微恶寒判表未解，可发汗而宜桂枝。
08D.25:1,2 阳明用麻黄 无汗而喘且脉浮方宜麻黄，发汗则愈有已行前提。
08E.8:3,5 宜发汗 汗出解后又如疟日晡发热，脉浮虚，宜汗并举桂枝。
10.6:1,2 太阴用桂枝 太阴病脉浮同言可发汗，另举桂枝。
14.10:2 汗解 伤寒差后复发热，脉浮以汗解，未写唯一方名。
15.18:1-7 程度与重汗 禁如水流漓，病不解及阳虚分支另判。
15.19:1,2 中病即止 已服汤发汗而中病，无须尽剂。
15.20:1-4 剂型 可发汗而无汤时亦可丸散；不如汤不等于不可用。
15.21:1,6 本例汗解 脉浮大与病者自述但便硬在先，再以脉浮解释汗出而解。
WB01A.20:1 温病忌汗 上焦篇方论的温病禁汗，未从后文伤阴推出现已伤阴。
WB02B.19:1-3 下后处方 温病下后无汗，脉浮、浮洪、洪而芤分列，三者不凭单字转方。
WB02B.20:1,4-8 下后还表 吴注据里气得通、欲作汗未能而脉浮判表，增液轻宣是方法说明。
WB01D.17:2,4,8 汗解与发汗 吴氏对伤寒、伤风、温病分论，温病喜汗解而禁发汗。
"""

QUOTES="""
339 康160 脈浮者。病在表。可發汗。宜麻黃湯。 康平本连列三句，未明写无汗。
339 玉174 脈浮者，病在表，可發汗，宜麻黃湯。一云：桂枝湯。 在表和可汗仍同，另传方名。
339 脉823 脈浮者，病在表，可發其汗，屬桂枝湯證。 所属方证不同，不能把麻黄和桂枝定同义。
339 成611 浮為輕手得之，以候皮膚之氣。 说明取脉与定位，未就治法给出排他律。
339 鉴359 然視其病皆傷寒無汗之表實，則不妨略脈而從證，亦可用麻黃湯汗之。 伤寒、无汗、表实是注家补足的语境。
339 鉴359 觀其不曰以麻黃湯發之、主之，而皆曰可發汗，則有商量斟酌之意焉。 可字有斟酌余地，不能仅据此把所有宜都解释成义务。
339 鉴361 不必泥定「緊」之一字，始為合法也。 程应旄不以紧脉为唯一限制。
339 鉴362 必然無汗始可發也。 刘宏璧提出无汗限制。温病下后本已无汗。
341 玉585 太陽病，脈浮而數者，可發汗，宜桂枝湯。（一云麻黃湯。） 对读可汗篇，太阳病主语不能补给所有第51条读法。
318 鉴366 然只宜桂枝解肌之法，不宜誤行大汗之劑。 程知区分解肌与大汗。
351 鉴368 其不用麻黃湯者，以其津液前已為發汗所傷，不堪再任麻黃，故宜桂枝更汗可也。 这是注家解释改方，非底本明言前已服麻黄。
454 鉴2104 人雖有可汗之證，亦不可發汗也。 可汗之证与本次许可分层有直接注文依据。
996 康526 大陰病。脈浮者。少可發汗宜桂枝湯。 另本有少字，程度不能抹去。
996 鉴1417 不用麻黃湯而用桂枝湯。蓋以三陰兼表病者，俱不當大發汗也，須識無汗亦有用桂枝者。 王肯堂明确不同用方可能，未以无汗唯一指定麻黄。
1360 成1735 汗緩緩出，則表裡之邪悉去；汗大出，則邪氣不除，但亡陽也。 成注依程度分论。
1362 玉582 凡云可發汗，無湯者，丸散亦可，要以汗出為解，然不如湯，隨證良驗。 许可与相对优劣并存。
"""


def _literature():
    cache={}
    out=[]
    for line in QUOTES.strip().splitlines():
        n,ref,q,why=line.split(" ",3)
        title=ARCHIVE[ref[0]]
        if title not in cache:
            folder="SH" if ref[0]=="脉" else "library"
            cache[title]=(FORMAL/".lake"/"tmp"/folder/(title+".txt")).read_text(encoding="utf-8").splitlines()
        number=int(ref[1:])
        raw=cache[title][number-1]
        require(q in raw,(ref,q))
        out.append(dict(source_line=int(n),archive=title,line=number,start=raw.index(q),quote=q,reading=why))
    return out


def _records(research,read):
    locations={l["key"]:l for l in research["locations"]}
    out={}
    for row in SAMPLES.strip().splitlines():
        ref,topic,why=row.split(" ",2)
        segment,positions=ref.split(":")
        key=segment if segment.startswith("WB") else "SH"+segment
        loc=locations[key]
        parts=[]
        for j in _parts(positions):
            i=loc["items"][j-1]
            k=i["id"]
            f=read(k)
            require(k==f"{key}@{j}" and loc["text"][i["start"]:i["end"]]==i["quote"],k)
            parts.append(dict(item=k,quote=i["quote"],original_mode=i["mode"],speaker=i["speaker"],
                mode=f["mode"],strength=f["strength"],subject=f["subject"][1],judgment=f["object"][1]))
        out[key]=dict(parts=parts,book=loc["book"],chapter=loc["chapter"],clause=loc["clause"],
                      line=loc["line"],topic=topic,reason=why)
    return out


def _replay(read):
    """原词式在同一病者绑定内的局部闭包。分别检查本次许可、方剂和禁令的实际来源。"""
    from global_program import Table,TOPIC,sign,content,circumstances
    from global_pulse_terms import A,P,BAN
    from global_closure import consequences
    from global_conflicts import legal

    t=Table()
    ids={}
    for k in DIRECT:
        t.declaration(k,read(k),15,"rule")
        ids[k],=[j for j in t.routes[k] if t.rules[j][2]=="direct"]
    t.principles()
    rules=[[*r,t.sources[j]] for j,r in enumerate(t.rules)]
    topic=t.code(TOPIC)
    warm=t.code(("class","WB","温病"))
    floating=t.code(A)
    no_sweat=t.code(*sign("无汗"))
    targets={k:content(k,read(k)) for k in DIRECT}
    require(all(set(rules[ids[k]][0])=={topic,floating} for k in (SITE,ALLOW,RECIPE)),"51的共同主体与脉")
    require(targets[ALLOW]==P and targets[AVOID]==BAN and targets[RECIPE]==("advised","prescribe","麻黄汤")
            and targets[SILVER]==("advised","prescribe","银翘汤") and targets[SITE][4]=="表","51与温病的结论")
    base=set(rules[ids[SILVER]][0])
    require({floating,no_sweat,warm}<=base and len(base)==5 and legal(t.atoms,base|{topic}) and
            set(rules[ids[AVOID]][0])=={warm},"下后无汗脉浮的同人条件")
    # 对病者框架始终赋予病者身份。另列旧漏接用作阴性对照，不拿它消除反证。
    subset=sorted(base,key=abs)
    inputs=[{topic}|{v for v,flag in zip(subset,flags) if flag} for flags in product((False,True),repeat=len(base))]
    inputs.append(base)
    _,hits,errors=consequences(rules,range(len(rules)),inputs)
    trials=[]
    for j,x in enumerate(inputs):
        fired=[k for k in ids if j in hits[ids[k]]]
        wrong=topic in x and floating in x and warm in x
        require(wrong==(j in errors) and (SILVER in fired)==(base<=x) and
                (ALLOW in fired)==(RECIPE in fired)==(SITE in fired),("共同病者",x))
        trials.append(dict(given=sorted(x,key=abs),fired=fired,conflict=j in errors))
    # 独立撤去“定位”“指定方”“许可”与“禁令”，查实际相冲的命题。
    full=inputs[-2]
    drop=[]
    for k in DIRECT:
        _,_,e=consequences(rules,set(range(len(rules)))-{ids[k]},[full])
        drop.append(dict(omitted=k,conflict=0 in e))
    require({r["omitted"] for r in drop if not r["conflict"]}=={ALLOW,AVOID},"同次许可与禁令")
    minimal=[u for u in trials if u["conflict"] and not any(v["conflict"] and set(v["given"])<set(u["given"]) for v in trials)]
    require(len(minimal)==1 and set(minimal[0]["given"])=={topic,warm,floating},"同一背景下的极小输入")
    # 吴注里通欲汗未能不是银翘汤支已直接给出的输入。两边均判在表不表示两法相同。
    wb_site="WB02B.20@4"
    loc,=circumstances(wb_site,read(wb_site))
    silver,=circumstances(SILVER,read(SILVER))
    extra=[x for x in loc if x not in silver]
    require(extra and read(wb_site)["object"][1]=="邪在表不在里",wb_site)
    import json
    return json.loads(json.dumps(dict(atoms=t.atoms,targets=targets,full=trials[-2],controls=trials[:-1],
        missing_patient=trials[-1],withdrawals=drop,minimum=minimal[0],annotation=wb_site,
        additional_evidence=extra,scope="编号只在本组输入表内使用。给定病者时，银翘汤支的全部前件已含温病和脉浮。两处处方未设唯一性；禁令和许可指同一发汗决定。"),ensure_ascii=False))


def _scope(read):
    """保持银翘汤例及温病禁令固定，逐步检验不同文字解释所需的额外证据。"""
    require(read(SILVER)["when"]==["and","下后","无汗","脉浮"] and
            read(ALLOW)["when"]==read(RECIPE)["when"]==["and","脉浮"],"第51条直读")
    # 单独采用读者的伤寒病证限制，而不是把“病者”改成“伤寒病者”。
    labels={
        "literal":([],[]),
        "no_sweat":(["无汗"],["无汗"]),
        "formula_only":([],["伤寒","无汗","表实"]),
        "both":(["伤寒","无汗","表实"],["伤寒","无汗","表实"]),
    }
    cases=[]
    for sh,certain in product((False,True),repeat=2):
        facts=read(SILVER)["when"][1:]+(["伤寒"] if sh else [])+(["表实"] if certain else [])
        for name,(act,rx) in labels.items():
            permit=_hit(read(ALLOW),facts) and set(act)<=set(facts)
            prescribe=_hit(read(RECIPE),facts) and set(rx)<=set(facts)
            cases.append(dict(reading=name,additional_class=sh,exterior_excess=certain,
                exterior=_hit(read(SITE),facts),permit=permit,mahuang=prescribe,
                conflict=permit and _hit(read(AVOID),facts)))
    return dict(trials=cases,added_conditions={k:dict(permission=a,formula=b) for k,(a,b) in labels.items()},
                scope="不撤温病病者与同次观察。无汗已明，表不自动等于表实。未补的两项只作未知。若许可与禁令均为本次发汗的最终判断，两支同给即冲突。")


def _method(read):
    """可得证、建议、最终许可与实际施行独立。检验把用方建议直接折为发汗许可的代价。"""
    require(read(ALLOW)["mode"]=="可" and read(RECIPE)["mode"]=="宜" and
            read(SILVER)["mode"]=="宜" and read(AVOID)["mode"]=="禁","治法语气")
    # 两种具体方在试验中均保留原建议。每一方另问，是否归入被禁方法、是否必须获最终许可。
    rows=[]
    for settle,ma,mp,yin,yp in product((False,True),repeat=5):
        models=[]
        for sweat,m,y in product((False,True),repeat=3):
            if settle and not sweat:continue
            if sweat:continue
            if mp and not m or yp and not y:continue
            if (ma and m or yin and y) and not sweat:continue
            models.append([sweat,m,y])
        rows.append(dict(final_sweat_permission=settle,mahuang_in_ban=ma,mahuang_advice_final=mp,
                         yinqiao_in_ban=yin,yinqiao_advice_final=yp,models=models))
    # 可汗且无汤仍可用丸散，条文本身更取汤剂。只是剂型比较，不指定哪一种药可替哪一方。
    other=read("SH15.20@1")
    require(other["args"]["alternatives"]==["丸","散"] and other["args"]["choice_op"]=="any"
        and read("SH15.20@3")["object"][1]=="丸散不如汤" and other["subject"][1]=="可发汗","剂型替代")
    alternatives=[]
    for permission,no_decoction in product((False,True),repeat=2):
        supported=permission and _hit(other,["无汤"] if no_decoction else [])
        alternatives.append([permission,no_decoction,supported])
    return dict(trials=rows,columns=["允许主动发汗","允许本次麻黄汤","允许本次银翘汤"],
        fixed=["两方原建议均给","温病主动发汗本次受禁","若方法在禁令内，许可该方法要求许可发汗"],
        minimum=[["final_sweat_permission"],["mahuang_in_ban","mahuang_advice_final"],
                 ["yinqiao_in_ban","yinqiao_advice_final"]],alternatives=alternatives,
        scope="首列开关问第51条可字是否一定指本次最终许可。其余四项各问方法归属与建议是否必须获准。未给许可不等于另有禁令。丸散试验列为已可汗、已知无汤、可据本支另择丸散。")


def _controls(read):
    from global_program import circumstances,content
    from global_pulse_terms import A,P
    # 可发汗有相同的行动实参；不要求分支都使用同方。
    form_pairs=[]
    for k,r in ((ALLOW,RECIPE),("SH06A.46@1","SH06A.46@2"),("SH08D.24@2","SH08D.24@3"),("SH10.6@1","SH10.6@2")):
        a,b=read(k),read(r)
        require(a["mode"]=="可" and b["mode"]=="宜" and content(k,a)==P and
                circumstances(k,a)==circumstances(r,b),k)
        form_pairs.append(dict(permission=k,recommendation=r,prescription=b["object"][1],
                               subject=a["subject"][1],when=a["when"]))
    tai,=circumstances("SH10.6@1",read("SH10.6@1"))
    require((A,True) in tai,"太阴病脉浮")
    # 第53、54条：常自汗或时自汗不是复行发汗的记录。保持原观察只改变是否已行和营卫是否已和。
    natural=[]
    for done,harmony in product((False,True),repeat=2):
        facts=(["复发汗"] if done else [])+(["营卫和"] if harmony else [])
        natural.append([done,harmony,_hit(read("SH06A.47@8"),facts)])
    planned=read("SH06A.48@2")
    result=read("SH06A.48@4")
    prior=planned["when"][1:]
    require("自汗" in prior and not _hit(result,prior) and _hit(result,prior+["先其时发汗"]),"时自汗不是发汗")
    # 风湿问中引说与回答分属两个说话者。分别核实际大出、微似欲汗与未施行。
    wet=[]
    for actual,degree in product((False,True),(None,"大出","微似欲汗")):
        evidence=(["发汗"] if actual else [])+([degree] if degree else [])
        support=[k for k in ("SH04.12@4","SH04.12@5","SH04.12@6","SH04.12@7") if _hit(read(k),evidence)]
        wet.append([actual,degree,support])
    require(read("SH04.12@6")["mode"]=="否定" and read("SH04.12@7")["object"][1]=="风湿俱去","风湿答辞")
    # 第49条只核禁汗与自汗预期两种语气，不改原来的脉学试验。
    ban,expect=read("SH06A.43@2"),read("SH06A.43@3")
    require(ban["when"]==expect["when"] and ban["mode"]=="禁" and expect["mode"]=="推测"
            and expect["object"][1]=="自汗出乃解","第49条")
    # 服药要求的汗量和将息有同有异。不能从汗量相似推出两方同法同方。
    require(read("SH06A.19@10")["object"][1]=="微似汗" and read("SH06A.19@11")["mode"]=="否定"
            and read("SH05B.4@8")["mode"]=="宜" and read("SH05B.4@12")["mode"]=="禁","方后将息")
    return dict(pairs=form_pairs,spontaneous=natural,weather=wet,
        spontaneous_columns=["另给复发汗","另给营卫和","第53条本支支持愈"],
        weather_columns=["已行汗法","汗出程度","相应答辞分项"],
        caution="第49条禁人为发汗与预期自汗出可并立。不同条文均可汗不推出所宜之方相同；若强求所有可汗只有一种方，太阴与太阳两处文字不能同时满足。")


def _floating(research,read,records):
    """同一脉名直接进入的规范，不纳入兼脉解释、复诊持续或定位的逆推。"""
    from global_program import APPLIED,TOPIC,circumstances,content
    from global_pulse_terms import A
    checked=[]
    listed={p["item"] for row in records.values() for p in row["parts"]}
    # 逐条保留行动与方名的区别，评价只及所给用方处。
    for loc in research["locations"]:
        if not loc["batch"].startswith("SH"):continue
        for it in loc["items"]:
            k=it["id"]
            f=read(k)
            if f["strength"] not in APPLIED:continue
            for j,branch in enumerate(circumstances(k,f)):
                if (A,True) not in branch:continue
                require(k in listed,k)
                checked.append(dict(item=k,branch=j,object=f["object"][1],mode=f["mode"],
                    subject=f["subject"][1],extra=sum(a not in (TOPIC,A) for a,_ in branch)))
    # 同时给一般病者身份、太阴病与同次脉浮；不能由脉浮反推太阴。
    extra="SH10.6@2"
    keys=(ALLOW,RECIPE,"SH10.6@1",extra)
    inputs=set(circumstances(extra,read(extra))[0])|{(TOPIC,True)}
    require(all(set(circumstances(k,read(k))[0])<=inputs for k in keys),"同一太阴病例的两路许可及处方")
    a,b=[content(k,read(k)) for k in (RECIPE,extra)]
    require(a!=b and a[:2]==b[:2]==("advised","prescribe"),"两方均有建议而名不同")
    trials=[]
    for outside,only_one in product((False,True),repeat=2):
        # outside：将太阳篇第51条的方剂建议延及本太阴病例，治法许可不变。
        choices=[list(r) for r in product((False,True),repeat=2)
                 if r[1] and (not outside or r[0]) and (not only_one or sum(r)<=1)]
        trials.append(dict(extend_51=outside,unique_recommendation=only_one,models=choices))
    return dict(direct=checked,items=list(keys),columns=["建议麻黄汤","建议桂枝汤"],tests=trials,
        scope="若要求同一人同次只能有一种被建议的方剂，且第51条的麻黄建议也适用，才与第276条不相容。两方被举不证明两方同时服用，也不能仅据桂枝被举推出禁麻黄。")


def generate(research,read,overrides):
    require(not set(DIRECT).intersection(overrides),"主分项异读须复查")
    records=_records(research,read)
    require(records["SH04.12"]["parts"][1]["speaker"]=="医者","问中转述")
    return dict(sources=records,annotations=_literature(),same_patient=_replay(read),
                floating=_floating(research,read,records),
                restrictions=_scope(read),modalities=_method(read),controls=_controls(read),
                limit="仅在已给的同病者同观察、同义发汗与同一处置上试验。对异本和注文分别立说。未从脉浮一项推出表实、无汗、伤寒或选方的必要性。")


def verify(research,read,overrides,data):
    require(generate(research,read,overrides)==data,"脉浮与可汗的病例重放")
    for row in data["floating"]["tests"]:
        require(bool(row["models"])!= (row["extend_51"] and row["unique_recommendation"]),"单方假设")
    run=data["same_patient"]
    require(run["full"]["conflict"] and not run["missing_patient"]["conflict"] and
            len(run["minimum"]["given"])==3 and SILVER not in run["minimum"]["fired"],"诊察与同人")
    for r in data["restrictions"]["trials"]:
        full=r["additional_class"] and r["exterior_excess"]
        require(r["exterior"] and r["conflict"]==(r["reading"]!="both" or full)
                and r["mahuang"]==(r["reading"] in ("literal","no_sweat") or full),"限读")
    modes=data["modalities"]
    for r in modes["trials"]:
        require(bool(r["models"])!=any(all(r[k] for k in group) for group in modes["minimum"]),"许可范围")
    require(all(c==(a and b) for a,b,c in modes["alternatives"]),"丸散条件")
    control=data["controls"]
    require([r["prescription"] for r in control["pairs"]]==["麻黄汤","麻黄汤","桂枝汤","桂枝汤"]
            and all(c==(a and b) for a,b,c in control["spontaneous"]),"同法异方与自汗")
    for done,degree,hits in control["weather"]:
        require(len(hits)==(0 if not done or not degree else 3 if degree=="大出" else 1),"风湿汗法程度")


# 同一受诊者入口新增的直接支持，按分项归档。不得由此补回疾病名或强求同一方次。
_GAIN_SCOPE="""
05A.8:1 发热恶寒可供第7条辨所起，初病取证与据现症推原是不同读法。第23条八九日的后来表现及妊娠条发热恶寒，不单独证明起病当时所见。未将病者限为某一既定六经类。
05B.11:7 桂枝本为解肌以下另示禁例。浮紧、发热、无汗与第46条相合，不必另补三日坏病。禁的是原条所说桂枝，不能扩大到所有含桂枝的方，也不是禁止全部汗法。
06A.45:1 脉浮据本条可判在表。吴氏下后例另以里通欲汗未能说明在表，本条未说凡脉浮均无里证，亦不排除金匮所论水病、酒疸等另有归属。
06A.45:2 同病者当前给脉浮时，保留第51条直读的可汗，即使与禁令相冲。兼脉须先核同次同位。另一读仅取一般指征，不以漏记禁例视作许可已定。
06A.45:3 宜麻黄汤为具体建议，不是由病在表一项倒推。太阳篇的语境限读另存。太阴病脉浮可汗另举桂枝，不先假设只能有一方，也不从两方同有建议推出同服。
06B.15:1 发汗后原句先禁更行桂枝汤。另试成注汗出而喘、金鉴身无大热等限定。曾发汗不等于曾用桂枝；暑温发汗后亦不因此强认前药就是桂枝汤。
07B.35:1 本地作下后，禁的是更行桂枝汤，不是已给桂枝的事实。下后气上冲许可是否涉及复给须另证。去芍药、加厚朴杏子诸方不能按同名直接纳入。各本及注文对大下、汗喘、前方的要求不同。
08E.29:1 腹满不减与减不足言共用腹满，和金匮第10.13条对齐。单给泛指的减不足言不足以判断下法。腹满明显时减复如故另有寒证读法。
12A.19:1 患者说自己不结胸只在确有此自述时记录，不由手足厥冷推出。小腹满及按痛是后一诊断的附加条件；不把病人说法当成诊者的排除。
12B.24:2 下利厥冷无脉、灸后不温、脉不还且反微喘的判断与金匮第17.26条同文。只有灸法建议不足以给齐灸后表现，仍需实际施治与随后观察。
12B.26:2 下利清谷而汗出必胀满，底本与金匮第17.33条同。注家以误攻表令汗出解释。若仅有第366条郁冒汗解，不能单据此补出主动施汗。
12B.27:2 下利脉大判为未止，与金匮第17.25条同。未止是本次判断，既非永不停止也不自动推出强下史。
12B.39:1 下利谵语判有燥屎。第284条另有少阴咳利谵语、被火劫的解释，不因交集抹去两种判断。是否还需滑大等候另列注家读法。
12B.39:2 下利谵语宜小承气汤。温病中焦第9条有脉实、滑疾及脉不实之辨，该书另需阳明温病。后书的限制不直接移入本书。
12B.44:1 呕而发热用小柴胡，成注与第149条互参，金鉴疑为衍文。仍按本条保留，不能将五六日和已误下作为一切呕热例的前件。
13.14:1 取霍乱篇吐利已止而身痛仍在的阶段，和解其外须保留消息之意。温病中焦第51条同述后段，不能用尚在吐利的输入触发。
13.14:2 桂枝汤小和之有轻重限定。温病中焦第51条另有霍乱背景，此处不因验得同辞而使两书霍乱病名彼此等价。
20.32:1 下利且不欲食判断有宿食，金匮第10.23条同文。不欲食一项不足，诊得宿食也未确定在上脘。
20.32:2 可下篇据下利与不欲食言当下。与金匮判断可以同给，未由下法建议推出服药已经发生。
"""

_GAIN_BOOKS={
    "成":("library","註解傷寒論"), "鉴":("library","醫宗金鑑·訂正仲景全書傷寒論註"),
    "辑":("library","傷寒論輯義"), "心":("library","金匱要略心典"),
    "方":("SH","傷寒論條辨"), "玉":("library","金匱玉函經"),
    "柯":("resumeWBB","傷寒來蘇集"), "曹":("mainResume","曹氏傷寒金匱發微合刊"),
}
_GAIN_QUOTES="""
183 方48 發於陽之發。起也。 所辨起病。
183 鉴79 有初病即發熱而惡寒者 初病限定为金鉴所释。
183 辑48 此一節提摯綱領。統論陰陽。 辑义所引钱氏不取只限太阳的解释。
207 方40 不可與。言病不對。禁勿妄投也。 方氏另列禁例。
207 辑92 桂枝以五味成方。減一增一。便非桂枝湯。非謂桂枝竟不可用。 所引柯氏辨加减方与药物。
339 鉴359 觀其不曰以麻黃湯發之、主之，而皆曰可發汗，則有商量斟酌之意焉。 许可与斟酌。
369 成639 今汗出而喘，為邪氣擁甚，桂枝湯不能發散，故不可更行桂枝湯。 按汗出而喘论禁。
369 鉴143 今太陽病發汗後，汗出而喘，身無大熱而不惡寒者 此处还说不恶寒。
369 曹241 若服麻黃湯後，汗出而喘，豈有更行桂枝湯之理 曹氏所举前方是麻黄汤。
697 玉293 大下以後，不可更行桂枝湯 另本记大下。
697 成994 汗下雖殊，既不當損正氣則一 成注连读两条。
697 鉴149 又有下後身無大熱，汗出而喘者，知邪亦不在表而在肺，故亦不可更行桂枝湯 与杏仁石膏方同病例解释。
697 方307 汗與下雖殊。其為反誤而致變喘則一。 方氏就变喘同论。
697 辑488 〔程〕下在用桂枝後。是從更字上看出。 先曾用桂枝是程氏推断。
697 柯868 下後不可更行桂枝湯，若無汗而喘，大熱者 柯氏所改无字位置另存，不能倒填本地。
697 柯876 見得汗下後，表未解者，更行桂枝湯，是治風寒之常法。 柯氏并不认为汗下后一概禁用。
942 心521 減不足言。謂雖減而不足云減。所以形其滿之至也。 减指腹满的程度。
1182 曹1015 若病者自言胸中舒泰如常 取患者自述。
1182 辑1298 案總病論。刪言我不結胸五字。似是。 辑义转录删字说，未据此删除本地文字。
1238 心1086 下利手足厥冷。無脈者。灸之不溫。若脈不還。反微喘者死。 先灸后复查。
1242 心1096 而反攻令汗出。則陽氣重虛。陽虛者。氣不化。故脹滿。 误攻令汗出为注家解释。
1242 成1591 發汗亡津液，則胃氣愈虛，必脹滿。 并非原句明写发汗。
1244 成1593 大則病進，此利未止 未止指下利。
1265 鉴1151 若脈滑大，證兼裏急，知其中必有宿食也。 注家所加脉及里急等病候。
1265 成1615 有燥屎為胃實，下利為腸虛，與小承氣湯以下燥屎。 成注未补脉的条件。
1275 成1625 經曰：嘔而發熱者，柴胡證具。 跨篇联系。
1275 鉴1360 衍文。已見太陽中篇半夏瀉心湯條上 认为重出。
1301 成1664 吐利止，里和也；身痛不休，表未解也。 里和属注释。
1415 心562 下利不欲食者。此有宿食。當下之。宜大承氣湯。 金匮同辞。
"""


def _gain_quotes():
    grouped={}
    cache={}
    for row in _GAIN_QUOTES.strip().splitlines():
        n,ref,q,why=row.split(" ",3)
        folder,title=_GAIN_BOOKS[ref[0]]
        if title not in cache:
            cache[title]=(FORMAL/".lake"/"tmp"/folder/(title+".txt")).read_text(encoding="utf-8").splitlines()
        pos=int(ref[1:])
        text=cache[title][pos-1]
        require(q in text,ref)
        grouped.setdefault(int(n),[]).append(dict(archive=title,line=pos,start=text.index(q),quote=q,scope=why))
    return grouped


def _repeat_trials(k,read):
    action="发汗后" if k=="SH06B.15@1" else "下后"
    primary=read(k)
    secondary=read(k[:-1]+"2")
    require(primary["when"]==["and",action] and primary["relation"]=="再与"
            and primary["object"][1]=="桂枝汤" and primary["mode"]=="禁"
            and secondary["when"]==["and",action,"汗出","喘","无大热"],k)
    results=[]
    for history,pattern,prior in product((False,True),("缺证","喘","汗出而喘","汗出而喘无大热","无汗而喘大热"),(False,True)):
        signs={"缺证":[],"喘":["喘"],"汗出而喘":["汗出","喘"],
               "汗出而喘无大热":["汗出","喘","无大热"],"无汗而喘大热":["无汗","喘","大热"]}[pattern]
        facts=signs+([action] if history else [])
        main=_hit(primary,facts)
        scoped=main and _hit(secondary,facts)
        require(main==history and scoped==(history and pattern=="汗出而喘无大热"),k)
        results.append([history,pattern,prior,main,scoped,main and prior])
    return dict(columns=[action,"另给观察","此前已用桂枝汤","字面禁更行","禁令另承后句三候","另要求确曾用桂枝汤"],
                tests=results,scope="比较后句限定及前药限定两个附加条件。主句禁更行，不能据此推断第一剂一定已经给过。")


def gains(research,read,overrides):
    """新增同人支持的分项范围，未将触发来源当成额外病史。"""
    evidence=_gain_quotes()
    locations={l["key"]:l for l in research["locations"] if l["batch"].startswith("SH")}
    out={}
    for row in _GAIN_SCOPE.strip().splitlines():
        ref,why=row.split(" ",1)
        prefix,positions=ref.split(":")
        loc=locations["SH"+prefix]
        for j in _parts(positions):
            i=loc["items"][j-1]
            k=i["id"]
            f=read(k)
            require(k not in out and f["subject"][1]=="$patient" and
                    loc["text"][i["start"]:i["end"]]==i["quote"],k)
            out[k]=dict(line=loc["line"],chapter=loc["chapter"],clause=loc["clause"],quote=i["quote"],
                        scope=why,evidence=evidence[loc["line"]])
    require(len(out)==19,"本轮伤寒通则")
    for k in (SITE,ALLOW,RECIPE):
        require(read(k)["when"]==["and","脉浮"] and not read(k)["time"],k)
    for k in ("SH06B.15@1","SH07B.35@1"):
        out[k]["comparison"]=_repeat_trials(k,read)
    speech=read("SH12A.19@1")
    require(speech["quantifier"]=="instance" and speech["mode"]=="否定" and
            speech["args"]["diagnostic_assertion"] is False and "自言不结胸" in read("SH12A.19@2")["when"],"340")
    words=[_hit(speech,facts) for facts in (["手足厥冷"],["手足厥冷","自言不结胸"])]
    require(words==[False,True],"手足冷不足以推出自述")
    out["SH12A.19@1"]["report_test"]=dict(cold_alone=words[0],own_statement=words[1])
    for j in (1,2):
        first,second=read(f"SH08E.29@{j}"),read(f"JG10.26@{j}")
        require(second["subject"][1]=="腹满" and first["when"]==["and","腹满",second["when"]],"两书腹满")
        require(not _hit(first,["减不足言"]) and _hit(first,["腹满","减不足言"]),"腹满共需")
    return out
