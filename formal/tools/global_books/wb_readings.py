"""《温病条辨》校读所及的论元和适用域。行号、项次只定位版本 3 的证据。"""
from copy import deepcopy
from global_ledger import require

# 首列不带 WB 前缀。首组项次指校读案第一处，其余组写原书行号及项次。
# 各层依所涉语义选取，不能由短引相交自动推出采用范围。
_SCOPE = {
    "switch": """
A.26.a 9
A.41.a 4
A.45.a 10-12,24 57:19-22,32
A.59.a 2
A.82.a 8-10
A.96.a 4
A.127.a 3
A.196.a 5,9
A.240.a 1 238:1 239:6-8 241:9-10
A.241.a 3-4 238:1
A.268.a 8
A.327.a 7
A.377.a 19
A.390.a 11 389:1
A.394.a 7 392:2-3,5,7,11
A.399.a 1
A.412.a 4-6
B.wet 2
B.cardamom 13-14
B.licorice 7-8
B.milk 1-2
B.heart 3
B.body 5-6,14
B.wine 4
B.glue 8
B.stay 8
B.sha 42
BEnd.shell 13,17
BEnd.heat 3
BEnd.burr 22-24 1491:12,18
BEnd.gou 49-51
BEnd.sweet 18
BEnd.wetSweat 4 302:3-4 1580:8-9
BEnd.ten 17,25-29
BEnd.chillWet 30
BEnd.displaced 61-63 1580:46-48
BEnd.mare 24
BEnd.collapse 13
BEnd.child 12
BEnd.author 3
BEnd.flower 16
C.sequence 24-26
C.agitation 1 480:3
C.pulse 1-2
C.ref10 29 470:1-4 479:1
C.summer 2
C.jaundice 18
C.soil 33
C.radish 5
""",
    "variable": """
A.395.a 1-2 396:1-2
A.409.a 33-35 411:3,70,72-75 412:1
""",
    "reference": """
A.12.a 1-12 1630:3-4
A.413.a 1
B.lungs 9
BEnd.ye 18
C.prior 1 448:1 449:* 450:*
C.selection 3 799:1-4
C.count 6-7
""",
    "interpretation": """
A.13.a 7 97:1-2,4-7
A.28.a 4 31:2 32:10-12
A.39.a 2
A.42.a 5-6
A.42.b 8-9 51:1-4
A.42.c 10-11
A.42.d 14-15
A.43.a 1-2 54:5-8
A.44.a 1-8 55:1-4 56:1-4
A.97.a 1-2
A.97.b 1 98:4-6,11-13,16-17,22-24
A.98.a 2-3 97:1-2
A.100.a 1-2 101:1-2
A.112.a 5,7
A.131.a 3-5
A.156.a 2-3,6-17 166:16-20,26,29 167:1-3 177:21-22 182:7-8
A.156.b 5 162:5 164:7-8 103:* 283:2 287:2
A.167.a 3-6
A.169.a 12-13 171:30-35
A.198.a 1,7
A.210.a 7-8 219:2-4 238:1 239:4 243:2,4
A.212.a 11-12 213:17-24
A.213.b 13-14
A.217.a 1 209:1-3 218:1-6
A.253.a 1-3 254:1-3
A.301.a 1-2 302:9-10 304:9-12
A.326.a 1-2
A.349.a 5-6
A.385.a 32 386:8-10
A.394.b 8-10 392:* 393:5
A.402.a 1 403:13-17
A.403.a 20-22 409:14
A.428.a 18-42
A.428.b 14 431:27-30
A.438.a 49-51 385:10
A.438.b 22-23
B.hunger 5,9,22,26,36-43
B.hemp 8-10,12,15
B.dihuang 1-4,7,9,12-13,16-21
B.pigskin 1,5 1063:1-5
B.rest 8-10
B.sleep 13-15
B.chamber 1-26
B.stage 12-16
B.water 4-9,21-27 1148:1-6
B.triad 1-10
B.six 12-21 1480:1-4,13
BEnd.pass 1-4
BEnd.nine 5
BEnd.months 1
BEnd.berries 10-11
BEnd.powder 1,10-17
BEnd.onlyYin 13-15
BEnd.yang 1-6
BEnd.spasm 1-3,47-49 1525:1-7
BEnd.soft 3-10 1576:36-40
BEnd.measure 4
BEnd.doubleNo 1-2,8-9,48
BEnd.period 1-2,14-18
BEnd.mulberry 18-19,26,75
BEnd.rice 1-6,13-16
BEnd.stem 11-12,17-18
BEnd.guest 1-7,14,31-33
BEnd.spasmTime 25-33
BEnd.worm 59-65
C.borrow 12 584:2
C.yellow 1
C.omit 1 604:1-7 605:1-6 607:* 608:4-5
C.cups 2 649:2 668:2 673:2
C.ginseng 1-2,11 684:8-9
C.pregnant 7-10
C.peony 1 717:1 720:11-12
C.lizhong 1-3 675:34 678:1-4 679:1-14
.546.slip 2-4 547:5-6
.1151.apricot 6-7 1149:12-13
.669.scope 1-3 670:1-2
.213.omission 17-24 212:11-12
""",
    "retained": """
A.147.a 3
A.151.a 1-2
A.190.a 5 191:17,19 192:1 193:15-16
A.213.a 3-6,10
A.215.a 5-6
A.236.a 7-8
A.251.a 13-14
A.271.a 14
A.287.a 6-7
A.290.a 3-4
A.314.a 9-10
A.352.a 3
A.388.a 7
A.406.a 19-24
A.411.a 54-55,68-69
B.wetautumn 1,10-11,35
B.sequence 6-9
B.chill 8
BEnd.damp 1,7 896:1-2
BEnd.labor 18
BEnd.cup 16-21
BEnd.mass 24-28
BEnd.antler 35
BEnd.leak 13-16
BEnd.taste 1
BEnd.prevent 40-41
BEnd.hours 2,8,12,21
BEnd.music 53-56
BEnd.staff 79-80
BEnd.costus 17-18
BEnd.fuling 7-8
BEnd.poria 3-4,9-11
BEnd.oyster 23-24
BEnd.mild 27
BEnd.elder 39
C.wood 7
C.thirst 2 562:1-2
C.double 7 577:1-2,15-16
C.equal 1-3 609:1
C.jiang 3-6
C.yinchen 1-4
C.gardenia 3-4
C.huanglian 3-4
C.stones 12-19
C.apricot 5-6,15-16
C.middle 34
C.rescue 6-7
C.fragrance 1-2,11-12
C.grain 11-14
C.dou 9-10
"""
}


def _resolve(loc,indices):
    selection=[]
    for term in indices.split(","):
        if term=="*":
            chosen=loc["items"]
        else:
            ends=[int(s) for s in term.split("-")]
            require(1<=ends[0]<=ends[-1]<=len(loc["items"]),(loc["key"],term))
            chosen=loc["items"][ends[0]-1:ends[-1]]
        selection.extend(x["id"] for x in chosen)
    return selection


def _plans(research):
    cases={a["id"]:a for a in research["readings"] if a["id"].startswith("WB")}
    locs={v["key"]:v for v in research["locations"] if v["batch"].startswith("WB")}
    by_line={v["line"]:v for v in locs.values()}
    plans={}
    for mode,block in _SCOPE.items():
        for line in block.strip().splitlines():
            tag,first,*rest=line.split()
            cid="WB"+tag
            key=cases[cid]["keys"][0]
            require(cid not in plans,cid)
            selection=_resolve(locs[key],first)
            if cid=="WBA.413.a":
                rest=[f"{n}:*" for n in range(414,427)]
            for token in rest:
                n,indices=token.split(":")
                selection.extend(_resolve(by_line[int(n)],indices))
            plans[cid]=(mode,selection)
    require(set(cases)==set(plans) and len(plans)==185,"温病校读目录")
    return cases,locs,plans


# 额外的释读参数不替换分项原句。下列对照是有限分支或解释范围，不是另立的事实。
_PARAMETERS = {
    "WBA.12.a":dict(preface_volumes=5,preface_appendix=1,closing_appendices=["解儿难","解产难"]),
    "WBA.13.a":dict(preface_excluded=["温毒","暑温","湿温"],fourth_also_excludes=["温疟"]),
    "WBA.28.a":dict(citation=["冬伤于寒"],commentary=["冬伤于寒","不藏精"],season="紧随之春"),
    "WBA.42.c":dict(days=[7,8],base_deadline=[3,2],additional="脉代",deadline=[1,1],unit="日"),
    "WBA.42.d":dict(days=[7,8],pulse=["or","脉不躁",["and","脉躁","不散数"]]),
    "WBA.44.a":dict(sweat=["已得汗","不得汗"],order=["阴脉之极","阳脉之极"],bracket="另列解释"),
    "WBA.97.a":dict(initial={"桂枝汤":True,"银翘散":None},alternate_initial_for_both=True),
    "WBA.98.a":dict(quoted_prescription="桂枝汤",attribution="吴瑭引仲景",transfer_to_song=False),
    "WBA.112.a":dict(additions=[["元参",2,"钱"],["犀角",1,"钱"]],applies_to="邪初入营"),
    "WBA.156.a":dict(avoid_in="斑疹升发",ingredient_in="紫雪丹",purpose="欲降先升"),
    "WBA.156.b":dict(rash_total=[1,"两"],base_list_insertion=False,action_in_later_formula="去元参"),
    "WBA.213.b":dict(quoted_loss="津",correction="阳",conjunction=False),
    "WBA.217.a":dict(inherit_clause=22,change_to="无汗",excluded_clause=23),
    "WBA.301.a":dict(options=["至宝丹","紫雪丹"],substitute_if="无至宝丹",joint_use_required=False),
    "WBA.326.a":dict(tongue=["or","舌淡","舌白滑"],shared="不渴"),
    "WBA.352.a":dict(material="荷叶汁",unit="茶匙",values=[2,3]),
    "WBA.385.a":dict(wu={"燥之复气":"可用","燥之胜气":"不用"},shen="凉燥"),
    "WBA.395.a":dict(variables=["person","site","time"],joint_conflict=[True,True,True]),
    "WBA.402.a":dict(inputs=["呕","泄"],allowed=[[False,False],[True,False],[False,True],[True,True]]),
    "WBA.409.a":dict(listed=35,reported=36,optional_addends=["醋","蜜"],counting_rule=None),
    "WBA.413.a":dict(indication_count=14,subject="化癥回生丹"),
    "WBA.428.a":dict(sets=[["七疝",7],["七疝",7],["八瘕",8]],sources_separate=True),
    "WBA.428.b":dict(commentary="丁香",listed="炙龟板",exchange_established=False),
    "WBB.hunger":dict(proverb="撑",denotation="䐜",attributed_to="邪正相争",increase_food=False),
    "WBB.dihuang":dict(states=["未晒干","晒干","酒与砂仁制九蒸九晒"],same_state=False),
    "WBB.rest":dict(origins=["素问","灵枢","灵枢"],complete_quote=False),
    "WBB.chamber":dict(directly_compared=4,attributed_to="邵新甫",sequence=["化痰","除热"]),
    "WBB.water":dict(analogy=["肝水","悬饮"],sufficient_alone=False),
    "WBB.sequence":dict(steps=[3,"去渣",6],parallel_steps=[6,"去渣",3],unit="昼夜"),
    "WBB.chill":dict(common=["亡血复汗"],required_only_in_source="寒多"),
    "WBB.six":dict(groups=[3,2,1],first_total=6,additional="增液汤",second_total=7),
    "WBBEnd.cup":dict(cups=3,prior_to_birth=2,next_day=3),
    "WBBEnd.mass":dict(previous=2,expelled=1,unit="枚"),
    "WBBEnd.nine":dict(frequency="多见",exact_ratio=False),
    "WBBEnd.months":dict(months=[5,6],operator="or"),
    "WBBEnd.powder":dict(listed=32,powdered=8,subset=True),
    "WBBEnd.soft":dict(differentiates_by="汗出",other_source_also_requires=["发热","恶寒与否"]),
    "WBBEnd.hours":dict(month=6,spasm_stops=[9,"戌"],recovery=[14,"巳"]),
    "WBBEnd.period":dict(ages=["三岁以后","初周以后","未周岁"],day_values=[12,9,7],
                          comparisons=["参照","参照","不超过"],follow_up_days=100),
    "WBBEnd.spasmTime":dict(prescription="专翕膏",only_after="痉止",daily=[4,5],unit="钱",portions=2),
    "WBBEnd.worm":dict(condition="果有疳虫",implied_by_gan=False),
    "WBC.ref10":dict(original_target=9,selected_target=10),
    "WBC.double":dict(factor=2,objects=["麦冬","生地"],equal_quantities=False),
    "WBC.borrow":dict(appraisal="惜",dependency="借"),
    "WBC.omit":dict(omit=["人参","干姜","大枣","甘草"],restore_if="虚",restore=["人参","大枣"]),
    "WBC.equal":dict(ratio=[1,1,1]),
    "WBC.cups":dict(qualifier="八分",cups=[3,3,2,2],added_water=False),
    "WBC.ginseng":dict(source_contains_ginseng=False,added=[1,"两"],missing_in_source="柯琴推测"),
    "WBC.count":dict(reported_clauses=35,reported_formulae=12,counts_local_numbering=False),
    "WBC.yinchen":dict(parts=[["茵陈末",10],["五苓散",5]],unit="分"),
    "WB.1151.apricot":dict(listed=7,mentioned_only="杏仁"),
    "WB.669.scope":dict(scope="寒湿伤脾胃两阳",optional=["脘中痞闷","酒客湿聚"],sufficient_alone=False),
    "WB.213.omission":dict(candidates=["不可立方","后世脱简"],accepted=None),
}


def _difference(old,new):
    fields=[k for k in ("predicate","relation","subject","object","when","unless","quantifier",
                        "strength","time","time_role","mode") if old.get(k)!=new.get(k)]
    fields.extend("args."+k for k in sorted(old["args"].keys()|new["args"].keys())
                  if old["args"].get(k)!=new["args"].get(k))
    return fields


def generate(research,read,overrides):
    cases,locs,plans=_plans(research)
    findings={}
    for group in research["studies"]:
        for f in group["findings"]:
            for case in f["reading_cases"]:
                if case in cases:
                    findings.setdefault(case,[]).append(f["id"])
    output={}
    for cid,(mode,keys) in plans.items():
        case=cases[cid]
        row=dict(mode=mode,items=keys,basis=case["preferred"] or case["rationale"])
        if cid in findings:row["studies"]=findings[cid]
        if cid in _PARAMETERS:row["parameters"]=deepcopy(_PARAMETERS[cid])
        if mode=="switch":
            changes={}
            for k in keys:
                if k not in overrides or cid=="WBC.ref10" and k=="WB02B.1@1":
                    continue
                alt=overrides[k]
                old=alt.get("original",read(k))
                new=alt.get("selected",read(k))
                differences=_difference(old,new)
                require(differences,("温病校读分支无差量",cid,k))
                changes[k]=differences
            row["switches"]=changes
        # 记录同一案内不同文字层和署名，具体语气及前件从分项读取。
        speakers={}
        for k in keys:
            code,j=k.split("@")
            x=locs[code]["items"][int(j)-1]
            speakers.setdefault((x["layer"],x["speaker"]),[]).append(k)
        if len(speakers)>1:
            row["voices"]=[dict(layer=a,speaker=b,items=ids) for (a,b),ids in speakers.items()]
        output[cid]=row
    return output


def verify(research,read,overrides,data):
    """逐条核对原位置、切换实参和署名。另以同句、异句两种案例检验实际条件。"""
    cases,locs,plans=_plans(research)
    require(generate(research,read,overrides)==data,"温病校读读回")
    switched=set()
    for cid,row in data.items():
        c=cases[cid]
        mode,ids=plans[cid]
        require(bool(row["basis"]) and row["items"]==ids and len(set(ids))==len(ids),cid)
        require((mode=="variable")== (c["decision"]=="未决") and
                (mode=="switch")==bool(row.get("switches")),cid)
        require(set(c["keys"])<={k.split("@")[0] for k in ids},(cid,"缺少同行或承前分项"))
        require(any(set(a["items"])&set(ids) for a in c["anchor_hits"]),cid)
        for k in ids:
            key,n=k.split("@")
            loc=locs[key]
            x=loc["items"][int(n)-1]
            require(x["id"]==k and x["quote"]==loc["text"][x["start"]:x["end"]] and
                    read(k)["mode"]==x["mode"],(cid,k))
        for k,fields in row.get("switches",{}).items():
            a=overrides[k].get("original",read(k))
            b=overrides[k].get("selected",read(k))
            require(fields and a!=b and k in ids and k not in switched,(cid,k))
            switched.add(k)
            if a["predicate"]=="textual_reading":
                require(a["args"].get("unresolved_slots"),k)
    qin="WB04C.6@25"
    require(overrides[qin]["original"]["args"]["unresolved_slots"] and
            read(qin)["when"]==["and","酒客","便溏","频数"],"新增芩连断句")
    require(switched|{qin}=={k for k in overrides if k.startswith("WB")},"温病切换项遗漏或重复")
    # 引文与注文和可执行前件分别复核，不依靠显示标签计算相容性。
    require(read("WB01A.12@1")["time"]["phase"]=="onset" and read("WB01A.12@2")["time"] is None
            and read("WB01A.12@2")["when"]==["and","但热","不恶寒","渴"],"初起范围")
    for n in (10,12):
        k=f"WB00B.21@{n}"
        require(overrides[k]["original"]["when"]==["and","汗大出","呕","下血"] and
                read(k)["when"]==["and","汗不出","呕","下血"],"第五禁刺预后与禁令")
    require(all("不渴" in read(f"WB01F.32@{j}")["when"] for j in (1,2)),"两支共需不渴")
    require(read("WB02D.18@1")["when"]==["and",["or","斑疹","温痘","温疮","温毒"],"发黄","神昏谵语"],
            "发黄的条件作用域")
    require(all(read(f"WB02E.11@{j}")["when"]==["and","虚"] for j in (4,5)),"虚者复纳")
    require(read("WB05C.19@14")["when"]==read("WB05C.19@15")["when"]==["and","单属下焦阴虚"]
            and read("WB05C.19@15")["mode"]=="禁","下焦阴虚")
    require(read("WB03F.25@14")["when"][6]=="身痛" and
            overrides["WB03F.25@14"]["original"]["when"][6]=="身病","秋湿冬寒")
    for k,unit in (("WB02K.32@14","钱"),("WB02L.5@8","钱"),("WB02L.10@2","杯")):
        q=overrides[k]["selected"]["args"]["quantity"]["terms"]
        code,n=k.split("@")
        require(len(q)==1 and (q[0]["numerator"],q[0]["denominator"],q[0]["unit"])==(1,1,unit)
                and read(code+"@"+str(int(n)-1))["args"]["quantity"] is None,k)
    # 一处共引的受量对象不能按最后一味覆盖，辅料和替代不能回填主列。
    for code,first,count in (("WB01C.24",4,2),("WB02G.4",1,4),("WB02K.18",1,9)):
        for j in range(first,first+2*count,2):
            a,b=(read(f"{code}@{n}")["args"] for n in (j,j+1))
            material=locs[code]["items"][j-1]["object"]
            require(a["material"]==b["material"]==material and a["position"]==b["position"]
                    and a["quantity"]==b["quantity"],(code,j))
    for k,name,unit,n,d in (("WB05C.14@28","人参","两",2,1),("WB05C.14@30","九制洋参","两",4,1),
                            ("WB01I.29@71","大黄","两",8,1),("WB01I.29@73","高米醋","斤",3,2)):
        a=read(k)["args"]
        q,=a["quantity"]["terms"]
        require((a["material"],q["unit"],q["numerator"],q["denominator"])==(name,unit,n,d),k)
    require(read("WB05C.14@30")["when"]==["and","代人参"] and
            read("WB01I.29@73")["args"]["role"]=="processing","替代与炮制")
    for code,ids in (("WB03B.5",(2,4,5,6,7)),("WB03C.25",(2,3,4,5,6)),
                     ("WB03I.7",(6,7,8,9,10,11,12,14)),("WB05C.18",(6,7,8,9,18))):
        steps=[read(f"{code}@{j}")["args"]["step_index"] for j in ids]
        require(all(a<b for a,b in zip(steps,steps[1:])),(code,"制法先后"))
    require([read(f"WB03I.7@{j}")["args"]["duration"]["value"] for j in (6,8)]==[3,6],
            "专翕大生膏先三后六")
    for k,cups in zip(("WB02F.14@2","WB02F.22@2","WB02F.41@2","WB02F.46@2"),(3,3,2,2)):
        a=read(k)["args"]
        require(a["qualifier"]=="八分" and a["additional_water"] is False and
                a["quantity"]["numerator"]==cups and a["quantity"]["unit"]=="杯",k)
