"""本草校读的实际作用域。校读锚点、释义所需上下文与发生切换的项分别给出。"""
from collections import defaultdict
from global_books.bc import require

# 逐处检查切换项；未列的取义不自动反选为相反的底本判断。
_SWITCH = {
    "6.site1":(17,18), "8.site1":(12,13,14), "8.site2":(15,), "8.site3":(16,),
    "9.word1":(10,), "9.word2":(11,), "11.extra1":(2,), "70.word1":(15,),
    "71.site1":(13,), "73.word1":(16,), "106.word1":(9,), "111.site1":(24,25),
    "115.word1":(30,), "116.site1":(18,), "118.site1":(20,), "121.site1":(19,),
    "174.word1":(14,), "174.word2":(15,), "174.word3":(16,), "179.word1":(5,),
    "185.site1":(30,), "195.word1":(8,), "198.site1":(15,), "202.site1":(17,),
    "209.site1":(22,), "216.word1":(12,13,14), "225.site1":(27,), "238.word1":(9,),
    "255.word1":(7,), "292.word1":(13,), "299.site1":(11,), "300.site1":(13,),
    "305.site1":(25,), "309.site1":(18,), "319.site1":(15,), "330.word1":(11,12),
    "342.word2":(10,), "363.extra1":(1,), "intro.enumeration":(24,25,41,42),
    "intro.lists":(8,9,10,11), "catalogue.chalk":(20,21), "sulfur.site":(16,),
}
_NAMES = {40,43,44,93,124,143,146,154,183,255,285,310,315,331,342,344,351,360,363}
# 需要检查承接的邻项。它们仍各保留自己的条件和角色。
_CONTEXT = {
    "6.word1":(11,12,13), "9.word1":(9,), "9.word2":(9,10), "11.extra1":(3,7),
    "73.word1":(13,14), "78.word1":(9,10,11), "106.word1":(7,8),
    "167.word1":(15,16,17), "174.word1":(11,12,13), "174.word2":(12,13,14),
    "174.word3":(12,13,14,15), "215.word1":(14,), "216.word1":(15,16),
    "340.word1":(10,11), "342.word1":(5,8), "342.word2":(9,), "364.word1":(10,11),
    "80.site1":(19,20), "242.site1":(16,17), "sulfur.site":(12,13,14),
}
_INTERPRET = {
    "32.extra1":("alias","flavour"), "50.word1":("effect","effect"),
    "78.word1":("indication",), "149.word1":("indication","effect"),
    "167.word1":("part_of","material_attribute"), "214.word1":("material_attribute","material_attribute"),
    "340.word1":("effect",), "342.word1":("indication",),
    "350.word1":("effect","material_attribute"), "364.word1":("indication","indication"),
}
_SITE = {6,8,10,19,21,53,57,71,80,111,115,116,118,121,123,131,142,147,167,184,
         185,197,198,202,203,208,209,225,242,259,296,299,300,305,309,317,319,348}


def _index(research):
    locs={l["key"]:l for l in research["locations"] if l["batch"].startswith("BC")}
    items={i["id"]:i for l in locs.values() for i in l["items"]}
    entries=[i for i in items.values() if i["relation"]=="目录所属"]
    require(len(entries)==365,"目录主条")
    triples={}
    for l in locs.values():
        if l["clause"] and l["items"][0]["relation"]=="条号":
            n=int(l["clause"])
            card=entries[n-1]
            require(card["note"]==f"对应第{n}条",card)
            triples[n]=[card["id"],l["items"][0]["id"]]
    for l in locs.values():
        if l["clause"] and l["items"][0]["relation"]=="原称":
            triples[int(l["clause"])].append(l["items"][0]["id"])
    require(len(triples)==365 and all(len(x)==3 for x in triples.values()),"目录题名与正文首称")
    return locs,items,triples


def _terms(read,ids):
    result=[]
    for k in ids:
        f=read(k)
        a=f["args"]
        effect={key:a[key] for key in ("action","target","part","scope","indication","quality")
                if a.get(key) is not None}
        result.append(dict(item=k,predicate=f["predicate"],bearer=f["subject"][1],
                           value=f["object"][1],when=f["when"],**effect))
    return result


def _operation(short,first,items,locs,triples,read,hits):
    def refs(*positions):
        return [f"{first}@{j}" for j in positions]
    n=int(short.split(".")[0]) if short[0].isdigit() else None
    row=locs[first]
    context=refs(*_CONTEXT.get(short,()))
    params={}
    mode="switch" if short in _SWITCH else "interpretation"
    if n in _NAMES and (short.endswith(".name1") or short=="363.extra1"):
        nearby=[43,44] if n in (43,44) else [n]
        records=[]
        for num in nearby:
            d,h,b=triples[num]
            context.extend((d,h,b))
            records.append(dict(number=num,catalogue=items[d]["quote"],heading=items[h]["quote"].split("　",1)[1],
                                opening=items[b]["quote"].strip("　，。"),selected=read(b)["object"][1]))
        params.update(names=records,within_entry=True)
        if n in (43,44):
            require("".join(x["heading"] for x in records)=="".join(x["opening"] for x in records),short)
        if n in (310,315):
            x=records[0]
            require(x["heading"]+x["opening"][0]==x["catalogue"]==x["opening"][1:],short)
        if n in (310,315,363):
            context.append(triples[n][2].split("@")[0]+"@2")
        if n in (124,146,342):
            params["restricted_part"]={124:"根",146:"根皮",342:"皮"}[n]
        if n in (146,285,310,315,363):
            mode="switch"
    elif n in _SITE and ".site" in short or short=="sulfur.site":
        context.append(triples[n or 216][2])
        context.extend(i["id"] for i in row["items"] if i["relation"] in
                       ("部位或所取物","状态限定","附载对象","合称"))
        params["bearers"]=_terms(read,hits)
        if short=="115.site1":
            mode="variable"
            params["subject_choices"]=read(hits[-1])["args"]["subjects"]
        elif short in ("6.site1","8.site1"):
            require(all(read(k)["when"]==["and","久服"] for k in hits),short)
            params["shared_bearer"]=True
        elif short=="sulfur.site":
            require(read(hits[0])["predicate"]=="textual_reading" and
                    read(hits[1])["predicate"]=="habitat",short)
            params.update(appendix=hits[0],source=hits[1])
        else:
            require(all(read(k)["relation"] in ("产地与环境","形态") for k in hits),short)
    elif short=="215.word1":
        mode="variable"
        params["scope_choices"]=[[read(k)["args"]["branches"][j] for k in hits] for j in range(3)]
        params["bearer"]="麻蕡"
    elif short=="intro.grade":
        context=[f"BC000.{i}@{j}" for i in (3,4,5) for j in (1,2,3)]+[f"BC000.7@{j}" for j in range(1,6)]
        params.update(grades=[read(f"BC000.{i}@2")["object"][1] for i in (3,4,5)],
                      recipe_roles=[read(f"BC000.7@{j}")["object"][1] for j in range(1,5)],assigned=False)
    elif short=="intro.nine":
        params.update(second=[read(k)["args"]["cardinality"] for k in hits],joint_roles=["佐","使"])
    elif short=="intro.compatibility":
        context=refs(30,31,32,33)
        params["permission"]=[read(k)["when"] for k in hits]
        params["prohibition"]=[read(k)["unless"] for k in context]
    elif short in ("intro.enumeration","intro.lists","catalogue.chalk"):
        cols=refs(*_SWITCH[short])
        context.extend(cols)
        if short=="catalogue.chalk":
            context.extend(triples[325]+triples[326])
        params.update(pairs=[cols[:2]]+([cols[2:]] if len(cols)>2 else []))
    elif short=="89.extra1":
        context.extend([triples[89][0],triples[89][2],"BC000.19@12"])
        params.update(catalogue=items["BC000.19@12"]["quote"],leaf_name=read(hits[-1])["object"][1])
    else:
        require(short in _SWITCH or short in _INTERPRET or short in ("6.word1","270.word1"),short)
        if short in ("6.word1","270.word1"):
            mode="retained"
        if short in _INTERPRET:
            require(tuple(read(k)["predicate"] for k in hits)==_INTERPRET[short],short)
        params["claims"]=_terms(read,hits)
        if short in ("6.word1","270.word1","167.word1","78.word1","340.word1","364.word1"):
            params["nearby_guards"]={k:read(k)["when"] for k in context}
    return mode,context,params


def generate(research,read,overrides):
    locs,items,triples=_index(research)
    result={}
    for case in research["readings"]:
        key=case["id"]
        if not key.startswith("BC."):
            continue
        short=key[3:]
        first=case["keys"][0]
        hits=list(dict.fromkeys(i for a in case["anchor_hits"] for i in a["items"]))
        mode,context,parameters=_operation(short,first,items,locs,triples,read,hits)
        ids=list(dict.fromkeys(hits+context))
        switches=[f"{first}@{j}" for j in _SWITCH.get(short,())]
        if short in ("146.name1","285.name1","310.name1","315.name1","363.extra1"):
            switches=[triples[int(short.split(".")[0])][2]]
        for x in switches:
            require(x in ids and overrides[x]["original"]!=read(x),x)
        basis=case["preferred"] or case["other"]
        record=dict(items=ids,mode=mode,basis=basis,anchors=hits,parameters=parameters)
        if switches:
            record["switches"]=switches
        result[key]=record
    require(len(result)==99,"本草校读总数")
    return result


def verify(research,read,overrides,data):
    locs,items,triples=_index(research)
    require(generate(research,read,overrides)==data,"本草校读生成表")
    switched=set()
    for c in research["readings"]:
        key=c["id"]
        if not key.startswith("BC."):
            continue
        row=data[key]
        ids=row["items"]
        require(set(c["keys"])=={x.split("@")[0] for x in ids} and len(set(ids))==len(ids),key)
        require((row["mode"]=="variable")==(c["decision"]=="未决"),key)
        require((row["mode"]=="switch")==bool(row.get("switches")),key)
        require(bool(row["basis"]) and bool(row["parameters"]),key)
        for x in ids:
            it=items[x]
            l=locs[x.split("@")[0]]
            require(l["text"][it["start"]:it["end"]]==it["quote"],x)
            f=read(x)
            require(f["mode"]==it["mode"] and f["object"][1]==it["object"],x)
            if x in row.get("switches",()):
                switched.add(x)
                old=overrides[x]["original"]
                if old["predicate"]=="textual_reading":
                    require(old["args"]["unresolved_slots"],x)
            if x in row["anchors"] and row["mode"]=="variable" and it["mode"]=="待考":
                require(f["args"]["choice"]==key and f["args"]["selected"] is False,x)
    # 瓜蒂取域是新增专题，不能填入旧校读清单。
    require(switched=={k for k,v in overrides.items() if k.startswith("BC") and "original" in v}
            - {"BC201.22@11"},"本草原读差量")
    for key in ("BC.intro.enumeration","BC.intro.lists","BC.catalogue.chalk"):
        for x,y in data[key]["parameters"]["pairs"]:
            require(overrides[x]["original"]==overrides[y]["original"] and read(x)!=read(y),key)
    require(data["BC.intro.nine"]["parameters"]["second"]==[1,3,9] and
            data["BC.intro.grade"]["parameters"]["grades"]==["君","臣","佐、使"],"职分与合计")
    pairing=data["BC.intro.compatibility"]["parameters"]
    require(pairing["permission"]==[["and","有毒","宜制"]]*2 and
            pairing["prohibition"]==[["or","有毒"],["or","宜制"]]*2,"不尔与许可")
    for x,term in (("BC011.2@2","左⿰耳丐"),("BC346.36@1","⿸庶䖵蟲")):
        require(overrides[x]["original"]["object"][1]==term and term in items[x]["quote"],x)
    for k in ("BC001.13@17","BC001.13@18","BC001.17@12","BC001.17@13","BC001.17@14"):
        a=read(k)
        options=overrides[k]["original"]["args"]["unresolved_slots"]["bearer"]
        require(a["args"]["bearer"]==options[0] and a["args"]["scope"]=="main" and
                a["when"]==["and","久服"],k)
    for x in range(14,17):
        k=f"BC161.28@{x}"
        require(overrides[k]["original"]["when"]==["and"] and overrides[k]["original"]["time"] is None
                and read(k)["when"]==["and","久服"] and read(k)["time"]["op"]=="sustained",k)
    for k,guard in (("BC001.13@12","作汤"),("BC001.13@13","作汤"),("BC001.13@14",None),
                    ("BC261.20@10","熨"),("BC261.20@11",None),("BC161.14@14",None),
                    ("BC161.14@15","多食"),("BC224.30@9","石淋"),("BC327.32@10","阴肿痛引腰背")):
        require(read(k)["when"]==(["and",guard] if guard else ["and"]),k)
    for n in _NAMES:
        name=triples[n][2]
        require(read(name)["args"]["name"]==items[name]["object"],name)
    for ids in (range(1,5),range(11,15),range(4,6)):
        num={1:7,11:8,4:11}[ids.start]
        for j in ids:
            x=f"BC000.{num}@{j}"
            a=read(x)["args"]
            if num==7:
                require(a["assignment_scope"]=="formula" and not a["assigned_by_grade"],x)
            elif num==8:
                require(a["source_material"]==items[x]["object"] and not a["exhaustive"],x)
            else:
                require(a["probability"]=="unspecified" and a["stage"]==items[x]["conditions"][0]
                        and read(x)["mode"]=="推测",x)
