"""从方中实际一味到本草所列材料的有向对读。书证是编译前提，不产生处方或疗效。"""
from collections import Counter, defaultdict
from itertools import product
from global_books import bc
from global_ledger import require

LEAN = "MedicalHarness.Global.Books.Materials."
# 不按去掉生、炙、心、皮等字后的近似词自动对齐。以下限定仅在指定方次生效。
BASIS = {
    "chengqi":"X09 限两张方的酒洗大黄。温病同名大方亦列大黄、芒硝、厚朴、枳实，但列序、量、制法分开。",
    "shizao":"X20 两张十枣汤主列三味同序，芫花均明标熬。大枣在先煮语中，方后触发条件不随药列合并。",
    "mai":"清宫汤方论引本经心腹结气、伤中伤饱。增液汤再列胃络脉绝及羸瘦短气，均连心。清宫引文的胃脉络绝保留原序。",
    "xuan":"增液汤元参方论明引本经腹中寒热积聚，同本草玄参的主治及苦、微寒对读。不把注文增列的咸转写为本草原文。",
    "bamboo":"清宫汤实列竹叶卷心，方论另释竹叶心。仅对齐竹叶来源，不借本草根、汁、实的描述。",
    "mulberry":"王不留行散实列桑东南根白皮，方后重提桑根皮，吴氏亦引该方。东南、采期及修治仍限本方，叶、耳不在该对应内。",
    "dry":"加减复脉汤实列干地黄，吴氏明言生地晒干。保留本草引文与本经主条分别记录的性，不能因此强设同值。",
    "di":"增液汤细生地方论以生地说逐血痹，本草干地黄条另列生者。限地黄来源及生者分支，不把干品性、作汤条件转给鲜品。",
}
# 入参依次为方中一味、本草锚点、方次内附加前件、书证、所取部位或状态。
def specifications():
    for loc in ("SH08C.3","SH08C.6","WB02A.8"):
        yield "chengqi",loc+"@1","BC241.15@1",[loc+"@2"]+(
            [] if loc.startswith("WB") else [loc+"@3"]),["SH08C.3@1","SH08C.6@1","WB02A.8@1"],"主药"
    for loc in ("SH07B.5","JG12B.4"):
        other="JG12B.4" if loc=="SH07B.5" else "SH07B.5"
        for pos,anchor in ((1,"BC261.18"),(4,"BC241.35"),(6,"BC261.4")):
            suffix="@"+str(pos)
            process=[loc+("@3" if loc=="SH07B.5" else "@2")] if pos==1 else []
            yield "shizao",loc+suffix,anchor+"@1",process,[other+suffix],"主药"
    mai=["WB01C.16@30","WB01C.16@31","WB02B.11@13","WB02B.11@14","WB02B.11@15",
         "WB02B.11@16",*[f"BC011.8@{j}" for j in range(9,15)]]
    yield "mai","WB01C.14@12","BC011.8@1",["WB01C.14@13"],mai,"连心"
    yield "mai","WB02B.9@3","BC011.8@1",["WB02B.9@4","WB02B.9@5"],mai,"连心"
    yield "xuan","WB02B.9@1","BC121.27@1",["WB02B.9@2"],[
        "WB02B.11@6","WB02B.11@11","BC121.27@3","BC121.27@4","BC121.27@6"],"主药"
    yield "bamboo","WB01C.14@5","BC181.4@1",["WB01C.14@6"],["WB01C.16@26"],"卷心"
    yield "mulberry","JG18.15@7","BC181.10@1",["JG18.15@8","JG18.15@9","JG18.16@2"],[
        "WB06E.4@19","JG18.16@11","WB06E.4@26"],"东南根白皮"
    yield "dry","WB03A.20@3","BC001.13@1",["WB03A.20@4"],["WB03A.21@9","WB03A.21@12","BC001.13@4"],"干品"
    yield "di","WB02B.9@6","BC001.13@15",["WB02B.9@7"],[
        "BC001.13@1","BC001.13@8","WB02B.11@19","WB02B.11@20","WB03A.21@4","WB03A.21@9"],"生者"


def _indices(research):
    lines = {l["key"]:l for l in research["locations"] if l["batch"][:2] in ("BC","JG","SH","WB")}
    items={i["id"]:i for l in lines.values() for i in l["items"]}
    studies={f["id"]:f["data"] for s in research["studies"] for f in s["findings"]}
    names=defaultdict(list)
    dependents=defaultdict(list)
    source={l["line"]:l for l in lines.values() if l["book"]=="神农本草经"}
    # 原词来自首轮表，按字符偏移回指。特别保留原称与别名重名、附载对象另起主体。
    for q,rows in studies.items():
        if not (q.startswith("BC") and q.endswith(".table")):
            continue
        for d in rows:
            body=source[d["line"]+1]
            offset=0
            for subject in [d["main"],*d["others"],*d["unassigned"]]:
                for c in subject["claims"]:
                    end=offset+len(c["source"])
                    if c["role"] in ("原称","别名"):
                        ref,=[i for i in body["items"] if i["start"]==offset and i["end"]==end]
                        require(c["term"] in ref["quote"],ref["id"])
                        if c["role"]=="别名" or subject["scope"]=="主药":
                            names[c["term"]].append((d["number"],ref["id"],subject["scope"],c["role"]))
                        elif subject["scope"]=="附载对象":
                            dependents[c["term"]].append(ref["id"])
                    offset=end
    index=bc.formula_index(research["locations"],studies,names)
    return lines,items,index,dependents


def _evidence(items):
    def same(k1,k2):
        require(items[k1]["object"]==items[k2]["object"],(k1,k2))
    same("WB02B.11@11","BC121.27@6")
    same("WB01C.16@30","BC011.8@9")
    same("WB02B.11@15","BC011.8@12")
    same("JG18.15@7","WB06E.4@19")
    same("WB02B.11@20","BC001.13@8")
    for k in ("WB01C.16@30","WB02B.11@11"):
        require("本經" in items[k]["quote"],k)
    require(items["WB01C.16@32"]["object"]=="胃脉络绝" and
            items["WB02B.11@15"]["object"]=="胃络脉绝","脉络两种原序")
    for k,v in (("WB02B.11@14",10),("WB02B.11@16",13),("WB01C.16@31",10)):
        require(items[k]["object"]=="".join(items[f"BC011.8@{j}"]["object"] for j in (v,v+1)),k)
    require(items["JG18.16@11"]["conditions"]==items["WB06E.4@26"]["conditions"]==["风寒"]
            and items["JG18.16@11"]["mode"]==items["WB06E.4@26"]["mode"]=="禁","风寒例外")
    require(items["WB03A.21@12"]["layer"]=="引文" and items["WB03A.21@12"]["object"]=="甘平"
            and items["BC001.13@4"]["object"]=="寒","地黄读法")


def _dry_readings():
    """固定本经寒。两布尔值分别表示接受引文之平及施加到本经同一对象的平。"""
    trials=[]
    for accept,same,exclusive in product((False,True),repeat=3):
        models=[[x,y] for x,y in product((False,True),repeat=2)
                if (not accept or x) and (not same or x==y) and (not exclusive or not y)]
        require(bool(models) != (accept and same and exclusive),"地黄分支与定理不符")
        trials.append(dict(accept=accept,same=same,exclusive=exclusive,models=models))
    return trials


def compile_materials(research):
    lines,items,index,dependents=_indices(research)
    _evidence(items)
    links=[]
    active=set()
    for group,k,anchor,steps,refs,part in specifications():
        it=items[k]
        loc=lines[anchor.split("@")[0]]
        refs=list(dict.fromkeys([k,*steps,anchor,*refs]))
        for ref in refs:
            row=lines[ref.split("@")[0]]
            raw=items[ref]
            require(row["text"][raw["start"]:raw["end"]]==raw["quote"],ref)
        require(k not in active and it["relation"] in ("列药","组成","入方"),k)
        active.add(k)
        links.append(dict(group=group,source=k,anchor=anchor,requires=[k,*steps],sources=refs,
                          recipe=it["subject"],member=it["object"],number=int(loc["clause"]),
                          material=loc["items"][0]["subject"],selection=part,
                          attributes=[[items[x]["relation"],items[x]["object"]] for x in steps]))
    pending={}
    for word,col in index["columns"].items():
        rest=[k for k in col["items"] if k not in active]
        if rest:
            candidates=col["main"]+col["other"]+dependents.get(word,[])
            pending[word]=dict(items=rest,candidates=candidates,
                               reason="多处同称" if len(candidates)>1 else
                               "仅原词对读" if candidates else "原词未定位，未作简繁或制法归并")
    require(len(active)==16 and sum(len(v["items"]) for v in pending.values())+len(active)==2749,"方药范围")
    return dict(links=links,pending=pending,special=index["special"],basis=BASIS.copy(),
                scope="仅限所列方次的材料指向。方中部位、制法与药量保留，不能转入本草主药药性、方证、疗效或安全性。其余逐项保留检索状态。",
                contrast=dict(sources=["BC001.13@4","WB03A.21@9","WB03A.21@12"],
                              trials=_dry_readings(),minimal=["accept","same","exclusive"],
                              modelOrder=["引文的平被采纳","本经同一对象取平"],
                              reason="本经干地黄性寒。吴氏引本草甘平未明所据，不把引文当成本经同一版本、同一状态的唯一药性。"),
                proofs=[LEAN+x for x in ("rhubarb","mai","mulberry","reference_iff","no_transfer","dry_evidence","nature_iff")])


def install_materials(table,read,data):
    """题名、方中量法和部位合取。底本引文作静态证据，不把接受注文作为前件。"""
    from global_program import content,selector
    out=[]
    for link in data["links"]:
        k=link["source"]
        f=read(k)
        a=f["args"]
        require(f["predicate"]=="ingredient" and a["material"]==link["member"] and
                a["prescription"]==link["recipe"] and a.get("role","member")=="member",k)
        origin=read(link["anchor"])
        require(origin["args"]["material"]==link["material"] and
                origin["relation"]==("状态限定" if link["group"]=="di" else "原称"),k)
        needs=[table.code(selector(k,f))]
        for x in link["requires"]:
            g=read(x)
            require(g["recipe"]==f["recipe"] and g["mode"]=="陈述",x)
            h=table.code(content(x,g))
            require(any(table.rules[j][1]==h for j in table.routes[x]),x)
            needs.append(h)
        head=table.code(("material_reference",f["recipe"],a["position"],a["material"],
                         link["material"],link["selection"],tuple(map(tuple,link["attributes"]))))
        name="material."+k
        j=table.add(needs,head,"link/"+name,12,"bridge")
        out.append(dict(id=name,sources=link["sources"],law=j,configs=12,
                        scope=data["basis"][link["group"]]))
    return out


def verify_materials(research,data):
    """按原方文及本草原句独立恢复入参。拒绝补填未载炮制、删去连心、错认主药等改动。"""
    expected=compile_materials(research)
    require(data==expected,"方药对应或待考表变动")
    lines={l["key"]:l for l in research["locations"]}
    original={i["id"]:i for l in lines.values() for i in l["items"]}
    words=[
        ("大黃（四兩，酒洗）","大黃"),("大黃（四兩，酒洗）","大黃"),("大黃（六錢）","大黃"),
        *([("芫花（熬）","芫花"),("甘遂","甘遂"),("大戟","大戟")]*2),
        ("連心麥冬（三錢）","麥門冬"),("麥冬（連心，八錢）","麥門冬"),
        ("元參（一兩）","玄參"),("竹葉捲心（二錢）","竹葉"),
        ("桑東南根白皮（十分，三月三日採）","桑根白皮"),("乾地黃（六錢）","乾地黃"),("細生地（八錢）","生者")]
    require(len(data["links"])==len(words),"方药书证长度")
    for link,(formula,drug) in zip(data["links"],words):
        k=link["source"]
        require(formula in original[k]["quote"] and drug in original[link["anchor"]]["quote"],k)
        for step,(role,value) in zip(link["requires"][1:],link["attributes"]):
            require(original[step]["relation"]==role and original[step]["object"]==value,step)
    paired=[x["source"] for x in data["links"]]
    rest=[k for p in data["pending"].values() for k in p["items"]]
    special=list(data["special"])
    require(len(set(paired+rest+special))==len(paired)+len(rest)+len(special)==2751,"方药分项重复")
    require(data["pending"]["知母"]["reason"]=="多处同称" and
            data["pending"]["赤小豆"]["candidates"],"本草别名与附药")
    return True
