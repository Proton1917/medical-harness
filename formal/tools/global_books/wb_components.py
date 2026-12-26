"""《温病条辨》方后加减、药量与服法。主列原位不重排，复合句不生成无条件的单味方。"""
from copy import deepcopy
import re
from global_ledger import require

# 逐字核对分项的列药范围。保留异读中已有的简称，不按字数猜药名。
# 每条列“所加、所去、加倍”，指方文中的一次合写，不能移用到另一方次。
_CHANGES={
 "01A.19@18":("马勃 元参",""), "01A.19@19":("","芥穗 豆豉"),
 "01A.19@22":("细生地 麦冬",""), "01A.19@23":("知母 黄芩 栀子",""),
 "01B.7@4":("石膏 知母",""), "01B.7@6":("","薄荷 苇根"),
 "01C.15@3":("金汁 人中黄",""), "01D.55@2":("钩藤 丹皮 羚羊角",""),
 "01H.25@4":("贝母 栝蒌",""), "01I.11@2":("","苏叶 羌活"),
 "01I.11@4":("苍术 厚朴",""), "01I.12@16":("术 朴",""),
 "02B.40@18":("黄连 黄柏",""), "02H.31@5":("通草 薏仁",""),
 "01E.17@1":("杏仁 滑石","牛蒡子 元参"), "01E.19@1":("生地 丹皮 赤芍 麦冬",""),
 "01E.21@1":("杏仁 石膏 黄芩","牛蒡子 元参 芥穗"),
}
# 用方名内有明确动作的部分。仅有“加减”字样的方名不拆，煎送和入煎分开。
_FORMULAE={
 "01B.21@1":("玉女煎","元参","牛膝"),
 "01B.48@3":("清营汤","","黄连"),
 "01C.1@5":("银翘散","细生地 丹皮 大青叶","豆豉","元参"),
 "01C.35@5":("普济消毒饮","","柴胡 升麻"),
 "01D.31@1":("清络饮","甘草 桔梗 甜杏仁 麦冬 知母",""),
 "01D.35@1":("小半夏加茯苓汤","厚朴 杏仁",""),
 "01D.49@3":("清络饮","杏仁 薏仁 滑石",""),
 "01E.9@1":("银翘散","杏仁 滑石","牛蒡 元参"),
 "01E.11@1":("银翘散","生地 丹皮 赤芍 麦冬",""),
 "01E.13@1":("银翘散","杏仁 石膏 黄芩","牛蒡子 元参 芥穗"),
 "01F.7@1":("清宫汤","银花 赤小豆皮","莲心 麦冬"),
 "01F.7@2":("清宫汤","银花 赤小豆皮","莲心 麦冬"),
 "01F.22@1":("千金苇茎汤","杏仁 滑石",""),
 "01I.16@1":("桂枝柴胡各半汤","吴萸 楝子 茴香 木香",""),
 "02C.18@1":("银翘散","细生地 大青叶 元参 丹皮","豆豉"),
 "02C.26@5":("银翘散","生地 元参",""),
 "02E.7@1":("半夏泻心汤","枳实 杏仁","人参 干姜 大枣 甘草"),
 "02F.10@1":("四苓","厚朴 秦皮",""), "02F.18@1":("四苓","木瓜 草果 厚朴",""),
 "02F.37@1":("附子理中汤","广皮 厚朴","甘草"),
 "02G.14@1":("五苓散","防己 桂枝 薏仁",""),
 "02H.56@2":("半夏泻心汤","枳实 生姜","人参 干姜 大枣 甘草"),
 "02J.48@5":("小柴胡汤","干姜 陈皮",""),
 "06E.2@15":("白虎","旋覆 杏仁",""),
}
# 多味共写的明量。每味各有独立数值；“各”与逐味重列同数分别保留。
_GROUPS={
 "01A.19@15":("藿香 郁金","三钱 三钱"),
 "01A.19@20":("白茅根 侧柏炭 栀子炭","三钱 三钱 三钱"),
 "01B.7@5":("元参 犀角","二钱 一钱"),
 "01B.7@7":("麦冬 细生地 玉竹 丹皮","各二钱"),
 "01C.15@1":("竹沥 梨汁","各五匙"),
 "01C.15@4":("银花 荷叶 石菖蒲","三钱 二钱 一钱"),
 "01F.16@3":("滑石 桔梗 苇根","六钱 五钱 五钱"),
}
# 原分项有确切药名或方名、受者却占据处方槽时，用上下文明确的本方。
_RX={
 "01D.55":"清营汤","02B.20":"白虎汤","02B.40":"导赤","02C.26":"银翘散",
 "02G.14":"五苓散加味","02G.17":"五苓散加味","02H.31":"二加减正气散","02I.17":"加减木防己汤",
 "02J.5":"白虎","02K.44":"附子理中汤","03A.10":"复脉汤","03C.1":"复脉汤",
 "06B.14@15":"银翘散","06B.14@22":"清营汤","06B.14@23":"清营汤","06B.14@24":"清营汤",
}
_NAME={
 "01A.19@21":"杏仁","01A.20@80":"黄芩","01I.11@1":"羌活",
 "01I.12@12":"苏叶","01I.12@13":"苏梗","01I.12@15":"黄芩",
 "02B.40@17":"淡通之阳药","02H.31@4":"防己","04C.8@20":"甘草","06B.14@15":"桑叶",
}
_NUM=r"[一二三四五六七八九十百半]+"
_PAIR=re.compile("("+_NUM+")(酒杯|茶匙|[钱两斤分升合枚片匙杯丸])(半?)")


def _amount(text):
    # 与温病原列共用量纲。半酒杯仍是酒杯，钱与分并列，不换算为其他单位。
    from global_book_terms import DIMENSION
    from global_books.sh import number
    if text=="各等分":return dict(op="equal_parts")
    if text in ("数合","少许","数斤","分许"):
        return dict(op="unspecified",expression=text)
    terms=[]
    while text:
        m=_PAIR.match(text)
        require(m,("温病加减量",text))
        n,unit,half=m.groups()
        value=0 if n=="半" else number(n)
        require(value is not None and not (n=="半" and half),text)
        extra=bool(half) or n=="半"
        terms.append(dict(unit=unit,dimension=DIMENSION[unit],
                          numerator=2*value+1 if extra else value,denominator=2 if extra else 1))
        text=text[m.end():]
    require(terms,"温病空量")
    return dict(op="sum",terms=terms)


def _part(name,op="add",amount=None,**other):
    row=dict(material=name,operation=op,**other)
    if amount:row["quantity"]=_amount(amount)
    return row


def _action(add,remove,double=""):
    return [_part(name,op) for op,names in (("remove",remove),("add",add),("double",double))
            for name in names.split()]


def _group(key):
    names,values=_GROUPS[key]
    names=names.split()
    each=values.startswith("各")
    amounts=[values[1:]]*len(names) if each else values.split()
    require(len(names)==len(amounts),key)
    return [_part(name,amount=q,distributive=each) for name,q in zip(names,amounts)]


def _rows(k,f):
    a=f["args"]
    v=f["object"][1]
    r=f["relation"]
    s=f["subject"][1]
    base=k.split("@")[0]
    if k in _GROUPS:return _group(k)
    if k in _CHANGES:
        rows=_action(*_CHANGES[k])
        if k in ("01A.19@22","02B.40@18","02H.31@5","01I.12@16"):
            for x in rows:x["context"]=v
        return rows
    if k in _FORMULAE:
        rx,*edits=_FORMULAE[k]
        rows=_action(*edits)
        if k in ("01F.7@1","01F.7@2"):
            rows.append(_part(v.split("送")[-1],"煎送"))
        for x in rows:x["prescription"]=rx
        return rows
    if k=="01H.25@6":
        return [_part("犀角"),_part("羚羊角"),_part("牛黄",optional=True)]
    if k in _NAME:
        return [_part(_NAME[k],"remove" if r in ("去药","减味") else "add",context=v)]
    if k=="02K.19@7":
        return [_part("陈仓米",amount="各等分",distributive=True,comparison="本方",result="仓廪散")]
    if k=="02B.43@3":
        return [_part("新加黄龙汤","顿服","一杯",dose_index=1),
                _part("参汁","冲入","五分",dose_index=1),_part("姜汁","冲入","二匙",dose_index=1)]
    if k in ("02B.43@5","02B.43@6"):
        return [_part("新加黄龙汤","再服","一杯",dose_index=a["dose_index"],after_dose=a["after_dose"],
                      instruction=v)]
    if k=="03F.64@8":return [_part("天台乌药散","和服","一钱",preparation="黄酒和服")]
    if k=="02B.40@34":return [_part("增液合调胃承气汤","缓服","半杯",interval="约二时")]
    if k=="02I.43@1":return [_part("保和丸","煎送","三钱")]
    if k=="01G.20@3":
        return [_part("荷叶汁","点入",quantity=dict(op="one_of",unit="茶匙",dimension="capacity",values=[2,3]))]
    if k=="02E.22@4":return [_part("竹沥","冲入","五茶匙")]
    if k=="03F.64@2":return [_part("麸",amount="数合")]
    if k=="06C.9@8":return [_part("蝎末",amount="少许")]
    if k=="05C.12@30":return [_part("洋参","代用","数斤",replaces="人参")]
    if k=="01I.24@19":return [_part("天台乌药散","初用","二钱",dose_index=1)]
    if k=="01I.25@14":return [_part("天台乌药散","用方","一钱")]
    if k=="01I.25@15":return [_part("巴豆霜","用方","分许")]
    if k=="03I.7@16":return [_part(s,"渐加至","三钱",per_dose=True)]
    if k in ("03A.23@4","03A.23@5","03A.23@6","03A.23@7"):
        return [_part(v[:2],"set",v[-2:],amount_includes_base=True)]
    if k=="02G.17@4" or base=="02G.6" and "共四两半" in v:
        return [_part(a["material"],"set",amount_includes_base=True,quantity=a["quantity"])]
    if k=="01C.9@8":
        return [_part("元参","set","一两",amount_includes_base=True)]
    if k=="01B.15@3":return [_part("人参","double",prescription="白虎加人参汤")]
    if k in ("03F.25@17","03F.27@15"):return [_part("桂枝","double",prescription="小青龙汤")]
    if k in ("03F.25@18","03F.27@20"):return [_part("干姜","decrease",prescription="小青龙汤",factor_unknown=True)]
    if k in ("01B.18@3","01D.21@3"):
        rx,name=("白虎加人参汤","人参") if k=="01B.18@3" else ("白虎加苍术汤","苍术")
        return [_part(name,amount=v,prescription=rx)]
    if r=="用量" and base=="05C.15" and "所加" in s:
        rx,name=s.split("所加")
        return [_part(name,amount=v,prescription=rx,distributive=True)]
    if k=="05C.4@14":return [_part("安边桂","用量","五钱",case_subject="所治妇人")]
    if r=="用量" and a.get("material") and a.get("prescription") and _PAIR.fullmatch(v):
        return [_part(a["material"],"用量",v)]
    if r in ("加味","加药","复纳"):
        # 锚定剂量的整个尾串。半夏、五味子不含可解析的量，不拆。
        if m:=re.fullmatch(r"(.+?)((?:"+_PAIR.pattern+r")+)",v):
            name,amount=m[1],m[2]
            extra={}
            if k=="02J.40@3":extra["preparation"]="滴入"
            if k=="03C.20@4" or k=="03C.25@5":extra["preparation"]="末"
            if name=="酒炒大黄":
                name="大黄"
                extra["preparation"]="酒炒"
            if k=="03I.7@23":
                name="鹿茸"
                extra["preparation"]="为末"
            if k=="02G.17@5":
                name="附子"
                extra["selection"]="大者"
            if k in ("02G.8@1","02G.8@2"):extra["distributive"]=True
            if k=="02G.17@2":extra["amount_includes_base"]=False
            return [_part(name,"复纳" if r=="复纳" else "add",amount,**extra)]
    if r in ("加药","加味","去药","减味","重加") and (base in _RX or k in _RX):
        return [_part(v,{"去药":"remove","减味":"remove","重加":"重加"}.get(r,"add"))]
    return []


def components(loc,it,f):
    if not it["id"].startswith("WB"):return f
    k=it["id"][2:]
    a=f["args"]
    if a.get("components") or f["predicate"] in ("ingredient","textual_reading"):return f
    rows=_rows(k,f)
    if not rows:return f
    if k=="01F.16@3":
        require("不痛但阻甚者，加滑石六錢，桔梗五錢，葦根五錢。" in loc["text"],k)
    rx=_RX.get(k,_RX.get(k.split("@")[0],a.get("prescription")))
    if k=="05C.4@14":
        a.pop("prescription",None)
        rx=None
    if f["predicate"]=="prescribed":rx=None
    if not rx and f["subject"][0]=="prescription":rx=f["subject"][1]
    for x in rows:
        if rx:x.setdefault("prescription",rx)
        if k=="02B.43@3" and x["material"]=="参汁":
            # 冲入参汁的“分”不可直接按主列人参的药材重折算。
            x["quantity"]["terms"][0]["dimension"]="unconverted"
    # 上层只保留真实的单味字段。多味没有唯一受药也没有一项共同总量。
    for name in ("material","quantity","distributive"):
        a.pop(name,None)
        if len(rows)==1 and name in rows[0]:a[name]=deepcopy(rows[0][name])
    if f["predicate"]!="prescribed" and rows[0].get("prescription"):
        a["prescription"]=rows[0]["prescription"]
    a["components"]=rows
    return f


def verify(g):
    """对照编译后实参、联合后件及各读法；不将炮制、倍量和不定量作具体重量。"""
    from global_math import freeze
    from global_program import norm,phase
    p=g["program"]
    forms=g["formulae"]
    checked={}
    for key,ref in g["citations"].items():
        if not key.startswith("WB"):continue
        k=key[2:]
        branch=g["parameters"].get(key,{})
        selected=branch.get("selected",forms[ref["formula"]])
        for mask,f in ((1,branch.get("original",selected)),(14,selected)):
            a=f["args"]
            if f["predicate"] in ("ingredient","textual_reading"):continue
            rows=a.get("components",[])
            if not rows or not isinstance(rows[0],dict) or "material" not in rows[0]:
                require(not _rows(k,f),("加减实参遗漏",key))
                continue
            require(all(x.get("material") and x.get("operation") for x in rows),key)
            if len(rows)>1:
                require(not {"material","quantity","distributive"}.intersection(a),key)
            else:
                require(a.get("material")==rows[0]["material"] and a.get("quantity")==rows[0].get("quantity"),key)
            original=_rows(k,f)
            require(len(original)==len(rows),key)
            for want,got in zip(original,rows):
                if k=="02B.43@3" and want["material"]=="参汁":
                    want["quantity"]["terms"][0]["dimension"]="unconverted"
                if a.get("prescription") and f["predicate"]!="prescribed":
                    want.setdefault("prescription",a["prescription"])
                require(want==got,("受药或药量不符",key,want,got))
            shape=freeze(rows)
            t=phase(f["time"])
            if f["predicate"]=="prescribed":
                expect=(f["strength"],"prescribe",norm(f["object"][1]),("components",shape),t)
            else:
                expect=(f["strength"],f["predicate"],f["relation"],norm(f["subject"][1]),f.get("recipe"),shape,t)
            actual=[]
            for j in ref.get("laws",[]):
                _,head,kind,sources=p["laws"][j]
                if kind!="direct" or not sources.get(key,0)&mask:continue
                atom=freeze(p["atoms"][abs(head)])
                actual.append(atom[1] if atom[0]=="reports" else atom)
            require(actual and all(x==expect for x in actual),("加减未进入实际约束",key))
            if mask==14:checked[k]=rows
    def amounts(k):
        return [(x["material"],[(v["numerator"],v["denominator"],v["unit"],v["dimension"])
                    for v in x["quantity"]["terms"]]) for x in checked[k]]
    require(amounts("01F.16@3")==[(n,[(v,1,"钱","mass")]) for n,v in
            (("滑石",6),("桔梗",5),("苇根",5))],"银翘马勃散三味各量")
    require(all(x["prescription"]=="银翘马勃散" and x["operation"]=="add" for x in checked["01F.16@3"]),"银翘马勃散加味")
    require(amounts("01C.15@2")==[("栝蒌皮",[(1,1,"钱","mass"),(5,1,"分","mass")])],"一钱五分")
    require(amounts("02G.8@4")==[("干姜",[(1,1,"两","mass"),(5,1,"钱","mass")])],"一两五钱")
    require(amounts("02B.29@3")==[("梨汁",[(1,2,"酒杯","capacity")])],"半酒杯")
    require(amounts("01C.15@1")==[(x,[(5,1,"匙","capacity")]) for x in ("竹沥","梨汁")] and
            all(x["distributive"] for x in checked["01C.15@1"]),"两味各五匙")
    require(checked["02K.19@7"][0]["quantity"]=={"op":"equal_parts"} and
            checked["01H.25@6"][-1].get("optional"),"等分与或加")
    require(not checked["02G.17@2"][0]["amount_includes_base"] and
            checked["02G.17@4"][0]["amount_includes_base"] and
            checked["02G.17@4"][0]["quantity"]["numerator"]==2,"桂枝加量与总量")
    require([x["material"] for x in checked["02B.43@3"]]==["新加黄龙汤","参汁","姜汁"],"先用一杯另冲入")
    require(all(checked["02I.17@"+str(i)][0]["prescription"]=="加减木防己汤" for i in range(10,14)),"寒胜不是方名")
    require(g["parameters"]["WB01D.34@4"]["original"]["args"]["components"][0]["material"]=="枯梗"
            and checked["01D.34@4"][0]["material"]=="桔梗","枯梗与桔梗分读")
