"""《伤寒论》《金匮要略》方文中合写的受物、用量及动作。
只为所核本句分配数量，不扩大到原方主列、另一变法或同名方。兼查《本经》原有实参。
"""
from global_ledger import require
from global_books.sh import measure

# 每项依次为来源、原分项的简体宾语、受量对象、量。以分项所指的动作、条件与时序为准。
# 一个原分项同时给出两物或多物时另见 _GROUPS。词形相似不用于全书匹配。
_UNITS = """
SH06B.26@2 甘澜水一斗 甘澜水 一斗
SH07A.9@7 别捣甘遂末一钱匕 甘遂 一钱匕
SH07A.9@8 白蜜二合 白蜜 二合
SH07A.29@4 汤用五合 汤 五合
SH07B.6@5 大枣肥者十枚 大枣 十枚
SH07B.11@2 以麻沸汤二升渍之 麻沸汤 二升
SH07B.15@3 以麻沸汤二升渍之 麻沸汤 二升
SH07B.45@6 以香豉一合 香豉 一合
SH07B.45@7 热汤七合 热汤 七合
SH07C.33@2 清酒七升 清酒 七升
SH08D.23@1 大猪胆一枚 猪胆 一枚
SH08D.23@3 和少许法醋 法醋 少许
SH08E.42@2 潦水一斗 潦水 一斗
SH11B.21@6 赤石脂末方寸匕 赤石脂 一方寸匕
SH11B.28@5 白蜜一升 白蜜 一升
SH11B.28@6 白粉五合 白粉 五合
SH11B.43@8 以水一升 水 一升
SH11B.63@16 纳散三方寸匕 四逆散 三方寸匕
SH14.9@2 清浆水七升 清浆水 七升
SH22.45@3 以麻沸汤二升渍之 麻沸汤 二升
SH22.62@3 清酒六升 清酒 六升
JG02B.18@3 生姜四片 生姜 四片
JG02B.18@4 大枣一枚 大枣 一枚
JG03.8@5 更以泉水二升 泉水 二升
JG03.12@5 更以泉水二升 泉水 二升
JG03.16@5 更以泉水二升 泉水 二升
JG03.20@5 更以泉水二升 泉水 二升
JG04.6@3 锻灶下灰一斗 锻灶下灰 一斗
JG04.6@4 清酒一斛五斗 清酒 一斛五斗
JG05.11@6 井花水三升 井花水 三升
JG05.14@2 一杯 酒 一杯
JG05.14@5 生地黄二斤 生地黄 二斤
JG05.33@2 浆水一斗五升 浆水 一斗五升
JG05.43@4 姜五片 姜 五片
JG05.43@5 枣一枚 枣 一枚
JG06.47@2 七升 酒 七升
JG07.35@1 水三升 水 三升
JG08.14@2 甘澜水一斗 甘澜水 一斗
JG10.31@5 内胶饴一升 胶饴 一升
JG10.44@4 纳蜜二升 蜜 二升
JG10.52@5 以桂枝汤五合解之 桂枝汤 五合
JG10.64@4 热汤二合 热汤 二合
JG10.71@3 香豉七合煮取汁 香豉 七合
JG12A.26@5 蜜半升 蜜 半升
JG12B.5@4 肥大枣十枚 大枣 十枚
JG12B.36@10 芒硝半两 芒硝 半两
JG13.11@3 沸汤五合 沸汤 五合
JG14B.29@2 苦酒一升 苦酒 一升
JG15.48@2 美清酒五升 美清酒 五升
JG16.24@3 马通汁一升 马通汁 一升
JG17A.46@3 小麦一升 小麦 一升
JG17A.56@4 浆水一升半 浆水 一升半
JG17B.29@7 赤石脂末方寸匕 赤石脂 一方寸匕
JG18.19@3 鸡子黄一枚 鸡子黄 一枚
JG21.14@5 酒一升 酒 一升
JG22.43@2 酒一大升 酒 一大升
JG22.52@3 白粉少许 白粉 少许
JG23.4@7 甘草少许 甘草 少许
JG23.18@2 苦酒一升 苦酒 一升
JG23.20@1 大豆二七粒 大豆 二七粒
JG23.22@1 矾石半斤 矾石 半斤
JG23.28@1 马屎一升 马屎 一升
JG23.28@4 牛洞一升 牛洞 一升
JG23.30@1 狗屎一丸 狗屎 一丸
JG23.36@9 桂心二两 桂心 二两
JG23.50@5 酒一大盏 酒 一大盏
JG23.50@9 败蒲席半领 败蒲席 半领
JG24.25@5 生韭汁三升 生韭汁 三升
JG24.42@1 雄鼠屎二七粒 雄鼠屎 二七粒
JG24.78@2 沸汤三升 沸汤 三升
JG24.117@2 一大升 水 一大升
JG24.120@3 姜叶汁一升 姜叶汁 一升
JG25.21@1 人粪汁一升 人粪汁 一升
JG25.21@2 土浆一二升 土浆 一二升
JG25.25@3 冷水一二升 冷水 一二升
"""
_ONE={k:(value,m,x) for k,value,m,x in (row.split() for row in _UNITS.strip().splitlines())}
_QUALIFIERS={
    "SH07A.9@7":dict(preparation="别捣末"),
    "SH07B.6@5":dict(selection="肥者"),
    "JG12B.5@4":dict(selection="肥"),
    "SH08D.23@1":dict(size="大"),
    "SH11B.21@6":dict(preparation="末"),
    "JG17B.29@7":dict(preparation="末"),
    "SH11B.63@16":dict(form="散",destination="汤中"),
    "JG10.52@5":dict(kind="prescription",action="解之"),
    "JG10.71@3":dict(preparation="煮取汁"),
    "JG23.4@7":dict(operation="add"),
    "JG23.50@9":dict(preparation="先剉",route="浴"),
}
# 角色与大小分开。每一味均属本次变例，不用主方的尺寸、剂量代填。
for _k in ("SH05B.60@6","JG17A.32@6","JG21.20@8"):
    _ONE[_k]=("大附子一枚","附子","一枚")
    _QUALIFIERS[_k]=dict(size="大",operation="use",quantity_role="variant")
for _k in ("SH05B.60@7","JG17A.32@7"):
    _ONE[_k]=("干姜三两","干姜","三两")
    _QUALIFIERS[_k]=dict(operation="use",quantity_role="variant")
for _k,_m,_x in (("SH22.38@3","桂","五两"),("SH22.59@3","芍药","六两")):
    _ONE[_k]=(_m+_x,_m,_x)
    _QUALIFIERS[_k]=dict(operation="increase",quantity_role="target")

def _quantity(x):
    if x=="少许":return dict(op="unspecified",expression=x)
    if x=="数合":return dict(op="unspecified",unit="合",dimension="capacity",expression=x)
    if x=="一二升":return dict(op="one_of",values=[1,2],unit="升",dimension="capacity")
    if x=="二七粒":return dict(op="product",factors=[2,7],unit="粒",dimension="count")
    if x=="一斛五斗":
        return dict(op="components",terms=[dict(unit="斛",dimension="capacity",numerator=1,denominator=1),
                                           *measure("五斗")["terms"]])
    if x in ("一杯","半领","一大盏","一大升"):
        return dict(op="components",terms=[dict(unit=x[1:],dimension={
            "一杯":"vessel","半领":"count","一大盏":"vessel","一大升":"capacity"}[x],
            numerator=1,denominator=2 if x=="半领" else 1)])
    value=measure(x)
    require(value,("复合计量单位未识别",x))
    return value


def _item(m,x=None,operation="add",**kw):
    result=dict(material=m,operation=operation,**kw)
    if x is not None:result["quantity"]=_quantity(x)
    return result


_GROUPS={}
for _keys,_op,_names in (
    ("SH05B.9@3 SH06A.6@3 SH22.7@3","boil_first","麻黄 葛根"),
    ("SH06A.11@3","boil_first","葛根 麻黄"),
    ("SH07A.9@3","add_during_preparation","杏仁 芒硝"),
    ("SH11B.51@5","add_during_preparation","胆汁 人尿"),
    ("SH14.9@4","add_during_preparation","枳实 栀子"),
    ("JG04.19@3","boil_first","蜀漆 麻黄"),
    ("JG09.15@3","boil_first","枳实 厚朴"),
    ("JG03.53@6","remove","雄黄 蜀椒"),
    ("JG23.19@1","取材","鸡肝 鸡血")):
    for _k in _keys.split():_GROUPS[_k]=[_item(m,operation=_op) for m in _names.split()]

for _k in ("SH06B.11@1","SH06B.12@1"):
    _GROUPS[_k]=[_item("芍药","一两","increase",quantity_role="increment",distribution="each"),
                 _item("生姜","一两","increase",quantity_role="increment",distribution="each"),
                 _item("人参","三两")]
for _k,_second in (("SH06B.58@3",None),("SH06B.61@3","甘草"),("SH06B.64@3","生姜")):
    _GROUPS[_k]=[_item("栀子",operation="boil_first")]
    if _second:_GROUPS[_k].append(_item(_second,operation="boil_first"))
    _GROUPS[_k].append(_item("煎液","二升半","yield_volume",quantity_role="total"))
for _k,_target in (("JG03.8@8",["知母"]),("JG03.12@8",["滑石","代赭"])):
    _GROUPS[_k]=[_item(m,operation="decoct_separately") for m in _target]
    _GROUPS[_k].append(_item("泉水","二升","water_input",quantity_role="total"))

_GROUPS.update({
    "SH11B.63@2":[_item(m,"十分","dose",distribution="each") for m in ("甘草","枳实","柴胡","芍药")],
    "SH11B.63@14":[_item("水","五升","water_input"),_item("薤白","三升","boil_first")],
    "SH06D.51@3":[_item("水","一升","water_input"),_item("抵当丸","一丸","煮",kind="prescription")],
    "SH13.13@5":[_item("沸汤","数合","和"),_item("理中丸","一丸","和",kind="prescription")],
    "JG03.23@1":[_item("百合","一升","浸渍",duration="一宿"),_item("水","一斗","water_input")],
    "SH06D.25@3":[_item("蜀漆",operation="boil_first"),_item("煎液","二升","煎减",quantity_role="decrement")],
    "JG10.48@11":[_item("煎液","三升二合","decoction_yield",quantity_role="total",subsequent="服之")],
    "JG23.18@1":[_item("猪脂",operation="member",size_comparison="如鸡子大")],
    "JG23.10@15":[_item("三物备急丸",operation="dose",size_comparison="大豆许",kind="prescription",
                         quantity=dict(op="one_of",choices=[measure("三丸"),measure("四丸")]))],
})

# 先煮取量与后投量不能合并为一项。同一药位的处理液亦不能变成本味的主列用量。
for _key,_value,_after in (
    ("SH11B.63@15","三升","去滓"),("SH11B.63@17","一升半","分温再服"),
    ("SH06D.51@4","七合","服之"),("JG03.8@9","一升","去滓"),("JG03.12@9","一升","去滓")):
    _GROUPS[_key]=[_item("煎液",_value,"yield_volume",quantity_role="total",subsequent=_after)]
_PROCESS={
    "JG05.29@13":("川乌","蜜","二升","liquid_input"),
    "JG05.29@14":("川乌","煎液","一升","yield_volume"),
    "JG07.26@8":("泽漆","东流水","五斗","liquid_input"),
    "JG07.26@9":("泽漆","煎液","一斗五升","yield_volume"),
    "JG12A.25@6":("半夏","水","一升","liquid_input"),
    "JG12A.25@7":("半夏","煎液","半升","yield_volume"),
}
_SUB={
    "SH13.20@8":("猪胆","羊胆"),"SH22.67@4":("猪胆","羊胆"),
    "JG14B.29@12":("苦酒","美酒醯"),
    "JG21.35@16":("当归","芎䓖"),"JG21.35@18":("生姜","干姜"),
}
# 下面三项各有独立的合量分项。各方实参另在原分项，合量绝不平分。
_MIX={
    "SH05B.30@11":("prior",("桂枝汤","三合"),("麻黄汤","三合"),"六合"),
    "SH05B.35@12":("prior",("桂枝汤","二分"),("麻黄汤","一分"),"二升"),
    "SH05B.43@11":("prior",("越婢汤",None),("桂枝汤",None),"一升"),
    "SH05B.43@12":("current",("桂枝","二分"),("越婢汤","一分"),None),
}
# 底本“二十九”不校成“二十丸”。未给单位的终量仍待校。
_GROUPS.update({
    "SH12A.17@15":[_item("乌梅丸",operation="increase",kind="prescription",quantity_role="target",
                       quantity=dict(op="unspecified",expression="二十九",unit=None))],
    "SH13.13@16":[_item("理中汤","一升","dose",kind="prescription",preparation="温")],
    "JG24.27@2":[_item("大豆浓煮汁",operation="dose",quantity=dict(op="unspecified",expression="数升",unit="升"))],
    "JG24.31@3":[_item("豆豉绞汁",operation="dose",quantity=dict(op="unspecified",expression="数升",unit="升"))],
    "JG21.35@7":[_item("饴糖",operation="add_later",stage="汤成")],
    "JG21.35@14":[_item("阿胶",operation="add_later",stage="汤成")],
})
_KEYS=set(_ONE)|set(_GROUPS)|set(_PROCESS)|set(_SUB)|set(_MIX)


def _parts(k,it,f):
    from copy import deepcopy
    a=f["args"]
    if k in _ONE:
        value,m,x=_ONE[k]
        require(it["object"]==value,("受药或所列量已变",k,value))
        data=dict(_QUALIFIERS.get(k,{}))
        data.setdefault("operation",f["relation"])
        parts=[_item(m,x,**data)]
    elif k in _PROCESS:
        original,m,x,op=_PROCESS[k]
        require(a["material"]==original and f["predicate"]=="ingredient",("附属处理的主味",k))
        parts=[_item(m,x,op,bearer=original,position=a["position"],preparation=a["preparation"])]
    elif k in _SUB:
        base,new=_SUB[k]
        parts=[_item(new,operation="substitute",replaces=base)]
        if k=="JG14B.29@12":parts[0]["version"]="variant"
    elif k in _MIX:
        version,u,v,total=_MIX[k]
        parts=[_item(name,x,"combine",kind="prescription",version=version,
                     quantity_role=("share" if x.endswith("分") else "volume") if x else "unstated")
               for name,x in (u,v)]
        if total:
            require(it["object"]==total,k)
            parts.append(_item(it["subject"],total,"combine",kind="prescription",version=version,
                               quantity_role="combined_dose" if k=="SH05B.43@11" else "total"))
    else:
        parts=deepcopy(_GROUPS[k])
    for part in parts:
        part["prescription"]=a.get("prescription",it["subject"])
        if k in ("SH06B.11@1","SH06B.12@1"):part["base_prescription"]="桂枝汤"
        if k=="JG03.53@6":part["base_prescription"]="升麻鳖甲汤"
        if k in ("SH11B.63@14","SH11B.63@15","SH11B.63@16","SH11B.63@17"):
            part["step"]=int(k.split("@")[1])-13
        if k in ("SH07B.11@2","SH07B.15@3","SH22.45@3"):part["operation"]="浸渍"
        if k=="SH11B.63@16":part["operation"]="add_during_preparation"
    return parts


def components(loc,it,f):
    k=it["id"]
    if k not in _KEYS:return f
    a=f["args"]
    require("components" not in a and loc["text"][it["start"]:it["end"]]==it["quote"],k)
    parts=_parts(k,it,f)
    a["components"]=parts
    if len(parts)==1 and k not in _PROCESS:
        a["material"]=parts[0]["material"]
        if "quantity" in parts[0]:a["quantity"]=parts[0]["quantity"]
        if k=="JG23.4@7":a["extent"]="少许"
    # 原有各味共量、合量、版本及运算照存。单味主列的修治用液不得顶替它的药量。
    return f


def verify(g,research):
    """检查主列、症候与原时序，按实际来源回读已启用的后件。引文与异文不自行启用。"""
    from global_math import freeze
    from global_program import norm,phase
    p=g["program"]
    cites=g["citations"]
    def read(k):
        return g["parameters"].get(k,{}).get("selected",g["formulae"][cites[k]["formula"]])
    def args(k):return read(k)["args"]
    def parts(k):return args(k)["components"]
    def amount(k):return args(k)["quantity"]
    def primary(k):
        return [j for j in cites[k].get("laws",()) if p["laws"][j][2] in ("direct","record","existence")
                and p["laws"][j][3].get(k,0)&4]
    items={i["id"]:i for loc in research["locations"] if loc["batch"][:2] in ("SH","JG","BC")
           for i in loc["items"] if i["id"] in _KEYS}
    require(set(items)==_KEYS,"药量来源缺失")
    for k,it in items.items():
        f=read(k)
        a=f["args"]
        rows=a.get("components")
        require(rows and rows==_parts(k,it,f),("受物与剂量不符",k))
        require(k not in g["parameters"],("新增异读须核所指",k))
        if k in _PROCESS:
            require(a["material"]==_PROCESS[k][0] and "quantity" not in a and
                    rows[0]["position"]==a["position"],("主列与处理液混并",k))
        elif len(rows)==1:
            require(a["material"]==rows[0]["material"] and a.get("quantity")==rows[0].get("quantity"),
                    ("单味与合写不一致",k))
        else:require("material" not in a,("多味误作一味",k))
        shape=freeze(rows)
        t=phase(f["time"])
        op=f["predicate"]
        if op=="ingredient":
            expected=("ingredient",a["prescription"],a["position"],a["material"],a.get("role","member"),
                      freeze(a.get("quantity")),freeze(a.get("prepared")),a.get("preparation"),
                      f["relation"],f["object"][1],a.get("harvest"),("components",shape))
        elif op=="prescribed":
            expected=(f["strength"],"prescribe",norm(f["object"][1]),("components",shape),t)
        else:expected=(f["strength"],op,f["relation"],norm(f["subject"][1]),f.get("recipe"),shape,t)
        ids=primary(k)
        use=cites[k]["use"]
        require(bool(ids)==(use in ("rule","cited_recipe")),("合写或引述启用范围",k,use))
        for j in ids:
            law=p["laws"][j]
            require(law[1]>0 and freeze(p["atoms"][law[1]])==expected,("合写后件丢药或错量",k))
    # 各方版本、份额与合服量分别给出。数量相等的两方仍须能取得不同方名。
    for k,indices in (("SH05B.30@11",(9,10)),("SH05B.35@12",(10,11)),
                      ("SH05B.43@11",(9,10)),("SH05B.43@12",(13,14))):
        for part,j in zip(parts(k),indices):
            other=k.split("@")[0]+"@"+str(j)
            a=args(other)
            require(a["component"]==part["material"] and a["version"]==part["version"] and
                    a.get("quantity")==part.get("quantity") and not primary(other),("合方版本及份额",k,j))
    require([x["quantity"] for x in parts("SH05B.30@11")]==[measure("三合")]*2+[measure("六合")]
            and [p["material"] for p in parts("SH05B.30@11")[:2]]==["桂枝汤","麻黄汤"],"各半汤")
    require(all("quantity" not in part for part in parts("SH05B.43@11")[:2]) and
            [part["quantity"] for part in parts("SH05B.43@12")]==[measure("二分"),measure("一分")],
            "本云分量未明，不把今方二比一倒填")
    # 以同书其他位置核新加汤的加量与主列总量。题名分量不是成方分量。
    for part,change,total in zip(parts("SH06B.11@1"),(2,3,4),(5,15,10)):
        m=args("SH22.30@"+str(change))
        root=args("SH06B.13@"+str(total))
        require(part["material"]==m["material"]==root["material"] and
                part["operation"]==m["operation"] and part["quantity"]==m["quantity"] and
                root["quantity"]==measure("三两" if change==4 else "四两"),"新加汤分配与主列")
    require(parts("SH06B.11@1")==parts("SH06B.12@1") and
            read("SH06B.11@1")["when"]==["and","发汗后","身痛","沉迟"],"新加汤条件")
    require([p["material"] for p in parts("JG03.53@6")]==[args("JG03.53@"+str(j))["material"]
            for j in (7,8)] and all(x["operation"]=="remove" for x in parts("JG03.53@6")),"去两味")
    for k,m,inc,total in (("SH22.38","桂","二两","五两"),("SH22.59","芍药","三两","六两")):
        a,b=args(k+"@2"),parts(k+"@3")[0]
        require(a["material"]==b["material"]==m and a["quantity_role"]=="increment"
                and b["quantity_role"]=="target" and a["quantity"]==measure(inc)
                and b["quantity"]==measure(total),("增量和总量",k))
    for k in ("SH05B.60","JG17A.32"):
        require([args(k+"@"+str(i))["material"] for i in (6,7)]==["附子","干姜"] and
                [amount(k+"@"+str(i)) for i in (6,7)]==[measure("一枚"),measure("三两")] and
                all(read(k+"@"+str(i))["when"]==["and","强人"] for i in (6,7)),("强人变例",k))
    for k,term in (("SH11B.63@14","泄利下重"),("JG23.4@7","四体壅"),("JG10.48@11","加生姜"),
                   ("JG12B.36@10","渴"),("JG21.35@16","无当归"),("JG21.35@18","无生姜")):
        require(read(k)["when"]==["and",term],("加减条件",k))
    require([part["quantity"] for part in parts("SH11B.63@14")]==[measure("五升"),measure("三升")]
            and [amount(f"SH11B.63@{i}") for i in (15,16,17)]==
            [measure("三升"),measure("三方寸匕"),measure("一升半")],"四逆散水、薤白、取量与纳散")
    require(amount("JG10.48@11")==measure("三升二合") and
            args("JG23.4@7")["material"]=="甘草" and amount("JG23.4@7")["op"]=="unspecified",
            "煎取两分量、少许未定")
    for k in ("SH06C.33@12","SH11B.55@14","JG10.48@7"):
        require(args(k)["quantity_role"]=="target",("合前、足前及成量不可作另加量",k))
    require(args("BC079.4@20")["paired_material"]=="麻黄" and args("BC079.4@20")["part"]=="叶"
            and read("BC079.4@20")["when"]==["and","覆麻黄"] and
            args("BC090.6@16")["amount"]==dict(dimension="mass",unit="斤",numerator=5,denominator=1)
            and args("BC000.12@4")["reference_choices"]==["initial","previous"],"本草受药、部位及未明参照")
    return True
