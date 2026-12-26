"""词项的有类型分解。分量限于当前术语出现的角色。切出部位与程度不授权同义替换。"""
import re
from collections import Counter
from global_ledger import require
from global_books.sh import measure,number

# 通用关系模式的参数签名。动词用作槽位的限定，不给每个药效创建新谓词。
RELATION_ROLES={
    "attribution":("bearer","attribute","性质 属性 特征 特点 特性 形态 状态 常态 所禀 禀受 性 所恶"),
    "causal":("effect","factor","解释 依据 理由 成因 所因 病机 病因 伤因 原因 诱因 后果所由"),
    "refers":("expression","denotation","指 归指 所指 释名 义 名称 所称 定义 直指 回指 另称 即 为"),
    "scope":("judgment","restriction","范围 适用 限于 局限 限度 边界 所主 作用范围 条件 前提 所需 所据 禁限"),
    "requires":("consequent","requirement","必要条件 须有 需 必需 必用 所必需 不足条件"),
    "state_change":("initial","final","反应 趋向 发作 甚则 久则 转见 变 生 转 则 变为 后见 后果 形成"),
    "movement":("origin","destination","方向 运行 途径 始于 始位 从 应位 起于 终止于 所达 结 走 先入 入 流向 出于"),
    "part":("whole","component","具有 所含 所生 所在 组成 所具 含有 所列 所分"),
    "action":("actor","operation","动作 方法 取用 所用 取舍 用途 作用 能 施 行为 诊法 处置 要求 所失 应用 所治"),
    "association":("first","second","合 藏 通 相合 对应 相应 关系 相配 相通 分属 取象 相似 相同点 比较 区别"),
    "text":("source","topic","提问 询 请求 说明 记载 引自 贡献 自评 误解 批评 观点 主张 论述 叙述 表述 所言 问及"),
    "extent":("quantity","comparison","程度 比例 多少 轻重 次数 量度 数 数量 总数 计数 计时 计量"),
    "possibility":("subject","possible","能力 可能作用 可 期望 所欲 可能 预测"),
}
BY_RELATION={rel:(kind,r1,r2) for kind,(r1,r2,words) in RELATION_ROLES.items()for rel in words.split()}
FALLBACK={"property","type_relation","anatomical_relation","course_relation","material_relation","textual_relation",
          "intervention_relation","sign_feature","temporal_relation","episode_relation","prescription_relation",
          "causal_relation","procedure_step","material_attribute","measurement"}
ORGANS={"心","肝","脾","肺","肾","胃","胆","三焦","膀胱","心包","小肠","大肠"}
CHANNELS={"太阳","少阳","阳明","太阴","少阴","厥阴"}
SITE_FEATURE=re.compile(r"^(少腹|小腹|心下|胁下|四肢|手足|头项|咽喉|膈上|胸中|腹中|脐下|脐上|胸胁|腰脊|骨节|背|胸|腹|咽|头|腰|目|鼻|耳|肘|舌|口|齿|足|面)(微|大|甚|反)?(肿|赤|痒|拘急|痛|不痛|胀|满|胀满|重|燥|干|干燥|痞|硬|烦|冷|热|黄|白|寒|青|黑|酸|痹|强|强痛|厥|逆冷|悸|鸣|聋|衄)$")
PULSE=re.compile(r"^(寸口|关上|尺中|趺阳|人迎|气口|脉口|两寸|左尺|右寸|左寸|右尺|左关|右关)?脉(微|甚|反|不)?([浮沉弦滑动数紧涩缓弱结代芤迟细大洪小实长短微虚牢急濡软促散和静疾]{1,5})$")
NUMBER_UNIT=re.compile(r"^(?P<when>每服|每用|每次|每日|日|加至|渐加至)?(?P<approx>约)?(?P<n>[〇零一二两三四五六七八九十百半0-9]+)(?P<unit>钱|分|合|升|两|枚|帖|料|杯|匙|丸|片|寸|尺|刻|日|月|岁|斤|年|人|次|服|剂|味|穴|粒)$")
DIMENSIONS={"钱":"unconverted","分":"unconverted","合":"capacity","升":"capacity","两":"mass","斤":"mass",
    "杯":"vessel","匙":"vessel","寸":"length","尺":"length","刻":"duration","日":"duration","月":"duration",
    "岁":"duration","年":"duration"}
QUALITATIVE={
    "多":("level","high"),"少":("level","low"),"减之":("change","decrease"),"少少加":("change","small_increase"),
    "减服":("change","decrease"),"渐加":("change","gradual_increase"),"临时斟酌":("quantity","discretionary"),
    "轻药重用":("relative","heavy_for_light_drug"),"减半":("factor",[1,2]),"加一倍":("factor",[2,1]),
    "按老小强弱":("conditional_on",["年龄","强弱"]),"不拘分两":("quantity","unspecified"),
    "不拘多少":("quantity","unspecified"),"等分":("ratio","equal"),
}
QREL={"用量","数量","量","原量","剂量","分量","校读量","加量","服次","每服","主列药物项数","服量","列数","味数","列味数","明列味数","数","室数","总数","种数","度数","称重","期限","时长","服期"}


def quantity(term):
    if term in QUALITATIVE:
        op,value=QUALITATIVE[term]
        return dict(op=op,value=value)
    if m:=NUMBER_UNIT.fullmatch(term):
        word=m["n"].replace("两","二")
        unit=m["unit"]
        t=dict(unit=unit,dimension=DIMENSIONS.get(unit,"count"))
        if m["when"]:t["basis"]=m["when"]
        if m["approx"]:t["comparison"]="approx"
        n=number(word)
        if n is not None:t.update(numerator=n,denominator=1)
        elif word=="半":t.update(numerator=1,denominator=2)
        elif len(word)==2 and all(number(c) for c in word):
            t.update(op="one_of",values=[number(c) for c in word])
        else:return None
        return t
    return measure(term)


def components(label):
    if label in ORGANS:return {"type":"organ","organ":label}
    if m:=PULSE.fullmatch(label):
        return dict(type="pulse",site=m[1],qualifier=m[2],qualities=list(m[3]))
    if m:=SITE_FEATURE.fullmatch(label):
        return dict(type="local_feature",site=m[1],degree=m[2],state=m[3])
    if m:=re.fullmatch("(手|足)(太阳|少阳|阳明|太阴|少阴|厥阴)(经|之脉|气绝|脉|温病|暑温|病)?",label):
        return dict(type="channel",limb=m[1],channel=m[2],qualifier=m[3])
    if m:=re.fullmatch("(左|右)(脉|目|手|足|寸|耳|胁|胁下|头|肩|臂|腰|肘)(.+)?",label):
        return dict(type="sided",side=m[1],site=m[2],feature=m[3])
    if m:=re.fullmatch("(先|后|已|曾|复|再)(发汗|下|吐|汗|灸|刺|服|服药|服.+汤)",label):
        return dict(type="event",event=m[2],order=m[1])
    if m:=re.fullmatch("(心|肝|脾|肺|肾|胃|小肠|大肠|胆|膀胱|三焦)(虚|实|气虚|气实|寒|热|病|气绝|气逆|不和|受邪|气衰|气盛|气不足)",label):
        return dict(type="organ_state",organ=m[1],feature=m[2])
    return None


def complete_parameters(op,subject,rel,obj,args,domain):
    if op in FALLBACK:
        schema,left,right=BY_RELATION.get(rel,("relation","source","target"))
        args["arguments"]={left:subject,right:obj,"field":rel,"operator":schema}
    if rel in QREL:
        if "quantity" not in args and "cardinality" not in args:
            vehicle=re.fullmatch("(清酒|水|酒)([一二三四五六七八九十半]+[升斗合])",obj)
            q=quantity(vehicle[2] if vehicle else obj)
            if vehicle:args["liquid"]=vehicle[1]
            if q:args["quantity"]=q
        if (q:=args.get("quantity")) and "unit" in q and "dimension" not in q:
            # 数值未换算，古分可能为长度、日行分或历法刻分，须依关系限定。
            q["dimension"]=DIMENSIONS.get(q["unit"],"count")
            if q["unit"]=="分" and rel in ("距离","长度"):q["dimension"]="length"
    if rel in ("部位","主治","归属","传","传至","表现","病候","结果","治法","脉象","判断","辨证","病机","位置","所取","征候","禁忌"):
        if s:=components(subject):args.setdefault("source_term",s)
        if v:=components(obj):args.setdefault("target_term",v)
    if op in ("appears","diagnosis","assessment","suggests","diagnosed","indicates"):
        args.setdefault("direction","observation_to_judgment")
    if rel in ("先后","时序","次序") and (t:=re.fullmatch(r"先(.+?)后(.+)",obj)):
        args.setdefault("order",dict(op="before",first=t[1],second=t[2],scope="episode"))
    if domain=="source" and rel in ("设问","提问"):
        args.setdefault("target",obj)


def symbols(program):
    """为有独立结构的术语附加分解，位置直接索引对应的原子。"""
    declared={}
    for a,atom in enumerate(program["atoms"]):
        if atom and atom[0] in ("scope","observed","patient_class"):
            code=atom[1]
            if isinstance(code,str) and (term:=components(code)):
                declared[str(a)]=term
    require(len(declared)>0,"术语结构缺失")
    return declared
