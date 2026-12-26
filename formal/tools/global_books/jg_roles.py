"""《金匮要略》及本草的主体。仅以保留原文全部其余条件为前提接到本次临床观察。"""
from collections import defaultdict
from global_books.jg import _BEARERS
from global_ledger import require

# 只有同次正面表现作前件。脉、按诊、发病经过等额外要求仍须另给。
_CURRENT={
 "下利清谷":"17B.10@1,2 17B.38@1",
 "上气":"07.6@1,2 07.7@1,2,3",
 "咳逆上气":"07.16@1",
 "腹满":"10.3@1,2,3 10.4@1,2 10.10@1 10.26@1,2",
 "胁下偏痛":"10.32@1,2,3",
 "腹痛":"10.40@6",
 "下利":"10.67@1,2,3 17B.2@1,2,3,4 17B.3@1,2 17B.5@3 17B.7@1 17B.9@1 17B.11@5,6,7,8,9 17B.18@1,2 17B.19@1,2,3,4 17B.20@1,2,3",
 "心下坚":"14B.40@4",
 "心下悸":"16.17@1",
 "痈肿":"18.3@1,2,3",
 "转筋":"19.5@4",
}
BIND={"JG"+loc+"@"+j:term for term,groups in _CURRENT.items()
      for group in groups.split() for loc,positions in [group.split("@")] for j in positions.split(",")}

_GROUPS=[
    ("nonclinical","升麻 干姜 大承气汤","目录、题头、药性与方文回指，不能认作病人已服或当前体征。"),
    ("nonclinical","猪肉 羊肝 鹿肉 兔肉 生葱 姜 葵","饮食对象。食用、合食与食后后果均另有限定，食物名不等于已摄入。"),
    ("context","青色 黑色 赤色 黄色","第1.3条论面部气色，另分鼻头。不可套用舌、眼、痰色、木耳或兽禽的颜色。"),
    ("context","紧 浮 迟 缓 沉 弱 滑 弦 大 芤 微 数 涩 动 趺阳浮 少阴",
     "寸口、趺阳、少阴及其他脉位按条分列，脉象组合与派生释义均保留。同一浮字不能充当任意脉浮或浮肿。"),
    ("context","男子 女子 妇人 瘦人 妊妇 妊娠 酒客 呕家 冒家 亡血者",
     "性别、体貌、既往倾向或妊娠状态约束患者范围，不从单次症状概括为家，妊妇亦有食禁后果语境。"),
    ("context","病 风湿相搏 风湿 疟母 温疟 脱气 阳虚 中寒 寒疝 宿食 留饮 支饮 悬饮 风水 黄汗 热利 金疮 热入血室",
     "篇内病名、分类、体质或病机。黄汗有病名与汗色之分，风水与状如风水也分开。不能将分类覆盖所有同名所见。"),
    ("context","寒 食 极寒 热 血 卫气不行 上焦 虚 气盛 亡津液 实 心气不足 寒虚相搏",
     "须区分病因、病位、伤及对象与脉象解释。寒热未必是当前恶寒或发热；血不能化作下血。"),
    ("context","舌黄 善噫 胁下痛 形肿 恶风 手足逆冷 下利后 衄 下血 发汗 腹中痛 烦 少腹如扇 厥 谵语",
     "前后病程、引文承接、动作或局部证据仍须对齐。仅有同名所见不能跨发作填入。"),
    ("context","下利清谷 上气 咳逆上气 腹满 胁下偏痛 腹痛 下利 心下坚 心下悸 痈肿 转筋",
     "同名词另有例证、前件组成项及省略上文。只按逐项列出的当前主体接合。"),
]
_REASONS={
    "舌黄":"还要区分此前未下和本次下后的黄自去。",
    "善噫":"三焦竭问答限定上焦受中焦气未和。",
    "胁下痛":"留饮痛引缺盆，咳嗽时的转变有异文。",
    "形肿":"水去呕止后的拟加麻黄另有遂痹而不内的例外。",
    "恶风":"风气相击段才解释为虚，不能独取恶风遍判。",
    "手足逆冷":"承寒气不足至营卫不利的病机链。",
    "下利后":"已过的阶段不等于当前下利。",
    "衄":"有未止与已止、春夏与秋冬两组时点。",
    "下血":"须绑定同次便与血两事件的先后，不与本草下血动作合一。",
    "发汗":"第17.3条已发生的处置史，不是当前汗出或处置建议。",
    "腹中痛":"第19.5条问有虫者之脉，不能由普通腹中痛推出蛔虫。",
    "烦":"蛔厥时烦有复作、须臾复止和食后分支。",
    "少腹如扇":"限妊娠六七月所举病程。",
    "厥":"第21.2条产妇郁冒的解释链。",
    "谵语":"第21.7条食则谵语、至夜即愈，按产后经过比较。",
}
_LIMITS={
    "下利清谷":"保留清谷限定，不从任一下利推出。",
    "上气":"限上气原词，面浮肿或喘躁另查。",
    "咳逆上气":"完整表现，单有咳不足。",
    "腹满":"同次腹满。按诊、是否减轻、发热日数按分项核对。",
    "胁下偏痛":"偏痛限定不能由泛称胁痛替代。",
    "腹痛":"只接完整寒疝判断前件，不反推脉弦紧。",
    "下利":"仅当前下利。下利后的诊测不是当前下利。脉证与其他限定另查。",
    "心下坚":"枳术汤仍须大如盘、边如旋盘。",
    "心下悸":"第16.13条限心下悸，不自动合为所有心悸。",
    "痈肿":"手掩同一肿处的局部热与不热须明证。",
    "转筋":"限转筋入腹分支，不能反推臂脚直、脉微弦。",
}


def generate(research,read,overrides):
    groups=[]
    labels={term:(kind,basis) for kind,terms,basis in _GROUPS for term in terms.split()}
    by_term=defaultdict(list)
    bearer={}
    for loc in research["locations"]:
        code=loc["batch"][:2]
        if code not in ("BC","JG"):continue
        for it in loc["items"]:
            k=it["id"]
            f=read(k)
            term=f["subject"][1]
            a=f["args"]
            if code=="JG" and (k in _BEARERS or loc["key"] in _BEARERS):
                if "observation_bearer" in a or "observation_bearers" in a:
                    bearer[k]=a.get("observation_bearer",a.get("observation_bearers"))
            if code=="BC" and not (term in ("升麻","干姜") and it["layer"]=="目录"):
                continue
            if term not in labels or f["frame"]=="recipe":continue
            if k in BIND:
                require(BIND[k]==term and it["layer"]=="正文" and not f["time"],k)
                continue
            by_term[code,term].append(k)
    for (code,term),keys in by_term.items():
        kind,basis=labels[term]
        groups.append(dict(book=code,term=term,items=keys,kind=kind,basis=_REASONS.get(term,basis)))
    return dict(bindings=BIND.copy(),bounds=_LIMITS.copy(),remaining=groups,bearers=bearer,
                scope="明确同次观察仅替换前件中的主体。其余条件、例外、时间及语气不变；其余组含相邻设例与异文，均不作同义事实。")


def verify(research,read,overrides,data):
    require(generate(research,read,overrides)==data,"金匮观察角色")
    subjects={i["id"]:(l,i) for l in research["locations"] if l["book"] in ("金匮要略","神农本草经")
              for i in l["items"]}
    seen=set()
    for x in data["remaining"]:
        for k in x["items"]:
            require(k not in BIND and read(k)["subject"][1]==x["term"] and k not in seen,k)
            seen.add(k)
    for k,t in BIND.items():
        l,i=subjects[k]
        f=read(k)
        require(t==f["subject"][1] and t==i["subject"] and l["text"][i["start"]:i["end"]]==i["quote"]
                and f["mode"] in ("陈述","禁","宜","可") and t in _LIMITS,k)
    require(data["bearers"]["JG24.48@2"]=="牛" and
            data["bearers"]["JG24.64@1"]=={"黑头":"白羊","食脑":["food","白羊的脑"]} and
            data["bearers"]["JG25.19@1"]=="木耳","食物观察主体")
    require(read("JG17B.10@1")["mode"]=="禁" and
            read("JG10.26@2")["when"]==["or","不减","减不足言"] and
            read("JG18.3@3")["when"]==["and","掩局部不热"],"观察条件")
