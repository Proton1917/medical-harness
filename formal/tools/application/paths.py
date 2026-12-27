"""首题的局部读法。每个标号指一个条件判断，原文及各书的分项号另可反查。"""
from functools import lru_cache
from .diagram import atom, require
from .records import CLASSES, PHASES, REVIEWS, DOSES, PULSE

# 原始陈述与本条推论分开。排列只供二元决策图共享后段。
START = """汗出 自汗 大汗 汗大出 口渴 渴甚 口渴甚 微渴 身热 发热 头痛 头项强痛
脉浮 脉缓 脉紧 恶寒 恶风 恶风寒 微恶风寒 脉动数 两寸独大 尺肤热 咳 午后热甚
太阳病 太阳中风 阳浮 阴弱 啬啬恶寒 淅淅恶风 翕翕发热 鼻鸣 干呕 欲救邪风
酒客病 三日 已发汗 已吐 已温针 下后 仍不解 气上冲 拟再行桂枝汤 脉浮紧
伤寒 脉浮滑 太阳头痛 太阴头痛 太阴病 温病 太阴温病 手太阴 初起
风温 温热 温疫 冬温 温毒 暑温 湿温 温疟 秋燥 但热
但咳 身不甚热 脉浮洪 舌黄 面赤 恶热 脉浮弦而细 脉沉 形似伤寒 身痛 纯热不兼湿 脉芤甚
右脉洪大而数 左脉小于右 手太阴暑温 汗不止 烦渴 喘 脉洪大有力
衄 胸膈闷 项肿 咽痛 咽喉干燥 项背强𠘧𠘧 反汗出 脉浮大而芤 脉散大 微喘""".split()
AFTER = """已服仲景桂枝汤 已服吴氏桂枝汤 已服吴氏白虎汤 初服 服后汗出 病差
原属第四条例内 原属太阴温病 原见恶风寒 恶寒解 余病不解 余证悉减 病退 不知""".split()
SEVEN = "脉浮洪 舌黄 渴甚 大汗 面赤 恶热".split()
ENTERS = "风温 温热 温疫 冬温".split()
EXCEPT = "温毒 暑温 湿温 温疟".split()
YINQIAO = ("W104.15", "W104.17", "W104.18", "W104.19,20", "W104.21")
VERSIONS = {
    "SH195": ("SH", 195, "桂枝汤"), "WB100": ("WB", 100, "桂枝汤"),
    "WB103": ("WB", 103, "银翘散"), "WB111": ("WB", 111, "桑菊饮"),
    "WB117": ("WB", 117, "白虎汤"), "SH751": ("SH", 751, "白虎汤"),
}
OPTIONS = {
    "身热作发热": "本诊身热可作为发热的依据，单向试读",
    "汗出作自汗": "把未分原因的汗出升级为自汗，强读试验",
    "反读第一条": "三项表现齐备可立太阳病，试加逆向",
    "形似只取明给": "撤去吴氏第二十二条自注四候到形似伤寒的合取解释",
    "微恶风寒作恶风寒": "第三条的程度词可向第四条传入",
    "恶风寒含恶寒": "限同一时点的单向蕴含",
    "独大亦须不缓不紧": "第三条或字只分动数与两寸独大",
    "初起兼限银翘": "第四条初起兼管两支",
    "始病不接本诊": "只保留始病位置的叙述，撤去它与本次初起位置的同指",
    "第七注不承本条": "撤去第七条六项所见与同条自注的对应",
    "第七注脱离太阴": "试将第七条的自注解读移至病类未定处",
    "第七注须全证": "只有本条病类和六候全具才使用各项注文",
    "渴甚不接渴": "撤去同人同次同一口渴所指的程度传递",
    "辛温通禁": "第二十五条的辛温禁令一并施于第四条初起兼寒例",
    "可汗作本次许可": "试把第五十一条的可与温病禁汗对齐为同一最终行动",
    "回指含停续": "吴氏桂枝汤的服法回指包括原方初服汗出病差停服与不汗更服",
}


@lru_cache(None)
def documents():
    from semantics import positions, load_items
    codes = ["SH", "WB"]
    src = positions(codes)
    data = load_items(src, codes, 88, 1369)
    return {(b, n): (k, data[k]) for (b, n), (k, _) in src.items() if k in data}


def source_refs(anchors):
    """S193.5 和 W114.1 指本地行内的已存分项，禁止按方名字面跨条取用。"""
    items = {}
    for field in anchors.split():
        line, indices = field[1:].split(".")
        book = {"S": "SH", "W": "WB"}[field[0]]
        number = int(line)
        k, rows = documents()[book, number]
        for i in indices.split(","):
            r = rows[int(i)-1]
            items[f"{k}@{i}"] = dict(book=book, line=number, **r)
    return items


def domain_kind(term):
    if term in CLASSES:
        return "病类"
    if term in PHASES:
        return "时相"
    if term in DOSES:
        return "实服"
    if term in REVIEWS:
        return "复察"
    if term in PULSE or term == "尺肤热":
        return "切"
    if term in ("欲救邪风", "拟再行桂枝汤"):
        return "治法"
    return "四诊"


class Reading:
    def __init__(self, phase, options, school):
        self.inputs = START if phase == "初诊" else AFTER
        self.rules, self.refs, self.plans, self.links = {}, {}, {}, []
        self.school, self.options = school, set(options)

    def put(self, k, kind, title, refs, *bodies, note=""):
        require(k not in self.inputs and k not in self.rules and not k.startswith("!"), k)
        clauses = [b.split() for b in bodies]
        for clause in clauses:
            require(len(set(clause)) == len(clause), f"重复前件 {k}")
            for s in clause:
                require(atom(s) in self.inputs or atom(s) in self.rules, f"{k} 未声明 {s}")
        sources = source_refs(refs)
        self.refs.update(sources)
        self.rules[k] = dict(kind=kind, title=title, sources=list(sources), any=clauses, note=note)

    def imply(self, x, y, refs, reason):
        self.links.append((x, y))
        self.put(f"link{len(self.links)}", "约束", x + "推出" + y, refs, "!" + x, y, note=reason)

    def plan(self, k, title, given, banned, refs="", note=""):
        self.plans[k] = dict(title=title, positive=given, blocks=banned.split())
        guard = " ".join([given] + ["!" + s for s in banned.split()])
        self.put(k, "决定", title, refs, guard, note=note)

    def common(self):
        for term, ref in [("自汗", "W95.1"), ("大汗", "W114.1"), ("汗大出", "W209.3")]:
            self.imply(term, "汗出", ref, "只取同次出汗的上位表现，不决定自发或程度")
        if "渴甚不接渴" not in self.options:
            for term, ref in (("渴甚", "W114.1"), ("口渴甚", "W209.3"), ("微渴", "W108.1")):
                self.imply(term, "口渴", ref, "限同一所指的口渴，不能反取程度")
        for switch, x, y, ref in (
            ("身热作发热", "身热", "发热", "W95.1 S198.1"),
            ("汗出作自汗", "汗出", "自汗", "W95.1 S198.1"),
            ("微恶风寒作恶风寒", "微恶风寒", "恶风寒", "W95.1 W97.1"),
            ("恶风寒含恶寒", "恶风寒", "恶寒", "W97.1,2"),
        ):
            if switch in self.options:
                self.imply(x, y, ref, OPTIONS[switch])

    def zhong(self):
        p = self.put
        inv = ["脉浮 头项强痛 恶寒"] if "反读第一条" in self.options else []
        p("Zty", "病类", "仲景太阳病前提", "S171.1,2,3", "太阳病", *inv,
          note="正读列举表现。只有试加逆向才按三项合取反推")
        p("Z1", "表现", "条中所述脉浮、头项强痛、恶寒", "S171.1,2,3", "Zty",
          note="保留为条文所述，未据命名补写三项观察")
        p("Z2", "辨证", "太阳中风", "S173.1", "Zty 发热 汗出 恶风 脉缓")
        if inv:
            p("Zread", "约束", "反读须与本诊病类相容", "S171.1,2,3", "!Zty", "太阳病")
        p("Znamed", "约束", "命名与本诊太阳中风同指", "S173.1", "!Z2", "太阳中风")
        p("Zwind", "病类", "第十二条太阳中风前提", "S173.1 S193.1", "太阳中风", "Z2",
          note="同诊、同一命名对象，参见原律53744")
        p("Z12", "方证", "桂枝汤〔12〕", "S193.5", "Zwind 阳浮 阴弱 啬啬恶寒 淅淅恶风 翕翕发热 鼻鸣 干呕",
          note="保留程度，不把所述阳浮阴弱当作已独立切得")
        p("Z13", "方证", "桂枝汤〔13〕", "S198.1", "Zty 头痛 发热 汗出 恶风")
        p("Z14", "近方", "桂枝加葛根汤", "S200.1", "Zty 项背强𠘧𠘧 反汗出 恶风",
          note="不可由一般头痛与汗出补足项背、反字和时相")
        p("Z95", "病机", "营弱卫强", "S479.1", "Zty 发热 汗出")
        p("Z95G", "方证", "救邪风宜桂枝汤", "S479.2", "Z95 欲救邪风",
          note="保留同条上句的具体前件，非凭任意同名病机推方")
        p("Z15", "许可", "下后气上冲可与桂枝汤", "S205.1", "Zty 下后 气上冲")
        p("Z15n", "禁令", "下后不上冲不得与", "S205.3", "Zty 下后 !气上冲")
        p("Zbad", "辨证", "坏病", "S207.1", *(f"Zty 三日 {x} 仍不解" for x in ("已发汗", "已吐", "下后", "已温针")))
        p("Z16", "禁令", "坏病或脉浮紧发热无汗不可与桂枝", "S207.2,7", "Zbad", "脉浮紧 发热 !汗出",
          note="同段的桂枝按所指桂枝汤读，保留名实核对")
        p("Z17", "禁令", "酒客病不可与桂枝汤", "S209.1", "酒客病")
        p("Zagain", "禁令", "汗后或下后不可更行桂枝汤", "S369.1 S697.1",
          "已发汗 拟再行桂枝汤", "下后 拟再行桂枝汤", note="限所说的更行。初次施用须另证")
        p("Z51", "指征", "脉浮，病在表，可发汗", "S339.1,2", "脉浮",
          note="一般指征和最终许可另作比较")
        p("Z83", "禁令", "咽喉干燥不可发汗", "S454.1", "咽喉干燥")
        p("ZG", "候选", "仲景桂枝汤", "S195.1", "Z12", "Z13", "Z15", "Z95G")
        p("Zmethod", "治法", "所引桂枝解肌", "S207.6", "ZG",
          note="只解释这一候选的功用，不能倒填汗法许可或已实施")
        self.plan("SH195", "仲景桂枝汤", "ZG", "Z15n Z16 Z17 Zagain", "S195.1 S196.14,16",
                  "以〔12〕方作本篇同名候选。实际煎服及禁食另核")
        p("Z176", "方证", "仲景白虎汤", "S749.3", "伤寒 脉浮滑", note="不以〔176〕的争议性里寒读法倒推本条")
        self.plan("SH751", "仲景白虎汤", "Z176", "", "S751.1",
                  "只查本条，未对齐吴氏第九条的制本与适用域")

    def wu(self):
        p = self.put
        p("W3pulse", "脉象", "第三条的两种脉候", "W95.1 W96.1,2,10",
          "!脉缓 !脉紧 脉动数",
          "!脉缓 !脉紧 两寸独大" if "独大亦须不缓不紧" in self.options else "两寸独大")
        p("W3", "辨证", "太阴病在所列条件下名温病", "W95.1,2",
          "太阴病 W3pulse 尺肤热 头痛 微恶风寒 身热 自汗 咳 午后热甚",
          note="从句末而咳。口渴与不渴均容许。未把第三条列证当作温病必要条件")
        p("W3diff", "鉴别", "吴注以不缓辨非太阳中风", "W96.1", "太阴病 !脉缓",
          note="吴氏鉴别语，不在仲景名下强写否定")
        p("W3diff2", "鉴别", "吴注以不紧辨非太阳伤寒", "W96.2", "太阴病 !脉紧")
        p("WheadS", "病机", "吴注太阳头痛，风寒循经至头项", "W96.14", "太阳头痛 头痛",
          note="须有太阳头痛的归属，单靠项强不能倒推循经路径")
        p("WheadT", "病机", "吴注太阴头痛，天气郁、春气在头、火炎上", "W96.15,16,17",
          "太阴头痛 头痛", "W3", note="仅把第三条的本候与紧接自注同指")
        shape = [] if "形似只取明给" in self.options else ["头痛 身痛 发热 恶寒"]
        p("W22like", "鉴别", "第二十二条所说形似伤寒", "W210.9,10,11", "形似伤寒", *shape,
          note="就本次同见的四候读自注的谓，不产生仲景伤寒判断")
        p("W22", "方证", "第二十二条正文的暑温、手太阴、白虎汤", "W209.1,2,3 W211.1",
          "W22like 右脉洪大而数 左脉小于右 口渴甚 面赤 汗大出",
          note="先核正文。纯热不兼湿与芤甚另审，左右比较不能只读右脉")
        p("W22except", "除外", "纯热不兼湿不得混入暑", "W210.7,8", "纯热不兼湿")
        p("W22name", "辨证", "已核归例的暑温、手太阴", "W209.1,2 W210.7,8", "W22 !W22except")
        p("W22cause", "病机", "暑病口渴，火烁津液", "W210.35", "W22name 口渴甚")
        p("W22goal", "治法", "白虎法退烦暑", "W210.40,41", "W22name")
        p("W22add", "变方", "脉芤甚另指白虎加人参汤", "W209.4 W211.1", "W22name 脉芤甚",
          note="另方列出，未据此认作原方原量")
        p("Wsummer", "病类", "本诊手太阴暑温", "W209.1,2 W225.1", "手太阴暑温", "W22name")
        p("Wclass", "病类", "明列的温病类属", "W88.1,2,3,4,5,6,7,8,9",
          "温病", "太阴温病", "Wsummer", "W3", *ENTERS, *EXCEPT, "秋燥")
        p("W2", "病位", "始病上焦、手太阴", "W92.1,2", "Wclass 初起",
          note="不由始病位置推出后诊未变")
        p("Wroute", "病机", "吴注温病由口鼻而入、自上而下", "W93.22,23,25", "W2")
        onset = [] if "始病不接本诊" in self.options else ["W2"]
        p("Wsite", "病位", "本次手太阴依据", "W92.2 W95.1", "手太阴", *onset, "太阴温病",
          "Wsummer", "W3", note="第三条的太阴病限本段，未和仲景太阴通用")
        p("Wty", "病类", "本次太阴温病", "W92.2 W95.1 W114.1", "太阴温病", "Wsite Wclass",
          note="位置与病类须指同一次病。此步是应用释义，非旧表编号自动等同")
        for k, value, ref in [("Wclass", "温病", "W88.1,2,3,4,5,6,7,8,9"), ("Wsite", "手太阴", "W92.2"),
                              ("Wty", "太阴温病", "W95.1"), ("Wsummer", "暑温", "W209.1,2")]:
            p(k + "Id", "约束", "同诊同指的" + value, ref, "!" + k, value)
        p("W4in", "病类", "第四条明列之一", "W97.1,2", *ENTERS)
        p("W4out", "除外", "第四条不在此例", "W97.4,5,6,7", *EXCEPT,
          note="例外只关闭本条，不构成禁令。未列秋燥不自动纳入")
        p("W4scope", "适用域", "手太阴、在例且明排四项", "W97.1,2,4,5,6,7",
          "Wsite W4in !W4out")
        p("W4G", "方证", "初起恶风寒，桂枝汤", "W97.1", "W4scope 初起 恶风寒")
        p("W4Y", "方证", "但热不恶寒而渴，银翘散", "W97.2,3",
          "W4scope 但热 !恶寒 口渴" + (" 初起" if "初起兼限银翘" in self.options else ""))
        p("W4permit", "许可", "第四条按语所说原可用", "W98.11,12", "Wclass 初起 恶风寒",
          note="原表35987的较宽许可单列，不能替本条主方补齐范围")
        p("W4cause", "病机", "温自内发，风寒外搏，内热外寒", "W98.22", "Wclass 恶风寒",
          note="吴氏本段解释，非独立观测或王履的唯一解释")
        p("W4method", "治法", "第四条兼寒支辛温解肌", "W98.22,23 W1360.76,77 W1368.2,6",
          "W4G W4cause", note="同段前后语共指，并守第四条全前件")
        p("W4goal", "目的", "微汗而寒热皆解", "W98.24", "W4method",
          note="只记录期待，不断已得汗或应强发汗")
        p("W4cool", "治法", "辛凉平剂", "W97.3 W98.27", "W4Y")
        p("W25", "禁令", "第二十五条自注的辛温通禁", "W224.9,10,13",
          "Wclass !暑温 !湿温", note="保留原条件，再单查是否涵盖第四条兼寒这一行动")
        p("W25same", "审查", "适用于第四条桂枝汤的辛温禁", "W224.9 W1360.76,77 W1368.2,6",
          "W25" if "辛温通禁" in self.options else "W25 !W4method",
          note="仅比较第四条本次行动，不撤其他辛温禁令")
        p("Wnosweat", "禁令", "吴氏禁强发汗", "W105.1 W156.1 W224.8,12,13",
          "Wclass", "Wty", "Wclass !暑温 !湿温",
          note="分别保留原律36068、36400及37047的条件。第三支的暑湿限制不改写前两支")
        self.plan("WB100", "吴氏桂枝汤", "W4G", "W25same", "W100.1 W101.1",
                  "主方指向本条五味，另审兼寒与禁辛温是否同一行动")
        for j, items in enumerate(YINQIAO, 1):
            refs = source_refs(items)
            terms, = {tuple(r["conditions"]) for r in refs.values()}
            p("WY" + str(j), "加减", "、".join(r["relation"] + r["object"] for r in refs.values()),
              items, "W4Y " + " ".join(terms))
        p("WYedit", "审查", "银翘散主列须另核加减", "W104.15,17,18,19,20,21",
          *(f"WY{i}" for i in range(1, 6)), note="只查本次五组。另有二三日及再不解等后续要求")
        p("WYbase", "审查", "只据本次五组条件能否保持原列", "W103.1", "W4Y !WYedit")
        self.plan("WB103", "银翘散本条方及条件加减", "W4Y", "", "W103.1 W104.15,16,17,18,19,20,21",
                  "返回含加减条件的原方文，未据此断定固定药列或合用次序")
        p("W6", "方证", "轻剂桑菊饮", "W108.1", "Wsite 风温 但咳 身不甚热 微渴")
        self.plan("WB111", "桑菊饮", "W6", "", "W111.1")
        p("W7", "方证", "太阴温病六候，白虎汤", "W114.1", "Wty " + " ".join(SEVEN))
        for i, (word, label) in enumerate(zip(SEVEN, ("邪在肺经气分", "热深", "津伤", "热逼津液",
                                                    "火炎上", "邪欲出未遂")), 1):
            if "第七注不承本条" in self.options:
                base = []
            elif "第七注须全证" in self.options:
                base = ["W7"]
            else:
                base = [word if "第七注脱离太阴" in self.options else "Wty " + word]
            p("W7m" + str(i), "病机", word + "所释的" + label, "W115." + str(i), *base,
              note="第七条所见和同条自注逐项对应，撤去对应时只停止该条解释路径")
        p("W7method", "治法", "辛凉重剂，退热与保津", "W114.1 W115.8,9", "W7")
        p("W8", "近方", "白虎加人参汤", "W120.1,4 W123.1,2,3", "Wty 脉浮大而芤 汗大出 微喘",
          "Wty 脉散大 汗大出 微喘", note="鼻孔扇限甚者，脉浮洪不直接供给两支脉候")
        p("W8extra", "近方", "白虎加人参汤急用倍人参", "W120.3,4", "Wty 脉散大 汗大出 微喘")
        p("W26", "方证", "手太阴暑温汗不止等另据白虎汤", "W225.1",
          "手太阴暑温 汗不止 烦渴 喘 脉洪大有力", "W22name 汗不止 烦渴 喘 脉洪大有力",
          note="已发汗与未发汗均列，不将不知当成未发汗")
        for i, sign in enumerate(("脉浮弦而细", "脉沉", "!口渴", "!汗出"), 2):
            p("W9n" + str(i), "禁令", "第九条禁白虎汤，" + sign.replace("!", "无"),
              "W124." + str(i), "Wty " + sign, "W22name " + sign)
        p("WBH", "候选", "吴氏白虎汤方名", "W114.1 W209.3 W225.1", "W7", "W22", "W26")
        p("WBHref", "制本", "可直连第七条方文", "W114.1 W211.1", "W7", "W22",
          note="第二十六条单独支持方名，不据同名补出制本")
        p("W22review", "审查", "仅据第二十二条选原方受阻", "W209.4 W210.7,8",
          "W22 !W7 W22except", "W22 !W7 W22add",
          note="此处只撤第二十二条作为原方的独立依据，另有第七条则分别记录，不能推出禁用一切白虎法")
        self.plan("WB117", "吴氏白虎汤", "WBHref", "W9n2 W9n3 W9n4 W9n5 W22review", "W117.1 W118.1,2")

    def after(self):
        p = self.put
        # 观察限同一剂次，不要求本次必已服过任一方。实服方式未知也可补全。
        for i, name in enumerate(AFTER[:3]):
            for j, other in enumerate(AFTER[:i]):
                p(f"ordered{i}{j}", "约束", "同一次实服不能有两种指定制本", "",
                  "!" + name, "!" + other, note="限本题一次单方给药，不排除其他服次实际合方")
        if self.school != "WB":
            p("Zstop", "方后", "一服汗出病差", "S196.14,15", "已服仲景桂枝汤 初服 服后汗出 病差")
            p("Zmore", "方后", "初服不汗", "S196.16", "已服仲景桂枝汤 初服 !服后汗出")
            self.plan("stopZ", "仲景桂枝汤停后服", "Zstop", "", "S196.14")
            self.plan("moreZ", "仲景桂枝汤依前法更服", "Zmore", "", "S196.16")
        if self.school != "SH":
            p("W5before", "适用域", "原第四条例内诸温，恶风寒，已服本方", "W106.1 W107.1",
              "原属太阴温病 原属第四条例内 原见恶风寒 已服吴氏桂枝汤",
              note="服前病类必须在原病史中核过，不能只要求处方已开")
            p("W5cold", "病机", "恶寒已解，全无风寒，只余温病", "W107.2", "W5before 恶寒解")
            p("W5ban", "禁令", "禁辛温", "W107.3", "W5cold")
            p("W5cool", "治法", "改从辛凉", "W107.4", "W5cold")
            p("W5Y", "方证", "余病不解，银翘散", "W106.1", "W5cold 余病不解")
            p("W5less", "方后", "余证悉减，减银翘散之制", "W106.2 W107.5", "W5cold 余证悉减")
            p("W5name", "候选", "银翘散方名", "W106.1,2 W107.5", "W5Y", "W5less")
            self.plan("nextY", "据第五条转银翘散，未触发减制", "W5Y", "W5less", "W103.1 W106.1",
                      "另一分支未明排时不把原制作为共同方案")
            self.plan("lessY", "减银翘散之制，减量未定", "W5less", "", "W107.5")
            if "回指含停续" in self.options:
                p("WrefStop", "方后", "试引一服汗出病差", "W101.1 S196.14", "已服吴氏桂枝汤 初服 服后汗出 病差")
                p("WrefMore", "方后", "试引初服不汗", "W101.1 S196.16", "已服吴氏桂枝汤 初服 !服后汗出")
                self.plan("stopW", "试引停后服", "WrefStop", "")
                self.plan("moreW", "试引更服吴氏桂枝汤", "WrefMore", "W5ban")
            p("W7ret", "方后", "病退", "W118.1", "已服吴氏白虎汤 病退")
            p("W7none", "方后", "明记不知", "W118.2", "已服吴氏白虎汤 不知",
              note="限本方服后明记未见效的读法，不能用未记反应代替")
            self.plan("lessB", "白虎汤减后服，幅度未定", "W7ret", "W7none")
            self.plan("moreB", "白虎汤再作服", "W7none", "W7ret")
            p("W7conflict", "审查", "同次减后服与再作服条件并见", "W118.1,2", "W7ret W7none",
              note="分列原报告，审查暂不同时接受两个决定")

    def finish(self, phase):
        p = self.put
        if phase == "初诊":
            self.common()
            if self.school != "WB":
                self.zhong()
            if self.school != "SH":
                self.wu()
            if self.school == "joint":
                p("sameG", "共同名称", "两书同诊均有桂枝汤主方依据", "S193.5 S198.1 W97.1",
                  "Z12 W4G", "Z13 W4G", note="只合方名，仍需核制本")
                p("sameHeat", "审查", "脉浮可汗和禁发汗位于同一决定", "S339.2 W98.4 W156.1 W224.8",
                  "Z51 Wnosweat", note="启用许可强读时列为最终行动的冲突")
            if "可汗作本次许可" in self.options and self.school != "WB":
                p("localSweat", "约束", "最终许可不能与同次咽干禁令同立", "S339.2 S454.1",
                  "!Z51", "!Z83")
                if self.school == "joint":
                    p("jointSweat", "约束", "最终许可不能与吴氏同次禁令同立", "S339.2 W156.1",
                      "!sameHeat")
        else:
            self.after()
        # 按方名提问须先在每份完整解释里取并，不能由各制本的共同性拼成。
        names = {}
        for k in self.plans:
            n = VERSIONS[k][2] if k in VERSIONS else ("银翘散" if k in {"nextY", "lessY"} else k)
            names.setdefault(n, []).append(k)
        for n, ids in names.items():
            p("name_" + n, "决定投影", n, "", *ids)
        p("noAction", "缺口", "本题没有通过所列审查的决定", "",
          " ".join("!" + k for k in self.plans), note="只在指定问题和行动目录中量化")
        return dict(inputs=self.inputs, rules=self.rules, sources=self.refs, plans=self.plans,
                    links=[list(pair) for pair in self.links])


@lru_cache(64)
def build(phase="初诊", options=(), school="joint"):
    require(phase in ("初诊", "复察") and school in ("joint", "SH", "WB"), "时相或学派错误")
    require(set(options) <= OPTIONS.keys(), "不支持的读法")
    require(sum(k.startswith("第七注") for k in options) <= 1, "不能同时启用多种第七注读法")
    return Reading(phase, options, school).finish(phase)
