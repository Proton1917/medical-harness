"""核对五种回归清单。共同引文和明列的数学依赖用两类边表示。"""
from collections import defaultdict, Counter
from itertools import combinations
from pathlib import Path
import re

from register import PKG, DEPS, public_names
from outline import ROOT

# 批号标识已存在的研究问题，后两栏给出本次可转用的部分及不得省略的前提。
TRANSFERS = {
    "X01": ("见肝病、预见传脾与先实脾的方向", "实脾气有气的限定，实不自动作补。四季、脾旺、不受邪须并给。"),
    "X02": ("病程内见肝病与脾尚未受此病共存", "不把一脏未受此病扩至全身无病，预见不推出实际传变。"),
    "X03": ("只在先热后中满这一支用热归病", "不能把热代入一切以病为先件的条文。反序不产生禁令。"),
    "X04": ("同名湿温的局部比较与温病九类的有向类属", "把九类全归入难经温病及并列即互斥均另试。第四条例外不推出禁令。"),
    "X05": ("同一病程从冬至次春，保留两种结果用词", "冬季与人须分别对齐，不能默认两结果同义或把后书例外施于前书。"),
    "X06": ("痉兼项强归湿，另核初起湿痉须兼风", "归属不能自动解释成唯一病因。"),
    "X07": ("按本题十进长度口径逐段求和及逐息换算", "周行数相同不足以确定运行者同指。"),
    "X08": ("方内职责与三品分属两种关系", "同一上品在不同方次可分别作君和使。"),
    "X09": ("仅在大黄原称、四两和酒洗三项对读", "不据同味同量推成同方证或方药安全。"),
    "X10": ("五苓散五味按多重集比较", "等量须另定两、分折铢。猪苓利水道不转为利小便。"),
    "X11": ("淋家同指且确已发汗才比较便血", "禁汗不保证未发汗，不能把邻条症候当作已完成的归类。"),
    "X12": ("按初起范围分别检验桂枝汤和银翘散", "同方名或同为五味不抹去恶寒与时点。"),
    "X13": ("少阴分支同症、前项及不差逐项对照", "首项日限不外推，未记恢复不作不差。"),
    "X14": ("产后三病名及两份郁冒前件单向比较", "转引未列寒多不等于无寒，结果不反推病因。"),
    "X15": ("容量每合二十四格及同起点长度", "分数读法、起点和分项范围必须明定。括注与正文分列。"),
    "X16": ("校读后热病、汗不出、呕、下血同见的第五禁刺", "原引汗大出与校读不共用。禁刺不推出禁药。"),
    "X17": ("岁支与司天对应仅限所核岁表", "己亥与巳亥不能全书替换，丁巳区分两读。"),
    "X18": ("按起病处对齐七路前三段日数", "肾起夏时校读不改胃起末候，夜半后不等于夜半。"),
    "X19": ("按血与气两分量逐经对读三表", "辨认词序不蕴含三篇必须给出相同常数。"),
    "X20": ("十枣汤三味及两项校读量分开比较", "同主列不合并次日条件。已下病未除与未下不能同给。"),
}

# 各题只是一个带背景的判断。多题可共享冲突根源，同题也可有多条致冲突路径。
CAUSES = {
    "SH08A.stage SH08A.questions": ("病程与时点", "把初恶寒与已止合成同一病程的同一时点，或把问句作止后事实。"),
    "JG01A.far X01.fixed": ("回指", "保留前段一般要求，同时把肝实不用远指至实脾。采用近指调补助益。"),
    "X01.transfer": ("动作扩大", "无条件转用实脾气，再把实脾作补脾，遇三项齐全的勿补例外。"),
    "SW03.winter X05.spring WB00B.branches": ("同冬同病程", "无例外读法同时要求冬伤和藏精，涉及两个结果词时另需有向桥接。"),
    "SW62.time": ("时点互斥", "同刻并见且两者相斥。分时仍有见证。"),
    "SW74C.time": ("例外范围", "把客主之胜也纳入必复。"),
    "LS01.order": ("先后", "把不同次序的结果归到同一个互斥状态。"),
    "LS15.solar": ("量制", "把两次观测当作同分制等增量。"),
    "LS19.marks": ("计数范围", "依所列两种承接仍不能合五十九。足八及前后发际二另核。"),
    "LS25.priority": ("先后", "同一对事件既要求严格先后又要求同时。"),
    "LS30.length": ("传本异量", "同起点及换算下三丈三尺多一尺，采用三丈二尺的异文。"),
    "LS37.blood": ("同一事件", "两组条件落在同次操作上，同时要求射与不射。"),
    "LS56.taste": ("规范相容", "肺病与肺色白同给且宜禁相斥。"),
    "LS74.cycles": ("计数范围", "在整周之外再要求没有逐舍余分。"),
    "LS78.amounts X19.conflict": ("常数唯一", "同经强制同值。两表和三表的分歧范围分别核算。"),
    "NJ42.volume": ("精确加总", "同一单位和同读下分项多八分之一合，原数与校数并存。"),
    "NJ53.explicitLimit NJ53.reinjury": ("计数对象", "传递次数、到访位置和每次独立受伤三者被混用。"),
    "NJ75.realization": ("目的与实现", "底本阻止读法及应当平木均须在同刻兑现。"),
    "SH03.double": ("例外范围", "不死扩至两感，另要求有两感病者。"),
    "SH04.soft": ("异读并启", "同次柔痓把两种相反恶寒读法同时当真。"),
    "SH06A.joint JG10.actual": ("预期与实况", "将法当或预期强作已发生结果，与原列反例相撞。"),
    "SH08E.yellow": ("限定扩大", "扩展汗出范围并使发黄与不发黄同例成立。"),
    "SH11B.powder": ("层次转用", "把散服许可跨文层传递给不当散服的分支。"),
    "SH22.quantities": ("同名同量", "对重列方的不同明列量强制同值，另查继承和候选两开关。"),
    "WB01D.damp": ("病因传递", "从成因兼湿推出当前咳候也必兼湿。"),
    "WB02H.sinking": ("时点与成因", "药伤内陷与本虚的条件分别对照同次中阳不虚。"),
    "WB03A.preparation": ("制品同值", "生地与干地黄强并且一名一性味。"),
    "X06.causes": ("病因排他", "初起痉兼项强、归湿推出湿因，另令湿因排斥风因。"),
    "X15.annotation": ("括注分数", "同一大半既满足乘式又取括注末值。采用注家分数，保留原括注。"),
}
CAUSES = {key: value for keys, value in CAUSES.items() for key in keys.split()}


def require(ok, reason):
    if not ok:
        raise ValueError("全局对账失败　" + str(reason))


def references(f):
    return sorted(set(f["table_sources"]) | {q["key"] for q in f["evidence"]})


def incidence(research):
    """按同处、同题、明列校读分别取交集，不把共用一行认作推理依赖。"""
    findings = {f["id"]: f for g in research["studies"] for f in g["findings"]}
    rows = {p["key"]: p for p in research["locations"]}
    groups = defaultdict(dict)
    def add(cat, key, refs=(), readings=(), locations=()):
        refs = sorted(refs)
        groups[cat][key] = dict(questions=refs,
            locations=sorted(set(locations).union(*(references(findings[x]) for x in refs))),
            readings=sorted(set(readings).union(*(findings[x]["reading_cases"] for x in refs))))
    for name, f in findings.items():
        if f["status"] == "前提矛盾":
            add("premises", name, [name])
            groups["premises"][name].update(cause=CAUSES[name][0], decision=CAUSES[name][1])
    for c in research["contrasts"]["pairs"]:
        left, right = c["negative"], c["other"]
        add("opposites", left + "/" + right, locations=[left.split("@")[0], right.split("@")[0]])
    for v in research["readings"]:
        if v["decision"] == "未决":
            add("open", v["id"], readings=[v["id"]], locations=v["keys"])
    for v in research["arithmetic"]:
        add("numbers", v["reading"], [v["reading"], *v["originals"]])
    for name in sorted(TRANSFERS):
        refs = [k for k in findings if k.startswith(name + ".")]
        add("joint", name, refs)
        entry = groups["joint"][name]
        entry.update(prerequisites=sorted(DEPS[name]), transfer=TRANSFERS[name][0],
                     boundary=TRANSFERS[name][1])
        require(DEPS[name] <= {rows[k]["batch"] for k in entry["locations"]}, name)
    require(set(groups["premises"]) == CAUSES.keys(), "旧题分歧未核清")
    require([len(groups[key]) for key in ("premises","opposites","open","numbers","joint")] ==
            [36,29,15,13,20], "五组旧清单")
    edges = []
    for x,y in combinations(groups, 2):
        for k,p in groups[x].items():
            for j,q in groups[y].items():
                links = {field: sorted(set(p[field]).intersection(q[field]))
                         for field in ("questions","locations","readings")}
                if any(links.values()):
                    edges.append(dict(left=k, right=j, lists=[x,y], **links))
    return dict(lists=dict(groups), intersections=edges)


def source_index():
    """保留定理原声明中的隐显变量、类型、量词和方向，不从中文问题猜测。"""
    paths = [p for p in sorted(PKG.rglob("*.lean")) if ".lake" not in p.relative_to(PKG).parts]
    names = public_names(paths)
    text = {}
    result = {}
    for k,(p,no) in names.items():
        if p not in text:
            text[p] = p.read_text(encoding="utf-8").splitlines()
        rows = text[p]
        statement = []
        for line in rows[no-1:]:
            if statement and re.match(r"^(?:theorem|lemma|def|end |namespace )",line):
                break
            # let 绑定也可含 :=，只取最外层证明分隔符；位置仍回指完整声明。
            clean = line.split("--",1)[0].rstrip()
            m = re.search(r"\s:=\s*(?:by\b|$|(?!(?:[^(]*\)))(?:fun |⟨|rfl|Iff\.))",clean)
            if m and not re.match(r"^\s*let\b", clean):
                statement.append(clean[:m.start()])
                break
            statement.append(clean)
        result[k] = dict(file=str(p.relative_to(ROOT)), line=no,
                         signature="\n".join(statement).strip())
    return result


def question_ledger(research, proofs):
    out = {}
    sources={loc["key"]:loc for loc in research["locations"]}
    for g in research["studies"]:
        for f in g["findings"]:
            require(f["proofs"] and all(n in proofs for n in f["proofs"]),f["id"])
            # 不猜重复短引到底指哪次。保留所有命中与交叠参数，不把相交当作等同。
            positions=[]
            for cite in f["evidence"]:
                line=sources[cite["key"]]
                quote=cite["quote"]
                offsets=[]
                start=line["text"].find(quote)
                while start>=0:
                    end=start+len(quote)
                    offsets.append([start,end,[x["id"] for x in line["items"]
                                                if x["start"]<end and x["end"]>start]])
                    start=line["text"].find(quote,start+1)
                require(offsets,(f["id"],cite["key"]))
                positions.append(offsets)
            out[f["id"]] = dict(locations=references(f), readings=f["reading_cases"],
                 evidence_hits=positions, premise_source="research.studies",quantification="theorem_signatures",
                 theorem_signatures=f["proofs"], status=f["status"],
                 direction={"已证明":"premises_imply_target", "已反驳":"countermodel",
                            "前提不足":"models_both_ways", "前提矛盾":"premises_imply_false",
                            "验证未完成":"unverified"}[f["status"]])
    require(len(out) == 1040 and sum(n.startswith("X") for n in out) == 48, "原题范围")
    return out
