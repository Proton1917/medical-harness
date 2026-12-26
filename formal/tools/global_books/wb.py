"""《温病条辨》分项及研究表。病例条件、引用和作者自己的论断分别回查。"""
from collections import defaultdict
from itertools import product
from . import wb_limits
import re


LEAN = "MedicalHarness.Global.Books.WB."
REF = {"设问", "设例", "语境", "推测", "异文", "待考"}
TERMS = set("名称 称为 得名 命名 分类 归类 分型 归例 归属 归于 俗称 俗名 别名 古名 别称 病名 混称 类目 分目 释名 专指 今名 定义依据 统称".split())
LISTED = set("组成 入方 加味 加药 去药 减味 加减 佐药 君药 使药 臣药 配伍 药物 辅料 代药 代用 代替 加入 重加 换药 组成数".split())
LITERATURE = set("著作 著书 记载 编排 引述 立意 意图 原设 著述 收录 所本 补述 署名 篇名 篇次 参见 参阅 编法 凡例 写法 据 出典 出处 来源 参考 引据 标题 方见 方义见 方义参见 方法见 方文参见 方论见 参看 详见 引证 见载 备录 校勘 读法 校释 校改 校勘条件 疑误 疑脱 所收 体例 著书缘由 题名 编排理由 省略原因 主旨".split())
# 论域仅用于组织原有关系。落在同一栏不产生词义等价。
DOMAINS = {
    "数量": "用量 数量 服次 频次 频率 频度 数理 计数 次数 药味数 味数 用数 比例 分量 配比 制成量 计数口径 组成数 主列药物项数 自述味数 丸重 丸大小 长度 宽度 剂量 费用 合计 卷数 生数 成数 常用量",
    "时间": "时序 次序 先于 顺序 时限 时长 间距 时点 时令 物候 花期 服期 观察期 历时 周期 年龄 月建 服用时点 用药次序 先治 再治 传变次序",
    "器官部位": "部位 脉位 主掌 主司 位于 位置 病位 可能病位 所在 所属脏 主经 常见部位 腑 脏象 入经 归经 所藏 经络 收藏部位 主治部位",
    "方剂": "所用方 基方 方题 用方 选方 择方 基础方 改用 方类 方源 方名 本方 化裁 方剂 方义 剂型 前列方 剂别 出方 定方 立方",
    "制法": "制法 服法 复服 初服 再服 取服 送服 每服 煎液 煮取 煎取 用水 复煎 先煮 复熬 复纳 再煮 后纳 炮制 煎法 分锅 煎服 丸衣 包封 搅拌 调敷 另研极细末",
    "药材": "药物举例 性味 药性 气味 功效 主治 药力 功效数 产地 偏性 所述主治",
    "治则": "治法 用法 处理 处置 用药 必需 忌 治则 补法 治疗 调法 治 选药 刺 调量 禁忌 停用 停止 止服 忌口 误治 取治 主治法 预防 治要 治学 诊法 先决条件 必要性",
    "病因": "病因 病机 所因 诱因 致病 成因 病因举例 兼气 所伤 外因 内因 或因 归因 可能病因 病因背景",
    "传变": "传变 传经 传至 传入 传于 传染 循行 病程 变化 走向 路径 复发 转化 预后 变证 风险 损伤",
    "症候": "表现 脉象 征候 兼证 兼症 病候 证候 征象 诊断 诊据 辨证 辨为 舌象 面色 兼证组合 寒热 渴否 痛否范围 常脉 表征 轻重",
    "实例": "医案 经历 就诊 临证 事件 见闻 随访 既往 既往用药 既往处理 治验 观察 亲历",
}
DOMAIN = {r: d for d, rels in DOMAINS.items() for r in rels.split()}
DOMAIN.update(dict.fromkeys(TERMS, "类属"))
DOMAIN.update(dict.fromkeys(LISTED - {"组成数"}, "方剂"))
DOMAIN.update(dict.fromkeys(LITERATURE, "文献"))
PENDING = {
    "WBA.395.a": "正文不痛与注文头痛、身痛的对象、部位和时点不能据此对齐",
    "WBA.409.a": "三十五项另见醋、蜜，自述三十六味，未能确定计数办法",
}
ROLES = {"设问": "仅作待验目标", "设例": "仅在所设实例内", "推测": "保留可能性",
         "语境": "只作定位或语境", "异文": "限所引读法，另案切换", "待考": "候选并列"}
LIMIT = {
    "WB01B.9@1": "与第九条同一诊次的脉浮洪、浮弦而细、脉沉关系需界定取脉部位",
    "WB01B.19@2": "未明言浮弦而细能否兼浮洪，需同一取脉口径",
    "WB01B.19@3": "浮、沉互斥须同一部位和诊次",
    "WB01D.17@2": "伤寒总论能否覆盖兼风自汗分支需另立范围前提",
    "WB04A.3@22": "大较的适用范围须结合上文与卷六禁例",
    "WB06C.6@11": "暑门禁汗与暑温香薷发之的适用范围不能仅凭门类对齐",
    "WB02H.4@3": "中阳本虚或药伤时与判断内陷时的中阳状态未获独立记录",
    "WB01D.32@4": "暑病所兼湿与当前咳候所兼湿没有必然传递依据",
}
SPECIAL = {
    "WB01A.12@1": "初起只直限桂枝汤支，恶风寒不能省去",
    "WB01A.12@2": "银翘散支须但热、不恶寒且渴，初起兼限另试",
    "WB00B.21@11": "原引汗大出并呕、下血，与校读分开",
    "WB00B.21@12": "第五项按汗不出并呕、下血，九项总禁不另造无条件禁令",
    "WB00B.21@24": "九项合称，逐支取前提，不扩至全部热病",
    "WB01D.12@1": "同段明列暑病、湿温不忌辛温，不从总名向所有下类传递",
    "WB01D.17@2": "与伤风对举，兼风自汗另见卷六",
    "WB04A.3@22": "承上文寒邪相搏而汗不能自出的大较",
    "WB06C.6@48": "寒门承上，兼风和自汗并需",
    "WB03E.24@9": "新搏而根不固所否定的是必需，未禁用，未给重服条件",
    "WB03E.24@24": "久居胁下恐成悬饮所否定的是必需，未禁用，未给重服条件",
}
SPECIAL.update(dict.fromkeys(("WB01D.17@8", "WB01D.17@9"), "暑温、湿温另论，汗解与发汗分开"))


def classify(loc, item):
    mode, rel, speaker, layer = (item[k] for k in ("mode", "relation", "speaker", "layer"))
    guard = item["conditions"] or item["exceptions"] or item["time"]
    attributed = layer == "引文" or speaker != "吴瑭"
    domain = DOMAIN.get(rel)
    subj = item["subject"]
    if item["id"]=="WB03B.16@11":
        domain="症候"
    if item["id"] in ("WB03A.8@4","WB03A.18@2"):
        # 与本书“肝藏血”同用一般关系。精是所藏之物，不是部位。
        domain="其他"
    if not domain and mode == "设例":
        domain = "实例"
    if not domain and rel in ("结果", "预期", "后果", "可能结果", "多见", "危害") and layer in ("正文", "注文", "引文"):
        domain = "传变"
    if not domain and rel in ("功能", "作用", "性质", "目的", "原因", "解释", "评价", "比较"):
        if subj.endswith(("汤", "散", "丸", "丹", "膏", "饮", "方", "煎")):
            domain = "方剂"
        elif subj in ("心", "肝", "脾", "肺", "肾", "胃", "胞络", "三焦"):
            domain = "器官部位"
        elif subj in ("面赤", "发热", "恶寒", "身热", "汗出", "舌黄", "脉浮洪", "大汗"):
            domain = "症候"
        elif layer == "注文" and rel in ("功能", "作用") and "方" not in subj and loc["line"] >= 98:
            domain = "药材" if any(t in subj for t in ("参", "姜", "杏仁", "芍", "草", "附子", "芩", "药", "桂", "黄", "枣", "地黄", "茯苓", "麦冬", "石膏", "知母", "栀", "半夏", "五味子")) else None
    if not domain:
        if layer in ("目录", "序跋", "校语"):
            domain = "文献"
        elif layer == "方文":
            domain = "方剂"
        elif mode in ("宜", "禁", "可"):
            domain = "治则"
        else:
            domain = "其他"
    if mode in REF:
        kind = mode
    elif rel in LITERATURE or layer == "目录":
        kind = "记载"
    elif attributed:
        kind = "观点"
    elif rel in TERMS and rel not in ("归属", "归于", "分类", "归类", "类目", "归例") and not guard:
        kind = "定义"
    elif guard or mode in ("宜", "禁", "可"):
        kind = "规则"
    elif rel in LISTED or layer == "方文" and domain in ("制法", "数量"):
        kind = "组成"
    elif layer == "序跋" or domain == "实例":
        kind = "事实"
    elif rel in ("评价", "解释", "比拟", "判断", "批评", "意图", "目的", "类比", "自评", "主张"):
        kind = "观点"
    else:
        kind = "关系"
    role = ROLES.get(mode, {"宜": "建议", "可": "许可或可能", "禁": "禁止", "否定": "明确否定"}.get(mode, "陈述"))
    source = f"{layer}（{speaker}）"
    if attributed and layer != "校语":
        source += "仅归所署来源"
    scope = f"{source}，{role}限于{item['subject']}"
    if guard:
        scope += "及本项所列限定"
    if item["id"] in SPECIAL:
        scope += "。" + SPECIAL[item["id"]]
    unresolved = [PENDING[k] for k in loc["readings"] if k in PENDING]
    limit = "。".join(unresolved) or LIMIT.get(item["id"], "")
    if not limit and mode not in REF:
        if any("或" in a for a in item["conditions"] + item["exceptions"]):
            limit = "复合限定内的或字范围保留原读，未分配到每一个分支"
        elif any(t in item["object"] for t in ("十有", "多见", "大半", "过半", "十中", "十居")):
            limit = "频度或比例的适用总体和分母未定"
        elif subj in ("此证", "此方", "本条", "上证", "此法", "前方", "前法", "余药"):
            limit = "指代须结合上下文，不能把各处相同代词当成同一对象"
        elif item["time"] and any(t in item["time"] for t in ("前", "后", "继", "复", "先", "初")):
            limit = "先后限定已保留，具体对应哪次发作或施治仍须事件证据"
        elif rel in ("用量", "剂量") and any(t in item["object"] for t in ("少许", "适量", "酌", "不拘", "未定", "未明")):
            limit = "原文未确定唯一数值，不能据此作定量合计"
    if item["id"] in ("WB03E.24@9", "WB03E.24@24"):
        limit = "不能从必要性的否定推出是否可用及何时重服"
    if item["id"].startswith("WB01D.17@") and item["id"].endswith(("@15","@8","@9")):
        limit = "暑与暑门、香薷发之与禁汗所指的范围不能仅凭词形对齐"
    return dict(kind=kind, domain=domain, scope=scope, limit=wb_limits.refine_limit(item,limit))


def require(ok, where):
    if not ok:
        raise ValueError(f"《温病条辨》原句、分项或模型不符，{where}")


def index(research):
    rows, items, batches = {}, {}, {}
    for loc in research["locations"]:
        if loc["book"] != "温病条辨":
            continue
        n, batch = loc["line"], loc["batch"]
        require(n not in rows and batch.startswith("WB"), loc["key"])
        rows[n] = loc
        info = batches.setdefault(batch, dict(lines=[], items=0, references=0, limits=0,
                                               studies=[], paths=0, formulas=0))
        info["lines"].append(n)
        for seq, it in enumerate(loc["items"], 1):
            key, start, end = it["id"], it["start"], it["end"]
            require(key == f"{loc['key']}@{seq}" and key not in items and
                    0 <= start < end <= len(loc["text"]) and
                    loc["text"][start:end] == it["quote"], key)
            items[key] = it
            c = classify(loc, it)
            ref = it["mode"] in REF
            require((it["test"]["full"] == "仅供回查") == ref and
                    (c["kind"] == it["mode"] if ref else c["kind"] not in REF) and
                    not set(it["conditions"]).intersection(it["exceptions"]), key)
            info["items"] += 1
            info["references"] += ref
            info["limits"] += bool(c["limit"])
    require((len(rows), len(items), len(batches)) == (1458, 13187, 44), "版本 3 范围")
    cases = {r["id"]: r for r in research["readings"] if r["id"].startswith("WB")}
    require(len(cases) == 185 and {k for k, x in cases.items() if x["decision"] != "采用"} == set(PENDING),
            "校读案")
    locs = {loc["key"]: loc for loc in rows.values()}
    for k, case in cases.items():
        require(all(k in locs[key]["readings"] for key in case["keys"]), k)
        anchor = locs[case["keys"][0]]
        for hit in case["anchor_hits"]:
            a, b = hit["start"], hit["end"]
            require(anchor["text"][a:b] == case["anchor"] and hit["items"] == [
                x["id"] for x in anchor["items"] if x["start"] < b and a < x["end"]], k)
    return rows, items, batches


def inspect_data(data, fid, rows, info):
    """逐行重放旧 WBCore 路径，选项不合取。药名、列项和后文分开。"""
    if isinstance(data, list):
        for x in data:
            inspect_data(x, fid, rows, info)
    elif isinstance(data, dict):
        if "omit_one" in data:
            needs, options = data["requires"], data["options"]
            require(rows[data["line"]]["items"] and needs and options and
                    len(set(needs)) == len(needs) and len(set(options)) == len(options) and
                    options == data["full"] and data["omit_one"] == [
                        dict(omitted=t, remaining_answers=[]) for t in needs], fid)
            info["paths"] += 1
        elif "heading_line" in data:
            require(data["title"] in rows[data["heading_line"]]["text"] and
                    data["listed_count"] == len(data["entries"]), fid)
            for entry in data["entries"]:
                require(entry["wording"] in rows[entry["line"]]["text"] and
                        all(v["denominator"] > 0 for v in entry["parts"]), fid)
            info["formulas"] += 1
        else:
            for x in data.values():
                inspect_data(x, fid, rows, info)


def taxonomy(rows, findings, scope):
    data = findings["WB01A.scope"]["data"]
    names, fourth = rows[88]["items"], rows[97]["items"]
    incl, excl = [x["object"] for x in fourth[:2]], [x["object"] for x in fourth[3:]]
    require(len(scope) == len(names) == len(data["kinds"]) == 9 and
            incl == ["桂枝汤", "银翘散"] and excl == ["温毒", "暑温", "湿温", "温疟"] and
            [x["time"] for x in fourth[:2]] == ["初起", ""] and
            [x["conditions"] for x in fourth[:2]] == [["恶风寒"], ["但热", "不恶寒", "渴"]] and
            all(x["mode"] == "宜" and x["subject"] == "太阴风温或温热或温疫或冬温"
                and x["exceptions"] == excl for x in fourth[:2]), "上焦篇第四条")
    entries, trials = [], []
    for j, (term, item, old) in enumerate(zip(scope, names, data["kinds"])):
        name, word = term["display"], term["term"]
        stated = False if name in excl else None if name == "秋燥" else True
        require("有" + word in item["quote"] and item["relation"] == "类目" and
                item["subject"] == "温病" and item["object"] == old["name"] == name and
                term["stated"] is old["in_scope"] is stated and old["original_name"] == word and
                (word in rows[97]["text"]) == (stated is not None), item["id"])
        entries.append(dict(item=item["id"], name=name, member_of="温病", stated=stated,
                            witness=j, excludes=[x["id"] for x in fourth[3:] if x["object"] == name]))
        for choice in ([None] if stated is not None else ["included", "excluded", "neither"]):
            yes = stated is True or choice == "included"
            no = stated is False or choice == "excluded"
            for both in (False, True):
                trials.append(dict(name=name, completion=choice, initial_for_both=both,
                                   applies=yes, excludes=no, early_cold_guizhi=yes,
                                   early_heat_yinqiao=yes, late_heat_yinqiao=yes and not both,
                                   no_thirst_yinqiao=False))
    require(trials == data["trials"] and len(set(x["name"] for x in entries)) == 9, "第四条试算")
    old = findings["X04.minimum"]["data"]
    labels = ["湿温对应", "九类归入温病", "难经湿温和温病互斥"]
    require(labels == old["premises"] and len(old["trials"]) == 8, "X04")
    models = []
    for mask, case in zip(product((False, True), repeat=3), old["trials"]):
        require(case == dict(active=[x for x, on in zip(labels, mask) if on], conflict=all(mask)), "X04")
        if not all(mask):
            omit = mask.index(False)
            damp = 9 if omit == 0 else 5
            warm = [10] if omit == 1 else list(range(9)) + [10]
            holds = [damp == 5, all(k in warm for k in range(9)), damp not in warm]
            require(all(not on or h for on, h in zip(mask, holds)), "X04 撤一项")
            models.append(dict(active=case["active"], nj_damp=damp, nj_warm=warm, nj_other=10))
    return dict(members=entries, branches=[x["id"] for x in fourth[:2]], reading="WBA.97.a",
                selections="X04.minimum", models=models,
                control="九类同属一例时，明列例外使两支不能援用。非空不保证可达。",
                proofs=[LEAN+t for t in ("projection","overlap_control","cases_live","release","selection")])


def fifth(rows, findings):
    original, corrected = rows[45]["items"][10], rows[45]["items"][11]
    require("五曰汗大出，嘔。下血者死。" in rows[45]["text"] and
            "汗不出為邪陽盛" in rows[57]["text"] and original["mode"] == "异文" and
            corrected["mode"] == "禁" and len([x for x in rows[45]["items"]
            if x["mode"] == "禁" and x["conditions"]]) == 9, "第五禁刺")
    data = findings["X16.adopted"]["data"]
    out = []
    for item, branch, sign in [(original, "原引", "汗大出"), (corrected, "校读", "汗不出")]:
        needs = ["热病", sign, "呕", "下血"]
        require(item["layer"] == "引文" and item["speaker"] == "热病篇经文" and
                needs == ["热病"] + item["conditions"] == data[branch]["requires"] and
                data[branch]["options"] == ["不可刺"], item["id"])
        out.append(dict(reading=branch, condition=item["id"], prohibition=rows[45]["items"][23]["id"],
                        requires=needs, absent_sweat_evidence="未触发"))
    require(data["校读"]["requires"] == data["灵枢"]["requires"], "X16")
    return dict(case="WBA.45.a", inputs=out, commentary=rows[57]["items"][18]["id"],
                proofs=[LEAN+"fifth_exact", LEAN+"fifth_live", "MedicalHarness.Studies.X16.verdict"])


def direct(items, research):
    """同一发言者跨行、跨文字层的直接蕴涵。证据词仅按原槽比较，不作近义扩展。"""
    grouped, old = defaultdict(list), []
    for it in items.values():
        if it["mode"] not in REF:
            grouped[tuple(it[k] for k in ("speaker","subject","time","relation","object"))].append(it)
    pairs = []
    for group in grouped.values():
        for neg in group:
            signs = {"否定": ("陈述",), "禁": ("宜", "可")}.get(neg["mode"], ())
            for pos in group:
                if pos["mode"] not in signs:
                    continue
                given = sorted(set(pos["conditions"] + neg["conditions"]))
                absent = sorted(set(pos["exceptions"] + neg["exceptions"]))
                clash = sorted(set(given).intersection(absent))
                a, b = neg["id"], pos["id"]
                if a.split("@")[0] == b.split("@")[0]:
                    old.append((a, b, not clash))
                pairs.append(dict(negative=a, other=b, present=given, absent=absent,
                                  blocked_by=clash, joint_literals=not clash))
    expected = [(x["negative"],x["other"],x["joint_literals"])
                for x in research["contrasts"]["pairs"] if x["negative"].startswith("WB")]
    require(len(old) == 5 and sorted(old) == sorted(expected), "同行相反语气")
    candidates = {(x["negative"], x["other"]) for x in pairs if x["joint_literals"]}
    require(len(pairs) == 11 and candidates ==
            {(f"WB01B.19@{j}", "WB01B.9@1") for j in range(2, 6)} |
            {("WB06C.6@48", p) for p in ("WB04A.3@22","WB01D.17@2")}, "跨行相反语气")
    return dict(pairs=pairs, key=["speaker","subject","time","relation","object","规范或描述"],
                scope="发言者、主体、时段、关系、对象和规范层相同。只在可满足性检验中归并宜、可，与禁相斥。仅检查外给前件，不作闭包。",
                raw="若各条件词均可独立赋值且同形主语均同指，六对可同给，无法扩展全部输入。",
                proofs=[LEAN+t for t in ("rule_projection","uniform_iff","overlap_iff","modal_iff")])


def coverage(labels, models, expected, proof):
    """固定背景，把每个附加假设子集与所有相容赋值比对。输出每个最小集的逐项撤除见证。"""
    found, witnesses = [], {}
    for bits in product((False, True), repeat=len(labels)):
        active = frozenset(label for label, on in zip(labels, bits) if on)
        witness = next((m for holds, m in models if active <= holds), None)
        if witness is None:
            found.append(active)
        else:
            witnesses[active] = witness
    minimal = [x for x in found if not any(y < x for y in found)]
    require(set(minimal) == {frozenset(x) for x in expected} and witnesses.get(frozenset()) is not None, proof)
    cores = [dict(active=sorted(x), released={k:witnesses[x-{k}] for k in sorted(x)}) for x in minimal]
    return dict(assumptions=labels, tested=len(found)+len(witnesses), compatible=len(witnesses),
                background=witnesses[frozenset()], cores=cores, proof=LEAN+proof)


def select(labels, bits):
    return {x for x, on in zip(labels, bits) if on}


def joint(rows, items, taxonomy_data):
    checks = {}
    # 每个 X04 见证都重验两方可达、湿温不忌和通常支非空。
    labels = ["湿温对应", "九类归入温病", "难经湿温和温病互斥", "忌辛温无例外下传"]
    require(items["WB01D.12@1"]["object"] == items["WB01D.12@6"]["object"] == "辛温" and
            items["WB01D.12@6"]["mode"] == "否定" and
            "不惟不忌辛溫" in rows[219]["text"], "湿温不忌辛温")
    examples = []
    for x in taxonomy_data["models"]:
        # 风温取为一个普通例，湿温与暑温不取。其余各项是见证补值。
        prohibited = [k for k in range(9) if k not in (4,5)]
        holds = select(labels[:3], [x["nj_damp"] == 5, set(range(9)) <= set(x["nj_warm"]),
                                     x["nj_damp"] not in x["nj_warm"]])
        examples.append((holds, dict(nj_damp=x["nj_damp"], nj_warm=x["nj_warm"],
                                     nj_other=10, avoid=prohibited)))
    checks["classes"] = dict(coverage(labels, examples, [labels[:3],labels[3:]], "joined_iff"),
        sources=["WB01A.3@6","WB01D.12@1","WB01D.12@6","WB01D.17@13"], legacy="X04.minimum",
        scope="九类各有实例，第四条两方可达。通常支至少一例，湿温不忌辛温。同段明列例外，不采用无例外下传。")

    labels = ["中阳本虚","误伤于药","判断内陷时中阳不虚"]
    require(items["WB02H.4@2"]["conditions"] == ["中阳不虚"] and
            items["WB02H.4@3"]["conditions"] == ["中阳本虚或药伤"], "湿在上焦")
    examples = []
    for before, injury, after, enters in product((False, True), repeat=4):
        if (not after and enters) or ((before or injury) and not enters):
            continue
        examples.append((select(labels, [before, injury, not after]),
                         dict(before=before, injury=injury, after=after, enters=enters)))
    checks["sinking"] = dict(coverage(labels, examples, [labels[::2],labels[1:]], "sinking_iff"),
        sources=["WB02H.4@2","WB02H.4@3"], legacy="WB02H.sinking",
        scope="湿在上焦。势必按充分条件，始终不陷与内陷指同一病程。原先和判断时的虚分别赋值。")

    labels = ["通常支扩至兼风自汗", "兼风", "自汗"]
    require(items["WB06C.6@48"]["conditions"] == labels[1:] and
            "最喜發汗" in rows[224]["text"] and "大較也" in rows[1348]["text"] and
            "兼風而自汗者，即禁汗" in rows[1580]["text"], "伤寒发汗")
    examples = []
    for broad, wind, sweat, permission in product((False, True), repeat=4):
        if (broad or not (wind and sweat)) and not permission or wind and sweat and permission:
            continue
        examples.append((select(labels, [broad, wind, sweat]),
                         dict(broad=broad, wind=wind, spontaneous=sweat, permitted=permission)))
    checks["sweat"] = dict(coverage(labels, examples, [labels], "cold_iff"),
        supports=["WB01D.17@2","WB04A.3@22"], forbids=["WB06C.6@48"], legacy="WB06C.displacement",
        scope="取寒门承上读伤寒，同一治法、同一次判断。两处支持一项通常论述，卷四明称大较，卷六兼风自汗另禁。不开无例外扩展。输入取已明确的两项观察。")

    pos = items["WB01B.9@1"]["conditions"]
    neg = [items[f"WB01B.19@{i}"]["conditions"][0] for i in range(2,6)]
    require(pos == ["脉浮洪","舌黄","渴甚","大汗","面赤","恶热"] and
            neg == ["脉浮弦而细","脉沉","不渴","汗不出"], "白虎汤宜禁")
    labels = pos + neg
    examples = []
    for bits in product((False, True), repeat=len(labels)):
        need, ban = all(bits[:6]), any(bits[6:])
        if not (need and ban):
            examples.append((select(labels,bits), dict(present=sorted(select(labels,bits)),
                                                       recommended=need, forbidden=ban, permitted=need)))
    checks["whiteTiger"] = dict(coverage(labels, examples, [pos+[n] for n in neg], "white_iff"),
        supports=["WB01B.9@1"], forbids=[f"WB01B.19@{i}" for i in range(2,6)], legacy="WB01B.branches",
        scope="固定太阴温病和同次用方，按十项证据是否给出试算，未给不作医学否定。各禁项独立。四组是文字输入冲突，未证明实际同现。",
        distinctions=[["渴甚","不渴"],["大汗","汗不出"],["脉浮洪","脉沉"],["脉浮洪","脉浮弦而细"]],
        limit="渴、汗若同一时点同义，前两对互斥。后两对尚须统一诊次、取脉部位及脉象兼见读法。")
    return checks


def four(rows, items, findings):
    """全书原有的四道前提矛盾题。前提按对应题目限定，未把异说置换成原文。"""
    sources = {
        "WB00B.branches": ["WB00B.4@4","WB00B.7@2","WB00B.8@11","WB00B.8@12"],
        "WB01D.damp": ["WB01D.12@3","WB01D.31@1","WB01D.32@4"],
        "WB02H.sinking": ["WB02H.4@2","WB02H.4@3"],
        "WB03A.preparation": ["WB03A.21@7","WB03A.21@12","WB03A.21@16"],
    }
    require({k for k,x in findings.items() if k.startswith("WB") and x["status"] == "前提矛盾"}
            == set(sources), "原四题范围")
    require([items[k]["layer"] for k in sources["WB00B.branches"]] == ["引文","引文","注文","注文"]
            and "春必病溫" in rows[28]["text"] and "春不病溫" in rows[31]["text"]
            and "惟藏精者足以避之" in rows[32]["text"], "冬春同人同季")
    require(items["WB01D.12@3"]["object"] == "必兼湿" and
            items["WB01D.31@1"]["conditions"] == ["但咳无痰","声清高"] and
            items["WB01D.32@4"]["object"] == "偏火不兼湿", "暑邪与咳候")
    table = [(items[k]["subject"], items[k]["object"]) for k in sources["WB03A.preparation"]]
    require(table == [("生地","甘凉"),("干地黄","甘平"),("熟地","甘温")] and
            items["WB03A.21@12"]["speaker"] == "本草", "鲜干熟")
    labels = ["引文无例外","冬伤","藏精","成因之湿传至咳候","中阳本虚","药伤","现不虚","生干并名","一名一性味"]
    examples = []
    for bits in product((False, True), repeat=len(labels)):
        raw, cold, stores, carry, before, injury, strong, merge, unique = bits
        # 穷举春温及内陷两项输出，不把未记录的结果写成否定。
        tastes = set(table)
        if merge:
            tastes.update([("生地","甘平"),("干地黄","甘凉")])
        single = len(tastes) == len({k for k,_ in tastes})
        model = None
        for spring, enters in product((False, True), repeat=2):
            if cold and (raw or not stores) and not spring or stores and spring:
                continue
            if carry or unique and not single:
                continue
            if strong and enters or (before or injury) and not enters:
                continue
            model = dict(switches=sorted(select(labels,bits)), spring=spring, origin_damp=True,
                         cough_damp=False, enters=enters, tastes=[list(x) for x in sorted(tastes)])
            break
        expected = not (raw and cold and stores or carry or strong and (before or injury) or merge and unique)
        require((model is not None) == expected, "四题同一赋值")
        if model is not None:
            examples.append((select(labels,bits), model))
    result = coverage(labels, examples, [labels[:3], labels[3:4], labels[4:7:2], labels[5:7],labels[7:]], "four_iff")
    require(result["compatible"] == len(examples), "四题逐项开关")
    return dict(result, sources=sources,
                scope="冬春同人同季，吴氏互读与引文无例外分开。固定暑温但咳无痰、咳声清高和湿在上焦各自的题设。接受本段所引本草甘平，只检验本段鲜干熟三义。四题间未加等同前提。",
                readings=["采用时以吴氏所述藏精为例外，保留引文试算",
                          "没有从暑邪成因向本次咳候必然传递湿因的证据",
                          "中阳本虚、误伤于药是两个充分分支，不自动确认判断时仍不虚",
                          "按是否晒干及炮制区别原称，不按今人混称合并"])


def pending(rows, findings):
    raw = findings["WB01I.count"]["data"]
    names = [x for x in rows[411]["items"] if x["relation"] == "入方"]
    require("合醋與蜜共三十六味" in rows[409]["text"] and "高米醋" in rows[411]["text"]
            and "煉蜜" in rows[412]["text"] and len(names) == len(set(raw["主列原词"])) == 35
            and raw["主列原词"] == [e["raw"] for e in findings["WB01I.recipes"]["data"][2]["entries"]]
            and raw["原称"] == 36 and raw["比较"] == [
                {"另计醋":a, "另计蜜":b, "合计":len(names)+a+b} for a,b in product((False,True),repeat=2)],
            "化癥回生丹")
    old = findings["WB01I.minimum"]["data"]
    require("不痛" in rows[395]["items"][0]["conditions"] and
            [x["object"] for x in rows[396]["items"][:2]] == ["头痛","身痛"] and
            old["premises"] == ["同一对象","同一痛处","同一时点"] and
            old["trials"] == [dict(active=[s for s,b in zip(old["premises"],bits) if b], conflict=all(bits))
                             for bits in product((False,True), repeat=3)], "伤燥类比")
    return {"WBA.395.a": dict(study="WB01I.minimum", evidence=["WB01I.13@1","WB01I.14@1","WB01I.14@2"],
                              limit=PENDING["WBA.395.a"]),
            "WBA.409.a": dict(study="WB01I.count", evidence=["WB01I.27@33","WB01I.29@3","WB01I.30@5"],
                              limit=PENDING["WBA.409.a"])}


def ten_dates(rows, items, findings):
    first, later = items["WB03E.24@9"], items["WB03E.24@24"]
    require(all(x["layer"] == "注文" and x["speaker"] == "吴瑭" and x["mode"] == "否定"
                and x["relation"] == "必需" and x["object"] == "十枣峻攻" for x in (first,later))
            and first["conditions"] == ["时令之邪与里水新搏","根不固"]
            and later["conditions"] == ["水久居胁下","恐成悬饮内痛"]
            and items["WB03E.24@22"]["mode"] == "推测", "十枣峻攻")
    require([n for n, loc in rows.items() if "十棗" in loc["text"]] == [1149] and
            findings["X20.repeat"]["data"] == {"伤寒条件":["下后","病不除"],"金匮条件":["不下"]} and
            "杏仁" in rows[1149]["text"] and "杏仁" not in rows[1151]["text"], "按语与药列")
    return dict(study="WB03E.newDrink", contrast="X20.repeat", analogy="WB03E.24@4",
                negated_necessity=[first["id"],later["id"]], conjecture="WB03E.24@22",
                repeat_condition=None, proof=LEAN+"necessity_open",
                models=[dict(necessary=False, forbidden=ban, repeat_next=again)
                        for ban,again in [(True,False),(False,True),(False,False)]],
                scope="仅否定十枣峻攻的必要性。模型另设必需或可再服均与禁止相斥。未给次日条件，杏仁按语未补入药列。")


def check(research):
    rows, items, batches = index(research)
    findings = {f["id"]: f for study in research["studies"] for f in study["findings"]}
    for fid, finding in findings.items():
        if not fid.startswith("WB"):
            continue
        info = batches[fid.split(".")[0]]
        require(finding["proofs"] and finding["premises"] and finding["evidence"], fid)
        info["studies"].append(fid)
        inspect_data(finding["data"], fid, rows, info)
    require(all(v["items"] and v["studies"] for v in batches.values()) and
            sum(len(v["studies"]) for v in batches.values()) == 185 and
            sum(v["paths"] for v in batches.values()) == 1696 and
            sum(v["formulas"] for v in batches.values()) == 187, "分批范围")
    for info in batches.values():
        info["lines"] = [min(info["lines"]), max(info["lines"])]
    classes = taxonomy(rows, findings, research["checked_scope"])
    return dict(batches=batches, taxonomy=classes, fifth=fifth(rows, findings),
                direct=direct(items, research), joint=joint(rows, items, classes),
                four=four(rows,items,findings), pending=pending(rows,findings),
                ten_dates=ten_dates(rows,items,findings),
                bindings=check_bindings(rows,items,findings,research))


# 以下只给公共编译器已有绑定的增量。保留上方沿用的旧表检验。
# 本文已记录、校读有明确改变的字段。校释与原文同读时不改值。
# 另存异文项及纪年、第五禁刺由 global_choices 统一切换。
_BASE = {
    "WB00B.17@4": ("WBA.41.a", "尺膚熱脈", dict(subject="尺肤热脉", bind=dict(theme="尺肤热脉"))),
    "WB00C.2@2": ("WBA.59.a", "穀生於精", dict(predicate="origin", subject="谷", object="精",
                        bind=dict(source="精", product="谷", direction="source_to_product", from_state=None, to_state=None))),
    "WB00C.25@8": ("WBA.82.a", "陽光受之", dict(predicate="textual_reading", object="阳光受之",
                        bind=dict(source=None,destination=None, event="风伤人", clause="受之", antecedent="风",
                                  unresolved_slots=["recipient","first_affected"]),
                        gap="阳光、阳先异读，原句不能断定阳先受风")),
    "WB00C.25@10": ("WBA.82.a", "陽光受之", dict(object="阳光受之而尺属阴")),
    "WB01A.11@4": ("WBA.96.a", "經謂之燥", dict(object="燥")),
    "WB01B.22@3": ("WBA.127.a", "不合太明證", dict(object="趋下不合太明证")),
    "WB01D.33@1": ("WBA.240.a", "麥冬湯知母", dict(object="清络饮加甘桔甜杏仁麦冬汤知母")),
    "WB01D.34@3": ("WBA.241.a", "枯梗二錢", dict(object="枯梗", bind=dict(material="枯梗"))),
    "WB01D.34@4": ("WBA.241.a", "枯梗二錢", dict(subject="清络饮加味方中枯梗", bind=dict(material="枯梗"))),
    "WB01E.3@8": ("WBA.268.a", "溫熱平等者", dict(conditions=["温热平等"], object="两解之",
                        bind=dict(action="两解之"))),
    "WB01F.33@7": ("WBA.327.a", "白朮燥溫", dict(object="燥温")),
    "WB01H.22@19": ("WBA.377.a", "病寒降火", dict(object="病寒降火正治药")),
    "WB01I.8@11": ("WBA.390.a", "嗌寒者", dict(subject="嗌寒")),
    "WB01I.12@7": ("WBA.394.a", "桔、半、茯苓", dict(subject="桔半茯苓")),
    "WB01I.17@1": ("WBA.399.a", "本病與金病", dict(object="金胜克木本病金病并见表里齐病",
                        bind=dict(mechanism="金胜克木本病金病并见表里齐病"))),
    "WB01I.30@4": ("WBA.412.a", "同時溫開水和", dict(time=dict(op="simultaneous", scope="recipe",
                        reference=None), gap="底本同时所承步骤不确定")),
    "WB02A.5@26": ("WBC.sequence", "終上焦，始下焦", dict(object="终上焦始下焦",
                        bind=dict(origin="下焦", destination="上焦", ordering="终上焦始下焦"),
                        time=dict(op="before", first="始下焦", second="终上焦", scope="course"))),
    "WB02B.1@1": ("WBC.agitation", "脈不浮而燥甚", dict(
                        conditions=["大热大渴","舌燥","脉不浮而燥甚","舌色金黄","痰涎壅甚","不可单行承气"],
                        guard=["and","大热","大渴","舌燥","脉不浮","燥甚","舌色金黄","痰涎壅甚","不可单行承气"])),
    "WB02B.40@29": ("WBC.ref10", "當與前第九條", dict(object="第九条承气陷胸合法", bind=dict(clause=9))),
    "WB02E.3@2": ("WBC.summer", "暑兼溫熱", dict(subject="暑兼温热", bind=dict(bearer="暑兼温热"))),
    "WB02I.22@18": ("WBC.jaundice", "知病有不之因", dict(object="病有不之因故治有序",
                        bind=dict(grounds="病有不之因故治有序"),gap="底本不之因未能定出确切病因数目")),
    "WB02I.22@33": ("WBC.soil", "卑監之土", dict(object="卑监之土需暴风日之阳")),
    "WB02I.45@5": ("WBC.radish", "匐子", dict(object="匐子",bind=dict(material="匐子"))),
    "WB06A.13@30": ("WBBEnd.chillWet", "重感於寒，濕則變痙", dict(conditions=["重感于寒","湿"],
                        gap="底本断在寒后，不预设湿字必修饰重感")),
    "WB06D.6@12": ("WBBEnd.child", "審定藝", dict(object="艺之壮弱肥瘦")),
    "WB06D.10@3": ("WBBEnd.author", "遇則以為", dict(bind=dict(attribution="遇则以为", speaker_confirmed=False))),
    "WB06E.2@16": ("WBBEnd.flower", "旋覆草", dict(object="甘凉加旋覆草", bind=dict(action="甘凉加旋覆草"))),
}
for _j in (1,2):
    _BASE[f"WB02B.37@{_j}"] = ("WBC.pulse", "脈下甚沉", dict(
        conditions=["下证复现","脉下甚沉或沉无力"], guard=["and","下证复现",["or","脉下甚沉",["and","脉沉","无力"]]]))
_DISPLACED = {
    "WB06C.4@61": ("有五不可發汗", "有五不可发汗，即不发汗之辛甘，亦在所当禁也。且伤志过极之脏气"),
    "WB06C.6@46": ("此溫暑之斷","此温暑之断"),
    "WB06C.6@47": ("此溫暑之斷","此温暑之断"),
}


def original_binding(loc, item):
    """只重现底本与采用分支的差异。两案未决不擅定异读。"""
    k = item["id"]
    if k==wb_limits.QIN:
        return wb_limits.original(item)
    if k=="WB06C.6@48":
        require("寒門中" in item["quote"], k)
        return dict(subject="寒门", bind=dict(moved=False,patient_class="寒门",preceding_fragment=None),
                    basis="WBBEnd.displaced 底本未接且伤，寒门中兼风自汗仍有禁汗原句。")
    if k in _DISPLACED:
        raw,obj = _DISPLACED[k]
        require(raw in item["quote"] and "WBBEnd.displaced" in loc["readings"], k)
        return dict(predicate="textual_reading", object=obj, quantifier="unspecified",
                    bind=dict(choice="WBBEnd.displaced", moved=False, action=None,
                              patient_class=None, cause=None, theme=None,passage_role=None,
                              fragments=["有五","不可发汗","不发汗之辛甘亦在所当禁","且伤","志过极之脏气"]
                                        if k=="WB06C.4@61" else ["此温暑之断","寒门中"],
                              unresolved_slots=["clause_boundary","cause_attachment","prohibition_subject"]
                                        if k=="WB06C.4@61" else ["missing_complement","prohibition_scope"]),
                    gap="错简未移时，痫证病因与温暑禁汗的语句均不完整，不能补定判断",
                    basis="底本保留有五与志过极之间的文字，温暑之断后直连寒门。仅供回查。")
    if k=="WB03F.25@14":
        require("惡寒身病" in loc["text"] and "WBB.body" in loc["readings"],k)
        return dict(guard=["身病" if x=="身痛" else x for x in _GUARDS[k]],
                    basis="WBB.body 原读身病同时用于正文观察与小青龙汤适用条件。")
    if k not in _BASE:
        return {}
    case, anchor, change = _BASE[k]
    require(case in loc["readings"] and anchor in item["quote"], k)
    return dict(change, basis=f"{case} 底本作「{anchor}」，仅切换本项受影响的成分。")


# 方后分支。药量保留旧单位。次数与剂数分开，日夜各自计数。
_N = dict(zip("一二三四五六七八九十", range(1,11)), 十二=12, 再=2)
_STOP = {
    "WB01C.43@4":"肌肤上生黍米大小黄疮", "WB01D.25@3":"脉敛",
    "WB01G.6@7":"中病", "WB01I.53@14":"愈", "WB02K.25@9":"通爽",
    "WB03F.40@6":"衰其大半", "WB03F.47@5":"愈", "WB05B.4@38":"中病",
}
_FOLLOW = {"复服","再服","停止","停用","止服"}
_STEPS = {
    "WB01B.42":(4,5), "WB01B.47":(1,2,3), "WB01D.15":(3,4,5,6),
    "WB01D.25":(1,2,3), "WB01F.31":(2,3,4), "WB01G.6":(3,4,5,6,7),
    "WB01I.55":(5,6), "WB02A.9":(5,6,7,8), "WB02B.43":(3,4,5,6,7),
}


def _after_dose(loc, it, out, args):
    k, r, v, s = (it[t] for t in ("id","relation","object","subject"))
    seq = int(k.split("@")[1])
    group = _STEPS.get(loc["key"],())
    if seq in group:
        out.update(joint=[loc["key"]+"@"+str(t) for t in group],
                   role="initial" if seq == group[0] else "response" if r in ("诊断","反应") else "step")
        args.update(prescription=s, shared_course=True)
    if r == "煎液":
        m = re.fullmatch(r"(.*水)(十二|[一二三四五六七八九十])(茶碗|杯|碗)",v)
        if m:
            out["predicate"]="water_input"
            args.update(prescription=s,liquid=m[1],quantity=dict(unit=m[3],numerator=_N[m[2]],
                        denominator=1,dimension="vessel"))
    if r == "服次":
        args.update(prescription=s,divided="分" in v)
        if "温" in v or "凉" in v:
            args["serving_temperature"]="温" if "温" in v else "凉"
        if v != "再服":
            args["portions"]=3 if "三" in v else 2
        else:
            args["repeat"]=True
    if r == "频次" and k!="WB03A.26@2":
        args.update(prescription=s, count_unit="剂" if "剂" in v else "服")
        if m:=re.search(r"日([再二三])(?:至(三))?",v):
            args["day_counts"]=[_N[m[1]]] + ([_N[m[2]]] if m[2] else [])
        if "夜一" in v:
            args["night_count"]=1
        if m:=re.search(r"([一二三])时一服",v):
            args["interval"]=dict(value=_N[m[1]], unit="时", approximate="约" in v)
        if v=="连服数次":
            args.update(repeat=True, count_specified=False)
    if r=="复煎":
        out.update(predicate="decoct_again", time=dict(op="after",event="初煎",scope="recipe"))
        args.update(prescription=s, input_material="药渣", time_role="step")
        if "一杯" in v or "一钟" in v:
            args["yield_quantity"]=dict(unit="杯" if "一杯" in v else "钟", numerator=1,
                                        denominator=1,dimension="vessel")
    if r=="初服":
        out.update(predicate="administration", time=dict(op="ordinal",index=1,scope="recipe"))
        args.update(prescription=s, dose_index=1, time_role="step",
                    quantity=dict(unit=v[-1], numerator=1, denominator=2 if "半" in v else 1,dimension="vessel"))
    if r not in _FOLLOW and k!="WB02A.9@8":
        return
    stopping=r in ("停止","停用","止服")
    out["predicate"]="stop_condition" if stopping else "repeat_dose"
    args.update(time_role="guard", operation="stop" if stopping else "prepare_again" if "再作服" in v else "repeat")
    if it["layer"]=="方文":
        args.update(prescription=s,shared_course=True)
    if k in _STOP:
        out.update(conditions=[_STOP[k]],basis="本句以所列反应或中病为停用界限，前件不作已然事实。")
    if k=="WB01I.55@6":
        out.update(guard=["and","病重",["or",["and","痛止","厥回"],["and","泻止","筋不转"]]],
                   basis="霹雳散方后，病重连服承上。痛止与厥回并需，或泻止与筋不转并需。")
    if k=="WB03D.19@5":
        out.update(guard=["and","下黑血","下后神清","下后渴减"],
                   time=dict(op="before",first="下黑血",second="神清且渴减",scope="episode"),
                   basis="下后同时限定神清、渴减，两项并需。")
    if k in ("WB02B.43@5","WB02B.43@6"):
        later=k.endswith("@6")
        args.update(dose_index=3 if later else 2, after_dose=2 if later else 1)
        out.update(time=dict(op="after_wait",after_dose=args["after_dose"],unit="刻" if later else "时",
                             values=[24] if later else [1,2],scope="recipe"),
                   basis="新加黄龙汤按杯次顺承。再如前法后另候二十四刻，未将刻折成时。")
    elif k=="WB02B.43@7":
        args.update(after_dose=1)
        out.update(time=dict(op="after",event="服一杯",scope="recipe"),
                   basis="一杯即得便，限本次用方。")
    elif k=="WB02A.9@6":
        out.update(time=dict(op="after_wait",after_dose=1,unit="时",values=[2],approximate=True,
                             scope="recipe"),basis="大承气汤先服一杯，约二时得利才止后服。")
    elif k=="WB02A.9@8":
        args.update(dose_index=3, after_dose=2)
        out.update(time=dict(op="after",event="再服一杯",scope="recipe"),
                   basis="大承气汤先服、不知再服、再不知再服，三次顺承。")
    elif k=="WB01D.15@6":
        out.update(time=dict(op="after",event="服尽",scope="recipe"),
                   basis="服尽不汗才另作，未尽时的不汗只引出再服。")
    elif k in ("WB01G.6@5","WB01G.6@6"):
        args.update(response="得汗", response_present=k.endswith("@6"))
        out["basis"]="白虎加桂枝汤本段明言得汗为知，不能移作他方不知的定义。"
    elif k=="WB01C.19@11":
        args.update(quantity=dict(unit="丸",dimension="count",numerator=1,denominator=2))
    elif k=="WB02B.5@4" or k=="WB02A.9@7":
        args.update(dose_index=2,quantity=dict(unit="杯",dimension="vessel",numerator=1,denominator=1))
    if not it["time"] and "time" not in out and it["layer"]=="方文" and s!="水仙膏":
        out["time"]=dict(op="after",event="本方前服",scope="recipe")


# 中焦疟、痢至下焦，条文先给病例表现，随后定证、选方。标明构件角色，
# 只以各结论原有的前件决定能否援用，不把“甚则”或兼症强塞给一般支。
_CASES = set(("""02J.1 02J.8 02J.15 02J.21 02J.26 02J.31 02J.36 02J.41 02J.46
02K.1 02K.9 02K.15 02K.20 02K.26 02K.29 02K.34 02K.43 02K.53 02K.63 02K.68 02L.7
03A.3 03A.5 03A.11 03A.15 03A.26 03A.33 03B.1 03B.6 03B.11 03B.15 03B.19 03B.24 03B.31
03C.3 03C.8 03C.21 03C.27 03C.32 03C.40 03D.1 03D.6 03D.11 03D.15 03D.21 03D.26
03D.31 03D.34 03D.39 03E.2 03E.7 03E.12 03E.17 03E.23 03F.5 03F.10 03F.15 03F.20
03F.25 03F.31 03F.36 03F.43 03F.49 03F.54 03F.59 03G.2 03G.7 03G.12 03G.17 03G.22
03G.28 03G.33 03G.38 03H.1 03H.5 03H.9 03H.13 03H.18 03H.21 03H.25 03H.29 03H.34
03H.40 03H.45 03H.49 03H.52 03H.56 03I.2""").split())
_OBSERVATIONS = set("表现 时序 脉象 舌象 部位 兼症 频次 寒热 既往处理 人群".split())
_ORDER = {
    "WB01D.3@16": ("恶寒","发热"), "WB01D.3@19": ("发热","热极","恶寒"),
    "WB02J.1@9": ("身痛","心下亦痛"), "WB02F.38@7": ("脾阳转","湿行","胃阳复"),
    "WB03B.7@22": ("入","出"), "WB03C.2@1": ("汗解","下"),
    "WB03C.2@2": ("下","汗解"), "WB03C.2@3": ("缚解","得汗"), "WB03C.2@4": ("烦","汗解"),
    "WB03F.20@1": ("便","血"), "WB03F.20@3": ("便","血"),
    "WB04B.11@12": ("卫","营"), "WB04B.11@13": ("阳","阴"),
    "WB06A.15@12": ("痉","病"), "WB06A.15@13": ("病久","痉"),
    "WB06A.15@21": ("病","痉"), "WB06A.15@27": ("病","痉"),
    "WB06D.2@13": ("肝肾","脾胃","心肺"), "WB06E.8@19": ("升","长","化","收"),
    "WB06E.8@20": ("降","升","化","收"),
}
_GUARDS = {
    "WB02B.1@1":["and","大热","大渴","舌燥","脉不浮","躁甚","舌色金黄","痰涎壅甚","不可单行承气"],
    "WB02J.1@9":["and","湿甚为热","疟邪痞结心下","舌白","口渴","烦躁","自利","先身痛后心下亦痛"],
    "WB03A.11@3":["and","温病","已汗","不得汗","已下","热不退","脉仍躁盛"],
    "WB03C.21@8":["and","温病七八日以后","脉虚数","舌绛","苔少","下利日数十行","完谷不化","身热"],
    "WB03D.15@8":["and","热病经水适至","十余日不解","舌萎","饮冷","心烦热","神气忽清忽乱","脉右长","脉左沉"],
    "WB03D.15@9":["and","热病经水适至","十余日不解","舌萎","饮冷","心烦热","神气忽清忽乱","脉右长","脉左沉"],
    "WB03F.25@14":["and","秋湿内伏","冬寒外加","脉紧","无汗","恶寒","身痛","喘咳","稀痰","胸满","舌白滑","恶水不欲饮"],
    "WB03F.49@7":["and","暴感寒湿成疝","寒热往来","脉弦反数",["or","舌白滑","舌无苔"],"不渴",["or","当脐痛","胁下痛"]],
}
for _j in (1,2):
    _GUARDS[f"WB02B.37@{_j}"]=["and","下证复现",["or","脉不甚沉",["and","脉沉","无力"]]]
for _j in (4,5,6):
    _GUARDS[f"WB03E.23@{_j}"]=["and",["or","伏暑","湿温"],"胁痛",
                         ["or",["and","无寒","但潮热"],"寒热如疟"]] + (["久不解"] if _j==6 else [])


def _cases(loc,it,out,args):
    k, r, s, v = (it[t] for t in ("id","relation","subject","object"))
    line = loc["key"]
    j = int(k.split("@")[1])
    if line[2:] in _CASES and it["layer"]=="正文":
        group = [x for x in loc["items"] if x["layer"]=="正文"]
        if line=="WB03D.39":
            group = group[:8] if j<=8 else group[8:]
        if line=="WB03E.2":
            group = group[:3] if j<=3 else group[3:6] if j<=6 else group[6:]
        if r in _OBSERVATIONS or r in ("辨证","所用方","治法","病机","诊断"):
            out["joint"]=[x["id"] for x in group if x["relation"] in _OBSERVATIONS or
                         x["relation"] in ("辨证","所用方","治法","病机","诊断")]
            args.update(shared_course=True)
            if r in _OBSERVATIONS:
                out.update(quantifier="instance",role="observation",
                           basis="同条列举的方证观察，按各支所列限定取用，不泛化到同名病的每例。")
                args.update(observation=v, conditional_on=it["conditions"])
                if r=="时序":
                    args.update(time_role="guard")
            elif r=="所用方":
                out.update(role="result")
                args.update(clinical_context=s)
            else:
                out.update(role="assessment" if r!="治法" else "result")
    if k in _GUARDS:
        out.update(guard=_GUARDS[k],basis="依本条并列症候展开共同前件，或支内部仍需合取。")
    if k=="WB03F.25@14":
        args.update(choice="WBB.body")
        out["basis"]="按 WBB.body 与同条恶寒身痛的观察同时切换，甚则项不添入常支。"
    if line=="WB02A.3" and j<=5:
        shared=loc["items"][0]["conditions"]
        excluded=[x["object"] for x in loc["items"][5:8]]
        require(excluded==["暑温","湿温","温疟"] and
                "暑溫、濕溫、溫瘧，不在此例" in loc["text"] and
                shared==loc["items"][1]["conditions"],line)
        out.update(exceptions=excluded,joint=[x["id"] for x in loc["items"]],
                   role="result" if j in (4,5) else "assessment" if j in (1,2) else "severe_sign",
                   basis="中焦首条以不在此例总收三项排除。次行吴注言证同而脉异，两方承前列证；甚则苔黑有芒刺不作所有分支的必需条件。")
        if j in (4,5):
            out.update(conditions=[*shared,*it["conditions"]])
            args.update(shared_presentation=list(shared))
    if line=="WB02B.19":
        require(loc["text"].startswith("十三、下後無汗脈浮者") and it["time"]=="下后无汗",k)
        out.update(conditions=["下后","无汗",*it["conditions"]],
                   time=dict(op="after",event="下",scope="course"),
                   joint=[x["id"] for x in loc["items"]],role="result",
                   basis="中焦第十三条三支共承下后无汗。注文称下后里通，欲作汗而未能，脉浮、浮洪、洪而芤分别取证。")
        args.update(time_role="history",shared_course=True)
    if line=="WB02B.20" and j in (9,10,11,12):
        out.update(conditions=["下后","无汗"],time=dict(op="after",event="下",scope="course"),
                   basis="浮而且洪、洪而且芤均承本注首句的下后还表及欲作汗而未能，不以脉名外推到其他病程。")
        args.update(time_role="history",shared_course=True)
        if j==10:
            require("若浮而且洪" in it["quote"] and "非白虎不可" in it["quote"],k)
            out.update(predicate="prescribed",subject="温病",conditions=["下后","无汗","脉浮洪"],
                       joint=["WB02B.19@2","WB02B.20@9",k],role="result")
            out["basis"]+="此处白虎回指正文第二支白虎汤，非加人参一支。"
            args.update(patient_class="温病",prescription="白虎汤")
    if line=="WB03A.3":
        args.update(classes=[x["object"] for x in loc["items"][:5]], selection="any")
        if j<=5:
            out.update(joint=[k,line+"@14",line+"@15"],role="premise",
                       basis="五温列举为任选一类的前件，不按同一病例五类并具。")
            args.update(premise=["or",*args["classes"]],component=v)
        if j in (7,14,15):
            args.update(previous_purgation=[True,False],history_required=False)
        if j in (14,15):
            out.update(guard=["and",["or",*args["classes"]],"邪在阳明久羁","身热","面赤","口干","舌燥",
                               *it["conditions"][4:]],basis="下焦第一条五温分列，或已下或未下，两种病史均可，不把甚则支当作常规前件。")
    if line=="WB01D.18":
        args.update(previous_sweating=[True,False],history_required=False)
        if j<=4:
            out.update(guard=["and","汗不止","烦渴","喘",it["conditions"][-1]],
                       basis="暑温第二十六条或已发汗或未发汗，汗不止与烦渴而喘承至身重支。")
    if line=="WB03E.23":
        args.update(cough_required=False,cough_values=[False,True])
        if j==6:
            args["schedule"]="intermittent"
            out["basis"]="久不解承本条胁痛及寒热分支，控涎丹只记间用，不以咳与否限制。"
    if k=="WB01I.20@1":
        args.update(optional_signs=["呕","泄"],allowed_presence=[list(p) for p in product((False,True),repeat=2)])
        out["basis"]="据补秋燥胜气论第五条注，或呕或泄可俱见，也可俱无。"
    if k=="WB01D.10@1":
        args.update(replaces_sign=["大汗","无汗"],inherited=["形似伤寒","右脉洪大","左脉反小","面赤","口渴"])
    if line=="WB01D.46" and j in (1,2):
        out.update(joint=[line+"@1",line+"@2"],role="alternative",
                   guard=["and","身热","不恶寒","清神不了了","时时谵语"],
                   basis="两方共用同一证候，紫雪丹亦可，不要求合用。")
        args.update(options=[x["object"] for x in loc["items"][:2]], combined_required=False)
    if k=="WB03A.26@2":
        out["predicate"]="observation_frequency"
        args.update(duration=dict(value=12,unit="时"),counts=[3,4],event="便溏",time_role="guard")
    if k=="WB03A.26@6":
        out.update(time=dict(op="after_course",event="服一甲煎",values=[1,2],unit="日",scope="episode"),
                   basis="服一二日承前一甲煎，以大便不溏为后续支条件。")
        args.update(previous_prescription="一甲煎",time_role="guard")
    if k in _ORDER or r=="先于":
        seq=list(_ORDER.get(k,(s,v)))
        out.update(time=dict(op="before",first=seq[0],second=seq[-1],scope="episode"))
        args.update(ordered_events=seq,time_role="guard" if r=="所用方" or k=="WB03F.20@1" else "result")
        if k in ("WB03C.2@2","WB06A.15@21"):
            out["strength"]="typical"
    if k=="WB02A.5@26":
        out.update(predicate="sequence",time=dict(op="before",first="始上焦",second="终下焦",scope="course"),
                   basis="WBC.sequence 据本段两次记传变和异本读始上焦终下焦。")
        args.update(origin="上焦",destination="下焦",time_role="result")
    if k in ("WB04A.9@5","WB04A.9@6"):
        first=k.endswith("@5")
        out.update(time=dict(op="day_gap",first="冬至" if first else "大寒",second="立春",days=45 if first else 15,scope="year"))
        args.update(time_role="result")
    if k in ("WB02B.37@1","WB02B.37@2"):
        out.update(time=dict(op="after",event="下",values=[2,3],unit="日",scope="course"),
                   basis="据 WBC.pulse 分脉不甚沉与沉而无力两支，共需下后二三日下证复现。")
        args.update(time_role="guard")


# 两案都保留选择域，不把未决候选当作采用读法。角色按原条与注释对照。
_PAIN = {"WB01I.13@1":"condition","WB01I.13@2":"question",
         "WB01I.14@1":"analogy","WB01I.14@2":"analogy"}
_COUNT = {"WB01I.27@33":"reported","WB01I.27@35":"question","WB01I.29@3":"listed",
          "WB01I.29@73":"processing","WB01I.30@1":"binder"}
_MOVED = {"WB06C.4@61":"cause","WB06C.4@62":"fragment","WB06C.4@63":"fragment",
          "WB06C.6@46":"prohibition","WB06C.6@47":"prohibition","WB06C.6@48":"cold_branch"}


def _reading(it,out,args):
    k=it["id"]
    if k in _PAIN:
        out.update(role=_PAIN[k],joint=list(_PAIN),basis="正文未言不痛所指部位，注文只释类比对象。")
        args.update(choice="WBA.395.a",alignment_axes=["person","site","time"],
                    polarity=k in ("WB01I.14@1","WB01I.14@2") if k!="WB01I.13@2" else None,
                    pain_site={"WB01I.14@1":"头","WB01I.14@2":"身"}.get(k))
        if k=="WB01I.13@2":
            out.update(predicate="alignment",gap=PENDING["WBA.395.a"])
    if k in _COUNT:
        out.update(role=_COUNT[k],joint=list(_COUNT),basis="主列三十五项。高米醋用于大黄炮制，炼蜜用于和丸，另计与否各自试算。")
        args.update(choice="WBA.409.a",prescription="化癥回生丹",
                    count_role=_COUNT[k])
        if k=="WB01I.27@33":
            args["cardinality"]=36
            out["quantifier"]="count"
        if k=="WB01I.27@35":
            out.update(predicate="counting_method",gap=PENDING["WBA.409.a"])
            args.update(listed=35,addends=["醋","蜜"],reported=36,
                        totals=[dict(vinegar=v,honey=h,total=35+v+h) for v,h in product((False,True),repeat=2)])
        if k=="WB01I.29@73":
            args.update(material="高米醋",processed_material="大黄",role="processing",prepared=[],
                        quantity=dict(op="sum",terms=[dict(dimension="mass",unit="斤",numerator=3,denominator=2)]))
        if k=="WB01I.30@1":
            args.update(binder="炼蜜", mixed=["鳖甲胶","益母胶","大黄胶"])
    if k in _MOVED:
        out.update(role=_MOVED[k],joint=list(_MOVED),basis="据 WBBEnd.displaced 移不可发汗至且伤，分别与痫证五志、温暑之断、伤寒门相接。")
        args.update(choice="WBBEnd.displaced", moved=True, passage_role=_MOVED[k])
        if k in ("WB06C.4@62","WB06C.4@63"):
            args["read_as"]="温暑禁令的原字片段"
        if k=="WB06C.6@48":
            args["preceding_fragment"]="且伤"
    if k=="WB06C.6@8":
        out.update(quantifier="exists",basis="卷六明言湿门亦有发汗之条。所指为条文例，兼寒是必要条件。")
        args.update(witness_type="indication",patient_witness=False, requires="兼寒",
                    antecedent="湿门发汗条",direction="only_if")
    if k=="WB06C.6@9":
        out.update(strength="typical",basis="多护阳之方，以多字限定，不升格为全称。")
        args.update(frequency="多")
    if k in ("WB02K.32@14","WB02L.5@8","WB02L.10@2"):
        unit=it["object"][-1]
        require(it["object"] in ("一钱","一杯") and it["mode"]=="异文",k)
        args.update(quantity=dict(op="sum",terms=[dict(unit=unit,numerator=1,denominator=1,
                                dimension="mass" if unit=="钱" else "capacity")]),role="quantity")
        out.update(role="quantity",basis="原列只有单位，CM069 同方有一字。仅在采用异文时取一，不回填原列。")
    if k in ("WB05C.14@29","WB05C.14@30"):
        require("人參用二兩，洋參用四兩" in it["quote"],k)
        out.update(joint=[f"WB05C.14@{j}" for j in (27,28,29,30)],
                   basis="通补奇经丸主列人参二两。力绵者可用九制洋参代，四两只属替代用量。")
        args.update(prescription="通补奇经丸",material="九制洋参",replaces="人参",
                    quantity=dict(op="sum",terms=[dict(unit="两",dimension="mass",numerator=4,denominator=1)]))
        if k.endswith("@30"):
            args["role"]="substitute"
            out.update(role="quantity",predicate="ingredient")
    if k=="WB02I.45@5":
        args["material"]="卜子"
        out.update(object="卜子",basis="WBC.radish 据保和丸同方异本读卜子。药列原字匐子仍留在底本分支。")
    if k=="WB02B.40@29":
        args.update(clause=10)
    if k=="WB01I.30@4":
        out.update(time=dict(op="at",event="用时",scope="recipe"),basis="WBA.412.a 据异本作服用时。")
        args["time_role"]="step"


def math_binding(loc,item):
    """增补旧方、语境和模态之外的参数，按共同条件分别组织观察与结论。"""
    out,args={},{}
    r,s,v,t=(item[k] for k in ("relation","subject","object","time"))
    if t:
        args["time_role"]=("step" if item["layer"]=="方文" else "guard" if item["mode"] in ("宜","禁","可")
                           else "result" if r in ("结果","预后","预期","转归") else "history" if r in ("既往","既往处理","既往用药")
                           else "observation")
    _specific(item,out,args)
    _features(loc,item,out,args)
    _process(loc,item,out,args)
    _numbers_and_order(item,out,args)
    _role_scope(item,out,args)
    _histories(loc,item,out,args)
    _after_dose(loc,item,out,args)
    if item["id"] in ("WB01C.43@5","WB01C.43@6"):
        args.update(quantity=dict(op="unspecified",expression="不拘多少"))
        out["basis"]="水仙膏明言不拘多少，药量未定。"
    _cases(loc,item,out,args)
    _link_observation(loc,item,out,args)
    _reading(item,out,args)
    _review_scope(loc,item,out,args)
    wb_limits.bind(loc,item,out,args)
    if args:
        out["bind"]=args
    return out


# 可复用的关系及参数。保留原关系作为角色限定，例如主司的对象可能是器官、
# 功能或经络；相同参数模板不授权动作互换。
_ARGUMENTS = {
    ("curriculum","learner","practice"): "治学 师法 宗法 读书 学习 教法 研读 多宗 所宗 学源",
    ("cognition","knower","content"): "知 认识 通晓 所知 理解 发觉 掌握 所惑 考察 知识 智慧 误认 听闻",
    ("error","agent_or_context","error"): "失误 用药失误 误治 误用 滥用 妄制 谬造 误辨",
    ("intake","subject","intake"): "饮食 饮 进食 饮水 忌口 能进",
    ("milestone","population","milestone"): "生齿 发育 认知",
    ("ordering","domain","ordering"): "顺序 排序 次序 传变次序 先于 次第 用药次序",
    ("appraisal","topic","evaluation"): "地位 难度 长处 短处 资格 优点 推重 价值 重要性 难易 难点 重要 难处 优选 首推 推崇 评价 妙处",
    ("convention","context","usage"): "惯用 习惯 常说 沿用 礼俗 通行 习用法 古法",
    ("reported_view","source","claim"): "著述 著作 转引说明 原书记述 作论 讲述 叙称 原文所述结果 转述治法 据吴氏转述 内容 书名寓意 脉论 证论 准则",
    ("query","topic","issue"): "反问 自问 设问 疑问 吴氏所疑 所疑 所惧 独惧",
    ("text_plan","work","intent"): "阐明 增补 详论 分论 总论 写作 著书缘由 论源 议及 另论 主题 重点 制方者 纲领 原则 详论原因 说明缘由 编书目的",
    ("classification","classified","category"): "归类 寒热分型 方类 分 等次 归本 应归",
    ("attribution","attribute_of","function"): "职 生理 体属 角色 责任 气味 药力 外观 形 色 体形 体 脏象",
    ("exclusion","scope","excluded"): "排除 不宜 不合",
    ("time_of","subject","window"): "花期 历时 时令 周期 服用时点 限期",
    ("calendar_role","cycle","association"): "司天 在泉 气运 天象 主气 本令 化气 复气 气候 月建",
    ("located","bearer","location"): "方位 所属脏 收藏部位 所藏 分布 牵引 上系 所寄 开窍",
    ("origin","entity","origin"): "生于 取材 受液于 禀气于 来自",
    ("purpose","entity","purpose"): "原设 主旨 本意 所为 用麦冬 加甘草目的",
    ("rationale","topic","basis"): "缘起 著作缘由 取义 省略原因 异常依据 编排理由 著书缘起 命名缘由 推论依据 得名缘由",
    ("preference","bearer","object_of_preference"): "所好 喜好 所重 恶 所畏 偏重 侧重 重在 重心 关注 注意",
    ("intent","agent","aim"): "志向 意愿 志愿 动机",
    ("reported_view","agent","view"): "感叹 顾虑 态度 体验 体会 经验 吴氏所见 担忧 看法 执说 确信 断言 评论 考证 反驳 偏向 偏处 信任 自信 感受 阐发",
    ("appraisal","topic","assessment"): "困难 研究状况 注解难度 难于 用药难度 困境 治疗难度 易于 地位判断 妙用 利益 敢 忍 自处",
    ("text_history","work_or_author","event"): "亡佚 著书 劝著书 署名 补著 著 校改 校勘 刊刻 成书 摘录",
    ("text_plan","document","subject_matter"): "着眼 首言 后文 大纲 应入 篇章作用 涉及 列 偶及 明文 详辨 畅论 所载 所附二卷 列于",
    ("interpretation","expression","reading"): "混同 混入 辨疑 类推 归纳 推原 辨 能辨 意义 关键 要点",
    ("correspondence","term","correlate"): "以为体 承制 对化 卦象 在天 五常 象 自养 腑 表面关系",
    ("attribute","bearer","feature"): "现状 质 身份 颜色 偏性 德行 大德 赋予 处境 风气 目力 心地 仅存 存有 仅余 夹杂 不足",
    ("quantity","bearer","measure"): "节 制 费用 约占",
    ("case_history","subject_of_case","event"): "温疫 事件 育子 出血 通便",
    ("causal_factor","effect","factor"): "受 动力 日久病机 受难之由 全生之由 患 灾 奠基 成于 成浆",
    ("scope_of","judgment","scope"): "已有 专属 适合 许可 足用 人群 校勘条件 耐受 可救",
    ("trajectory","origin","destination"): "去向 伤人途径 内由 外由",
    ("located","entity","site"): "藏于 战场 成功之地 籍贯",
    ("reported_view","speaker","justification"): "借口",
    ("teaching","speaker","recipient"): "告谕 求教",
    ("behavior","actor","action"): "通用 护持 敬畏 自达 审定",
    ("principle","topic","principle"): "常理 规律 大法 化生万物",
    ("example","type","instance"): "类型举例",
    ("amount_change","prescription","resulting_amount"): "增至 用药轻重浅深",
    ("recipe_role","prescription","material"): "去除 原有 保留",
    ("formulation","prescription","base"): "基础方 前列方 本方 基础",
    ("preparation_step","prescription","ingredient"): "用酒",
    ("administration","prescription","usage"): "使用 剂量服法 备选",
    ("comparison","material","reference"): "大小 丸大小 浆色标准",
    ("course_outcome","subject","resulting_state"): "加减后 终点",
    ("text_history","work","circulation"): "流行",
    ("calendar_role","cycle","phenomenon"): "物候 中见",
    ("possible_cause","condition","factor"): "或因 可能原因 可能病因",
    ("attribution","effect","cause"): "责之 归咎 外因 内因 原因类别 别因 前因 病因背景 根本 列因",
    ("requires","outcome","prerequisite"): "必要 必有 先决条件",
    ("treatment","target","action"): "选用 做法 所宜 兼用 初用 采用 用陈氏温法 用钱氏凉法 外用 治要 用药倾向 重用 另法",
    ("indication","remedy","condition"): "所述主治",
    ("method","context","method"): "方式 变法 推法 从法 本法 立法 方法来源 选药 选录依据 用药比例",
    ("prescribed","context","prescription"): "酌用 有方 立方 出方 定方",
    ("recipe_role","prescription","component"): "温燥药 药物选择 材料 搅拌器具 器具 佐以",
    ("dose","preparation","amount"): "剂量 常用量 限量",
    ("comparison","compared","comparison"): "数理 剂量区别 可信比例 不可信比例 比例估计 等同 类同 用量比较",
    ("expectation","situation","predicted"): "预示 可能结果 倾向",
    ("outcome","situation","event"): "排出 收效 出现 下利 死亡 死于 效果 误治后果",

    ("governs","governor","governed"): "主掌 主司 统摄 司令 主导",
    ("associated_with","bearer","associate"): "兼气 兼见 会合 相近 联系 兼有 兼邪 表里 同类 所合 上应",
    ("risk","situation","hazard"): "风险 危险 危害 弊端 后患 遗患",
    ("injury","factor","affected"): "损伤 伤 虚损",
    ("progression","from_state","to_state"): "转化 化为 变证 病势 病程 趋势 生成 化生 气化 复发 传染 发病 成病 发痉",
    ("manifestation","bearer","feature"): "征象 兼证组合 通常表现 表证 里证 常脉 渴否 寒热 体质 表征 面色 面色变化",
    ("diagnostic_feature","diagnosis","criterion"): "诊据 鉴别 辨别 分辨 识别 分异 辨证关键 辨明 明辨 辨析 区分",
    ("affected_site","condition","site"): "常见部位 主治部位 可能病位 定位 主经",
    ("movement","source","destination"): "走向 兼走 多兼走 入口 出路 先受 入经 次入 直达 归经 入于 止于 终于 荣于 通于",
    ("rationale","claim","grounds"): "根据 立法依据 择方依据 用方依据 加减依据 取效根据 制方依据 选取依据 取用依据 归类依据 列此原因 证据 病机依据 改方依据 缘由 定义依据 取舍依据",
    ("origin","derived","source"): "来源 出处 来路 起源 起点 方源 法源 本于 根于 根源 本源 治法来源 传承 生自 受生于",
    ("denotes","expression","referent"): "俗名 古名 俗称 乡俗名 别称 别名 专指 指代 应名 今名 本义 统称",
    ("reported_naming","designatum","appellation"): "得名 混称 自称 兼称 病名 借名 校读药名",
    ("parts","whole","member"): "分目 内含 分支 所收 覆盖 含 结构",
    ("contrast","topic","comparand"): "差异 对举 异同 共同点 比喻 与前条比较 似 比类 与上条相同 相反 同类比",
    ("limits","claim","scope"): "例外 限制 疾病范围 病名范围 治法范围 用药范围 详论范围 解释范围 用途限定 界限 论述范围",
    ("prerequisite","consequence","requirement"): "依赖 所赖 用药条件 适用条件 必要性 需用",
    ("case_history","participant","event"): "就诊 经历 医案 既往 既往用药 既往处理 所受处理 其他治验 随访 患病 见闻 观察",
    ("purpose","measure","aim"): "加药目的 重用目的 意图 立意 刊书目的 驳议目的 摘出目的 写作目的",
    ("prevention","subject_of_claim","aim"): "预防 避免",
    ("treatment","patient_class","action"): "外治 内治 主治法 本方治法 加味治法 补法 先治 再治 旧治 宜用 选法 调理 用药原则 归治 治 调法",
    ("treatment_change","context","modification"): "调整 调量 减量 减服 代用 改用 换药 代药 代替 替代 实际替代 加减 改法 化裁 重加 复用 复纳",
    ("preparation_step","preparation","operation"): "煎服 送服 取服 封护 包封 预备 复熬 搅拌 分锅 后纳 煎减 调敷",
    ("recipe_role","context","component"): "配伍 君药 臣药 佐药 使药 辅料 替代物",
    ("relative_frequency","population","feature"): "多见 常见 甚见 居多 习用 常用 流行特点 频度 频率",
    ("measurement_of","measured","value"): "存活数 卷数 条数 生数 成数 用数 药味数 功效数 味数 类数 丸重 制成量 每料所得 排出数量 殒胎次数 长度 宽度 年龄 服期 观察期 不便时长 间距",
    ("text_plan","document","arrangement"): "编排 编法 篇次 体例 写法 收录 另立 补述 沿革 备录 收入 附论 另举 附见 目录 标题 篇名",
    ("reference","source","reference"): "承接 引证 引述 参阅 参照 参考 详见 方法见 方义见 方论见 方义参见 分量制法参见 引素问千金",
    ("reported_view","topic","content"): "吴评 吴氏评 吴氏批评 吴氏解释 吴氏评价 他家判断 质疑 驳斥 见解 渊源 作者自述 自述 记述 叙事 校释 读法 疑脱 疑误 作者要求",
    ("example","category","example"): "例证 例举 药物举例 病因举例 反证",
}
_TYPED = {rel:key for key,group in _ARGUMENTS.items() for rel in group.split()}


def _specific(it,out,args):
    r,s,v,k=(it[f] for f in ("relation","subject","object","id"))
    if r in _TYPED:
        pred,a,b=_TYPED[r]
        out.setdefault("predicate",pred)
        args.update({a:s,b:v})
        if pred=="relative_frequency":
            out.setdefault("strength","typical")
        if pred=="risk":
            args.update(occurrence_asserted=False)
        if pred=="recipe_role":
            args.update(role=r)
    if r=="性味":
        out.update(predicate="quality_profile")
        if s in ("火","小儿","肾脏","肾经"):
            args.update(bearer=s, material=None)
            out["basis"]="本项性味分别说火、小儿、肾脏或肾经，所指不能当作药材。"
        if re.fullmatch("[甘苦咸辛酸淡寒凉平温]+",v):
            args.update(flavours=[t for t in v if t in "甘苦咸辛酸淡"],
                        natures=[t for t in v if t in "寒凉平温"])
        if k in ("WB03A.21@7","WB03A.21@12","WB03A.21@16"):
            args["material_state"]={"生地":"鲜而未晒干","干地黄":"晒干","熟地":"酒与砂仁制，九蒸九晒"}[s]
    if r=="另研极细末":
        out.update(predicate="preparation",role="material",
                   joint=["WB05C.18@"+str(j) for j in range(10,18)])
        args.update(prescription=s,material=v,step="另研极细末",subset_count=8)
    if r=="时序" and "time" not in out:
        if v in ("日久","久羁","久留","久不愈","久而不愈","经年不愈","日久不已","十余日不解","久延"):
            out.update(time=dict(op="persists",event=s,duration=v,scope="course"))
        if v in ("夏至前","夏至后","汗下后","愈后","解后"):
            out.update(time=dict(op="before" if v.endswith("前") else "after",event=v[:-1],scope="course"))
        if v in ("七八日以后","六七日外未解"):
            out.update(time=dict(op="after",unit="日",values=[7,8] if v.startswith("七") else [6,7],scope="course"))
        if v=="愈后一月至一年":
            out.update(time=dict(op="interval_after",event="愈",lower=[1,"月"],upper=[1,"年"],scope="course"))
        if "time" in out:
            args.setdefault("time_role","observation")
    if r in ("加药","加味","减味","去药","重加") and s in ("秋湿冬寒","此案复脉汤"):
        args.update(prescription="小青龙汤" if s=="秋湿冬寒" else "复脉汤",
                    context=s)
        out["basis"]="加减依同段已有方名，所用主体与本次病情分列。"


def _histories(loc,it,out,args):
    k=loc["key"]
    j=int(it["id"].split("@")[1])
    if k=="WB01I.24" and 19<=j<=30:
        out.update(quantifier="instance",role="case_component",
                   joint=[k+"@"+str(u) for u in range(19,31)])
        args.update(case_subject="车某",episode=1 if j<=27 else 2)
        if j in (20,23,24):
            out.update(predicate="add_material")
            args.update(material="巴豆霜", prescription="天台乌药散",
                        dose_index={20:1,23:2,24:3}[j],
                        quantity=dict(dimension="unconverted",unit="分", numerator={20:2,23:3,24:4}[j],denominator=2))
        if j in (25,30):
            args.update(after_dose=3 if j==25 else 2, quantity=dict(unit="枚",dimension="count",
                        numerator=49 if j==25 else 15,denominator=1))
    if k=="WB05C.2" and 6<=j<=22:
        require("余治一婦，死胎不下二日矣" in loc["text"] and it["subject"]=="所治妇人",it["id"])
        out.update(subject="死胎不下案妇人",role="case_component",
                   joint=[k+"@"+str(u) for u in range(6,23)],
                   basis="余治一妇至以配心阳之用而愈为死胎不下案。另篇催生案也称所治妇人，不能仅因两段都煮三杯并作一人。")
        if j in (6,8,9,11):args["theme"]=out["subject"]
        if j in (12,13,20):args["patient_class"]=out["subject"]
        if j in (14,15):out["subject"]="死胎不下案救逆汤"
        if j==21:out["subject"]="补肝肾之阴"
        if j==6:
            out.update(time=dict(op="persists",event="死胎不下",duration="二日",scope="course"))
            args.update(time_role="history",duration=dict(value=2,unit="日"))
        if 7<=j<=11:
            out.update(time=dict(op="phase",phase="诊时未服救逆汤",scope="course"))
            args.update(time_role="observation")
        if 13<=j<=19:
            args.update(prescription="救逆汤",added=["人参"],cups_prepared=3)
            if 16<=j<=19:
                args.update(cups_taken=1 if j==16 else 2)
            if j==19:
                args.update(third_cup_not_yet_taken=True)
    if k=="WB05C.4" and 5<=j<=31:
        out.update(quantifier="instance",role="case_component",
                   joint=[k+"@"+str(u) for u in range(5,32)])
        args.update(case_subject="所治妇人",shared_course=True)
        if j in (17,18,19,20,21):
            args.update(cups_prepared=3,cups_before_birth=2,time_role="history")
            if j>=19:
                out.update(time=dict(op="day_gap",days=1,event="分娩",scope="course"))
            if j in (18,21):
                args.update(cup_index=3)
        if j in (25,26):
            args.update(unit="寸",values=[7,8] if j==25 else [2,3])
        if j in (27,28):
            args.update(masses_before=2,masses_expelled=1)
    if k=="WB06B.26" and j<=21:
        out.update(quantifier="instance",role="case_component",
                   joint=[k+"@"+str(u) for u in range(1,22)])
        args.update(case_subject="吴瑭之子",shared_course=True)
        if j==3:
            require(it["quote"]=="少時發熱，",it["id"])
            out.update(time=dict(op="after",event="倚门落空",scope="course"),
                       basis="少时承上句倚门落空，表示经过短暂时间后发热，不是时辰名。")
            args.update(time_role="observation",duration_class="brief",exact_duration=False)
        if 9<=j<=11:
            args.update(observation_window="初九戌时痉止后至次日早用方前")
            out["basis"]="身热神昏无汗承初九戌时痉止，次日早用方在后。只标观察所在时段，不推全段持续。"
        if j in (2,8,21) or 12<=j<=16:
            day,hour={2:(9,"辰"),8:(9,"戌"),21:(14,"巳")}.get(j,(10,"早"))
            out.update(time=dict(op="at",month=6,day=day,period=hour,scope="course"))
            args["time_role"]="history"
        if j in (17,18):
            args.update(prescription="复脉汤",daily_packets=1,cups=[3,4])
    if k=="WB06B.26" and j>=30:
        out.update(role="alternative",joint=[k+"@"+str(u) for u in (30,31,32)])
        args.update(options=[x["object"] for x in loc["items"][29:32]], actual_use_in_example=False)


def _features(loc,it,out,args):
    s,r,v,k=(it[t] for t in ("subject","relation","object","id"))
    seq=int(k.split("@")[1])
    if r in ("作用","功能","功效","主治"):
        args.update(bearer=s, role={"作用":"action","功能":"function","功效":"effect","主治":"indication"}[r])
        # 只分解本项有明确动宾界线的短语，组合主语仍作整体。
        if r=="主治":
            args.update(indication=v)
        elif m:=re.fullmatch(r"(疏|行|散|补|清|泻|利|开|通|温|护|养|止|解|退|和|固|救|保|化|逐|降|存|生|益|升|凉)(中焦|上焦|下焦|气|血|脾阳|胃阳|真阴|津液|胃阴|肺阴|心阴|肝阴|肾阴|肺气|胃气|肝气|肾气|阳明|血分|气分|湿热|暑热|痰饮|余热|燥热|热|火|阴|阳|水|湿|痰|饮|寒|暑|毒|窍|表|里|津|风|肺|肝|心|脾|胃|肾|络|小便|大便|痉|渴|咳|呕|痛|汗)",v):
            args.update(action=m[1],target=m[2])
        else:
            args.update(content=v)
    if r=="比拟":
        args.update(compared=s,analogue=v,entails_identity=False)
    if r=="本标":
        require(len(v)==4 and v[0]=="本" and v[2]=="标",k)
        out["predicate"]="correspondence"
        args.update(channel=s,root=v[1],manifestation=v[3])
    if k.startswith("WB06A.7@") and r in ("生齿","发育","认知","知识") and it["time"]:
        sex=8 if s=="男子" else 7
        multiple={9:1,10:1,11:1,13:2,15:3,17:3,18:3,23:1,24:1,25:1,26:1,28:2,29:3,30:3}[seq]
        unit="月" if it["time"].endswith("月") else "岁"
        out.update(time=dict(op="age",value=sex*multiple,unit=unit,scope="person"))
        args.update(age_basis=sex, multiple=multiple, time_role="result")
        if seq==10:
            require("八月生乳牙，少有知識" in loc["text"],k)
            out.update(joint=["WB06A.7@9",k],basis="少有知识承八月生乳牙。与女子七月生乳牙、知提携对举，八月为月龄。")
    if k in ("WB03A.21@17","WB03A.21@19","WB06E.6@4","WB06E.6@3"):
        require(it["layer"]=="引文",k)
        out.update(attribution="quoted",attributed_to=it["speaker"],
                   basis="吴氏转述后明斥其说。署名、原语气仍依分项，不作吴氏的药名同义或普遍主治判断。")
        args.update(reported_by="吴瑭",source_speaker=it["speaker"],endorsed=False)
    if r=="增至":
        out.update(predicate="dose",basis="理中汤方后明言足前成四两半，指合原量后的总数。")
        args.update(prescription=s,material=v.split("共")[0],quantity=dict(unit="两",dimension="mass",
                    numerator=9,denominator=2),amount_includes_base=True)
    if r in ("大小","丸大小") and "梧子" in v:
        args.update(comparison="same_size_as",reference=v.removesuffix("大"))
    if k=="WB03G.26@4":
        args.update(liquid="清酒",quantity=dict(op="components",terms=[
            dict(unit="斛",dimension="capacity",numerator=1,denominator=1),
            dict(unit="斗",dimension="capacity",numerator=5,denominator=1)]))
    if k in ("WB06B.14@30","WB06B.14@31"):
        out.update(joint=["WB06B.14@30","WB06B.14@31"],role="alternative")
        args.update(factor=[1 if seq==30 else 2,4],applies_to="小儿用量")
    if k=="WB02D.9@10":
        args.update(administration_counts=[1,2],repeated_use_unlimited=False)
    if r=="剂别":
        out.update(predicate="classification")
        args.update(prescription=s,properties=list(v[:2]),grade=v[2:])
    if r=="构形":
        out.update(predicate="word_structure")
        args.update(character=s.removesuffix("字"),components=[t for t in v.split("从") if t])
    if k=="WB03F.25@17":
        args.update(prescription="小青龙汤",material="桂枝",factor=[2,1])
    if k=="WB03F.25@18":
        args.update(prescription="小青龙汤",material="干姜",change="decrease",factor_unknown=True)
    if k=="WB06C.6@1":
        out.update(predicate="necessary_condition")
        args.update(scope="六气六门",necessary_class="寒水",action="发汗",
                    prohibition_of_omission=True, direction="only_if")
    if k.startswith("WB06D.14@") and r in ("第一弊","第二弊","第三弊"):
        out.update(predicate="appraisal",joint=["WB06D.14@"+str(n) for n in (23,24,26)],role="member")
        args.update(ordinal=_N[r[1]],list_size=3,topic=s,assessment=v)
    if k.startswith("WB06C.8@"):
        if 41<=seq<=48:
            out.update(joint=["WB06C.8@"+str(j) for j in range(41,49)],
                       basis="疳疾论反问止于重泄其脾气哉。五家与吴氏评价据紧接的治法允推一段，同段校正分项旧切片。")
            if 42<=seq<=47:
                args["group"]=["东垣","钱氏","陈氏","薛氏","叶氏"]
                out["role"]="appraisal" if seq==47 else "member"
        if m:=re.fullmatch("第(.)法",r):
            out["predicate"]="treatment"
            args.update(ordinal=_N[m[1]],patient_class=s, action=v, list_size=9,chronological=False)
        if 59<=seq<=64:
            out.update(joint=["WB06C.8@"+str(j) for j in range(59,65)],
                       role="result" if seq==59 else "example",
                       basis="第八法另需果有疳虫。五味作例举，不要求同用。")
            args.update(ordinal=8,requires_worm_evidence=True)


def check_bindings(rows, items, findings, research):
    """逐项核对斟酌过的作用域，特别检查禁止、已实施与条件的区别。"""
    terms, raw = {}, {}
    for loc in rows.values():
        for it in loc["items"]:
            k=it["id"]
            delta=math_binding(loc,it)
            if delta:
                terms[k]=delta
                if "joint" in delta:
                    require(k in delta["joint"] and set(delta["joint"])<=items.keys(), k)
                if set(delta).intersection({"conditions","guard","subject","object","exceptions"}):
                    require(delta.get("basis"), k)
            change=original_binding(loc,it)
            if change:
                require(change.get("basis"), k)
                raw[k]=change
    premises = {k:b for k,b in terms.items() if b.get("role")=="premise"}
    for k,b in premises.items():
        require(b["bind"]["premise"] and len(b["joint"])>=2 and
                all(items[j]["mode"] not in REF and terms[j].get("role")!="premise"
                    for j in b["joint"] if j!=k),k)
    require(len(premises)==316 and not _OPTIONAL.intersection(premises) and
            premises["WB03F.25@6"]["joint"]==["WB03F.25@6","WB03F.25@14"], "方证前件")
    require(set(_BASE)|set(_DISPLACED)|{wb_limits.QIN,"WB03F.25@14","WB06C.6@48"} == set(raw),
            "底本变体范围")
    require(not set(raw).intersection(_PAIN.keys()|_COUNT.keys()), "未决处不得强定原读")
    require(all(raw[k]["predicate"]=="textual_reading" for k in _DISPLACED), "错简底本")
    require(terms["WB03F.25@14"]["guard"][6]=="身痛" and
            raw["WB03F.25@14"]["guard"][6]=="身病", "身病与身痛条件同案切换")
    require(terms["WB02B.43@5"]["time"]["values"]==[1,2] and
            terms["WB02B.43@6"]["time"]["unit"]=="刻" and
            terms["WB02B.43@6"]["time"]["after_dose"]==2, "新加黄龙汤先后")
    require(terms["WB01I.55@6"]["guard"]==["and","病重",["or",["and","痛止","厥回"],["and","泻止","筋不转"]]],
            "霹雳散或字范围")
    require(items["WB01D.15@4"]["conditions"]==["得汗"] and
            items["WB01D.15@5"]["conditions"]==["不汗"] and
            items["WB01D.15@6"]["conditions"]==["服尽","不汗"] and
            [terms[f"WB01D.15@{j}"]["bind"]["operation"] for j in (4,5,6)]==["stop","repeat","prepare_again"],
            "新加香薷饮先服和再作")
    require(items["WB05C.4@18"]["mode"]=="否定" and
            terms["WB05C.4@21"]["time"]["days"]==1 and
            terms["WB06B.26@8"]["time"]["period"]=="戌" and
            terms["WB06B.26@21"]["time"]["period"]=="巳", "医案时点")
    wet = items["WB06C.6@8"]
    case = next(a for a in research["readings"] if a["id"]=="WBBEnd.wetSweat")
    path = findings["WB06C.branches"]["data"][12]
    require("濕門亦有發汗之條，兼寒者也" in wet["quote"] and
            any("濕門亦有汗之條，兼寒者也" in a["quote"] for a in case["sources"]) and
            wet["object"]=="兼寒" and wet["subject"]=="湿门" and
            path["requires"]==["湿门","兼寒"] and path["options"]==["有发汗之条"] and
            terms[wet["id"]]["bind"]["direction"]=="only_if" and
            terms[wet["id"]]["quantifier"]=="exists", "湿门非空见证")
    quote = "治法允推東垣、錢氏、陳氏、薛氏、葉氏，誠得仲景之心法者也。"
    anchor = items["WB06C.8@48"]
    text = rows[1584]["text"]
    start = text.index(quote)
    require(anchor["start"]<=start and start+len(quote)<=anchor["end"] and
            [items[f"WB06C.8@{j}"]["object"] for j in range(42,47)]==["东垣","钱氏","陈氏","薛氏","叶氏"],
            "疳疾论五家所在片段")
    return dict(original_items=sorted(raw),bound_items=len(terms),premise_items=len(premises),
                joint_members=sum("joint" in b for b in terms.values()),
                wet=dict(source=wet["id"],reading=case["id"],legacy="WB06C.branches",
                         examples=[dict(indicated=True,cold=True), dict(indicated=False,cold=True)],
                         proofs=[LEAN+"damp_nonempty",LEAN+"damp_converse_open",LEAN+"damp_reference"],
                         limit="兼寒限定湿门发汗条。条文例非空，不推患者已发汗或仅有兼寒即可发汗。"),
                correction=dict(source=anchor["id"], start=start, end=start+len(quote),quote=quote,
                          targets=[f"WB06C.8@{j}" for j in range(42,48)],
                          basis="原切片错落在前句反问，推重五家和评论均据紧接的治法允推一段。"))


# 以下对应只限同条各分项同一句，左边是拆分后的观察值，右边是原条件表用语。
# 组合词只标明观察在该项中的位置，不以一个分量替代整个条件。
_CLAUSE_COMPONENTS = {
    "WB02J.8@3":"疟来日晏", "WB02J.21@6":"食则烦热愈加", "WB02J.31@3":"疟来日迟",
    "WB02K.15@3":"表盛里急", "WB02K.15@4":"表盛里急", "WB02K.29@2":"舌色灰黄",
    "WB03A.11@1":["and","已汗","不得汗"], "WB03A.11@2":["and","已下","热不退"],
    "WB03B.1@3":"心中烦", "WB03B.31@4":"手少阴证未罢", "WB03C.3@1":"时欲漱口不欲咽",
    "WB03C.40@2":"呕而咽中伤", "WB03D.15@7":["and","脉右长","脉左沉"],
    "WB03D.39@1":["and","温病愈后","一月至一年"], "WB03D.39@11":"微燥咳或不思食",
    "WB03E.23@3":["or",["and","无寒","但潮热"],"寒热如疟"],
    "WB03F.5@1":"湿久不治", "WB03F.10@1":"湿久", "WB03F.43@2":"脉弦而迟",
    "WB03F.49@4":["or","舌白滑","舌无苔"], "WB03F.49@6":["or","当脐痛","胁下痛"],
    "WB03G.33@1":"久而不愈", "WB03H.34@2":"少腹肛坠", "WB03H.52@1":"左脉细数",
    "WB03H.52@2":"右手脉弦",
}
# 不把既往可有可无、甚则支和论述顺序纳入全部结论的必要条件。
_OPTIONAL = set("""WB02J.36@3 WB02J.36@4 WB02J.36@5 WB02J.36@6 WB02K.43@5
WB03A.3@7 WB03A.3@12 WB03A.3@13 WB03B.15@4 WB03B.31@10 WB03E.7@9 WB03E.7@10
WB03E.23@2 WB03F.25@12 WB03F.25@13 WB03G.17@1 WB03G.38@3 WB03I.2@5""".split())


def _link_observation(loc,it,out,args):
    if out.get("role")!="observation" or loc["key"] in ("WB03C.27","WB03C.32"):
        return
    k=it["id"]
    if k in _OPTIONAL:
        # 非必要观察另按其实际条件记录。“甚则”须有重证，禁倒乱次序不是表现事实。
        if it["mode"]=="禁":
            out.update(role="constraint",quantifier="forall")
        elif it["conditions"]:
            args.update(observations=list(it["conditions"]))
        elif k=="WB03G.38@3":
            out.update(strength="possible")
        return
    # 在已核的条内查找明确列入该支的成分。限本条、同一组，并检查每个对应都能落回原表。
    component=_CLAUSE_COMPONENTS.get(k,it["object"])
    results=[]
    for x in loc["items"]:
        if x["id"] not in out["joint"] or x["relation"] not in ("所用方","治法","辨证","诊断"):
            continue
        group=_GUARDS.get(x["id"], ["and", *x["conditions"]])[1:]
        if x["id"] in ("WB03A.3@14","WB03A.3@15"):
            group=["邪在阳明久羁","身热","面赤","口干","舌燥",*x["conditions"][4:]]
        if isinstance(component,list):
            if component not in group and not (component[0]=="and" and all(c in group for c in component[1:])):
                continue
            slot=component
        else:
            choices=[a for a in group if isinstance(a,str) and component in a]
            if len(choices)!=1:
                continue
            slot=choices[0]
        results.append((x["id"],slot))
    require(results,k)
    # 各支的引用由 joint 给出，不将分项编号加入医学键。
    require(all(slot==results[0][1] for _,slot in results),k)
    out.update(role="premise",joint=[k,*[key for key,_ in results]],
               basis="本项是同条所列判断的前件组成。附原条件词和所在结论，不另断同病各例皆有此候。")
    args.update(premise=results[0][1], component=it["object"])


# 原表有些制法只给出“方剂—制法”二元对应。以下把其中可分出的操作、
# 材料和次序还原为参数。相同动作复用，不把“后纳”视为药已服下。
_PROCESS = {
    "杵为散鲜苇根汤煎":[["杵","散"],["煎","鲜苇根汤"]],
    "梨薄切浸新汲凉水半日":[["薄切","梨"],["浸","新汲凉水"]],
    "先煮栀子数沸后纳香豉":[["煮","栀子","数沸"],["纳","香豉"]],
    "前方去豆豉后加下列药":[["去","豆豉"],["加","本条药列"]],
    "极细末炼老蜜为丸":[["研","极细末"],["为丸","炼老蜜"]],
    "樟脑打成":[["打成","樟脑","伪冰片"]],
    "羚羊角至炙甘草八味捣锉入前汁煎":[["捣锉","所列八味"],["入","前汁"],["煎"]],
    "朴硝硝石提净入前汁微火煎":[["提净","朴硝","硝石"],["入","前汁"],["煎","微火"]],
    "辰砂麝香入煎药拌匀":[["入","辰砂","麝香"],["拌匀"]],
    "安息重汤炖化和诸药成丸":[["重汤炖化","安息"],["和","诸药"],["为丸"]],
    "鲜苇根汤煎去渣":[["煎","鲜苇根汤"],["去渣"]],
    "去老赤皮根须捣膏":[["去","老赤皮","根须"],["捣","膏"]],
    "杵为散":[["杵","散"]], "捣碎":[["捣","碎"]],
    "益母膏和丸小梧桐子大":[["和丸","益母膏","小梧桐子大"]],
    "细末开水和服":[["研","细末"],["和服","开水"]],
    "前方安宫牛黄丸化开调生大黄末":[["化开","安宫牛黄丸"],["调","生大黄末"]],
    "如前":[["依前法","栀子豉汤"]], "蜜丸梧子大":[["和丸","蜜","梧子大"]],
    "绵缠槌碎热汤二合捻取白汁":[["绵缠"],["槌碎"],["加","热汤"],["捻取","白汁"]],
    "前药细末入铜锅火酒化蟾酥丸绿豆大":[["研","细末"],["化","蟾酥","火酒","铜锅"],["入","前末"],["为丸","绿豆大"]],
    "瓦焙干为末":[["焙干","瓦上"],["为末"]], "凉水浸取皮":[["浸","凉水"],["取","皮"]],
    "共为细末和匀":[["研","细末"],["和匀"]], "露一宿":[["露"]],
    "先煮人参白米炮姜令浓":[["煮","人参","白米","炮姜","令浓"]],
    "后调石脂细末和匀":[["调","石脂细末"],["和匀"]], "重汤炖熟":[["重汤炖","熟"]],
    "煮用":[["煮"]], "取汁":[["取","汁"]], "生地晒干":[["晒干","生地"]],
    "酒与砂仁制":[["制","酒","砂仁"]], "九蒸九晒":[["蒸"],["晒"]],
    "如复脉法":[["依前法","复脉汤"]], "先煮三物":[["煮","三物"]],
    "去滓":[["去滓"]], "去渣":[["去渣"]], "纳胶烊尽":[["纳","胶"],["烊尽"]],
    "再纳鸡子黄":[["纳","鸡子黄"]], "纳鸡子黄":[["纳","鸡子黄"]], "再入鸡子黄":[["入","鸡子黄"]],
    "搅匀":[["搅","相得"]], "先煮龟板淡菜得二杯":[["煮","龟板","淡菜"],["取汁"]],
    "入阿胶":[["入","阿胶"]], "上火烊化":[["上火"],["烊化"]], "再冲童便":[["冲","童便"]],
    "先煮参草得六杯":[["煮","参","草"],["取汁"]], "入粳米煮得三杯":[["入","粳米"],["煮"],["取汁"]],
    "熬香":[["熬","香"]], "和匀":[["和","相得"]], "同前甘草汤":[["依前法","甘草汤"]],
    "半夏纳苦酒中":[["纳","半夏","苦酒"]], "鸡子壳置刀环中":[["置","鸡子壳","刀环"]],
    "安火上":[["安置","火上"]], "三沸":[["沸"]], "先煮石膏地黄得五杯":[["煮","石膏","地黄"],["取汁"]],
    "再入余四味":[["入","余四味"]], "入胶饴":[["入","胶饴"]],
    "等分细末":[["等分"],["研","细末"]], "各等分细末":[["等分"],["研","细末"]],
    "神曲糊丸":[["为丸","神曲糊"]], "贰拾分作丸":[["作丸","贰拾分"]],
    "丙火煅炼":[["煅炼","丙火"]], "先煮麻黄减一碗许":[["煮","麻黄"],["减量"]],
    "先煮麻黄":[["煮","麻黄"]], "去上沫":[["去","上沫"]], "去沫":[["去","沫"]],
    "纳诸药":[["纳","诸药"]], "覆被微汗":[["覆被","微汗"]],
    "与巴豆炒":[["炒","巴豆","川楝"]], "巴豆微打破":[["微打破","巴豆"]],
    "炒川楝子":[["炒","川楝子"]], "川楝同前药细末":[["研","川楝","前药","极细末"]],
    "蒸饼丸梧子大":[["为丸","蒸饼","梧子大"]], "浸灰":[["浸","灰"]],
    "俟酒尽一半":[["候","酒尽一半"]], "煮鳖甲":[["煮","鳖甲"]],
    "泛烂如胶漆":[["煮","泛烂如胶漆"]], "绞汁":[["绞取","汁"]],
    "纳诸药煎丸":[["纳","诸药"],["煎"],["为丸"]], "桂制防呆滞":[["制","桂"]],
    "熬膏为丸":[["熬膏"],["为丸"]], "文火细炼三昼夜":[["细炼","文火"]], "再熬六昼夜":[["熬"]],
    "陆续合一锅":[["陆续合","一锅"]], "炼膏":[["煎炼","膏"]], "末下三胶":[["下","三胶"]],
    "合蜜和匀":[["合","蜜"],["和匀"]], "茯苓白芍莲子芡实细末":[["研","茯苓","白芍","莲子","芡实","细末"]],
    "合膏为丸":[["合膏"],["为丸"]], "同熬膏":[["同熬","膏"]], "醋煮大黄":[["煮","大黄","醋"]],
    "九制去苦寒":[["制","去苦寒"]], "炼九日以合纯一":[["炼","合纯一"]],
    "炼蜜为丸":[["炼蜜"],["为丸"]], "蒺藜洋参熬膏法丸":[["熬膏","蒺藜","洋参"],["为丸"]],
    "如专翕膏法":[["依前法","专翕膏"]], "文火次第煎炼取汁":[["煎炼","文火"],["取汁"]],
    "另入一净锅":[["另入","净锅"]], "细炼九昼夜成膏":[["细炼","成膏"]],
    "后下胶蜜":[["下","胶","蜜"]], "和前膏为丸":[["和","前膏"],["为丸"]],
    "取气不用质":[["取","气"],["不用","质"]], "烘干为末":[["烘干"],["为末"]],
    "作肉团数枚":[["作团","牛肉","数枚"]], "蒸熟":[["蒸","熟"]],
    "烧灰存性":[["烧灰","存性"]],
}

# 原句有明确先后次序的连续步骤。只连明示步骤，不把“或”“若”变成必经步骤。
_CHAINS = {
    "WB01C.23":(1,2), "WB01C.24":(1,3), "WB02A.9":(1,2,3,4,5),
    "WB02F.9":(1,2,3), "WB02K.42":(1,2,3,4), "WB03B.5":(1,2,3,4,5,6,7),
    "WB03B.23":(1,2,3,4,5,6,7,8), "WB03B.28":(1,2,3,4,5),
    "WB03C.25":(1,2,3,4,5,6), "WB03C.31":(2,3,4,5,6,7,8),
    "WB03C.44":(2,3,4,5,6), "WB03D.5":(1,2,3,4,5), "WB03D.38":(1,2,3,4,5),
    "WB03F.30":(1,2,3,4), "WB03F.35":(1,2,3,4,5,6),
    "WB03F.64":(1,2,3,4,5,6,7), "WB03G.26":(4,5,6,7,8,9,10),
    "WB03I.7":(6,7,8,9,10,11,12,14), "WB05C.18":(6,7,8,9,18),
}


def _process(loc,it,out,args):
    s,r,v,k=(it[t] for t in ("subject","relation","object","id"))
    line=loc["key"]
    seq=int(k.split("@")[1])
    chain=_CHAINS.get(line,())
    if seq in chain:
        # 两种材料并列时共用序位，不规定加入或滤除二者的先后。
        simultaneous=(line in ("WB03C.31","WB03F.64") and seq>=6)
        args.update(step_index=chain.index(seq)+1-int(simultaneous),process_subject=s)
        out.setdefault("joint",[line+"@"+str(n) for n in chain])
        out.setdefault("role","step")
    if r in ("制法","煎法"):
        if v in _PROCESS:
            args.update(operations=_PROCESS[v])
        elif re.fullmatch("(共为|共研|杵|研)?(极细|细|粗)末",v):
            args.update(product="末",texture=v.removeprefix("共为").removeprefix("共研").lstrip("杵研")[:-1])
        if k=="WB01B.34@1":
            args.update(quantity=dict(dimension="count",unit="枚",numerator=1,denominator=1),
                        duration=dict(unit="日",numerator=1,denominator=2))
        elif k=="WB01C.30@1":
            args.update(yield_count=100,unit="丸")
        elif k=="WB02G.30@1":
            args.update(liquid="热汤",quantity=dict(dimension="capacity",unit="合",numerator=2,denominator=1))
        elif k=="WB02B.52@1":
            args.update(components=[["安宫牛黄丸",2,"丸"],["生大黄末",3,"钱"]])
        elif k=="WB02G.34@1":
            args.update(components=[["蟾酥",8,"钱"],["火酒",1,"小杯"]])
        elif k=="WB03A.21@14":
            args.update(repetitions={"蒸":9,"晒":9})
        elif k=="WB03F.14@5":
            args.update(amount_text="贰拾分",value=20,unit="分",conversion=None)
        elif k=="WB03G.26@6":
            args.update(depleted_fraction=[1,2],liquid="酒")
        elif k in ("WB03B.23@2","WB03C.25@2","WB03C.25@4","WB03D.5@2"):
            args.update(yield_count={"WB03B.23@2":2,"WB03C.25@2":6,"WB03C.25@4":3,"WB03D.5@2":5}[k],unit="杯")
        elif k in ("WB03I.7@6","WB03I.7@8","WB05C.18@8","WB05C.12@32","WB02J.35@3"):
            duration={"WB03I.7@6":[3,"昼夜"],"WB03I.7@8":[6,"昼夜"],"WB05C.18@8":[9,"昼夜"],
                      "WB05C.12@32":[9,"日"],"WB02J.35@3":[1,"宿"]}[k]
            args.update(duration=dict(value=duration[0],unit=duration[1]))
        elif k=="WB03F.30@2":
            args.update(reduction=dict(value=1,unit="碗",approximate=True))
        elif k in ("WB03C.44@5","WB05C.12@31"):
            args["repetitions"]={"沸":3} if k=="WB03C.44@5" else {"制":9}
    if k=="WB02A.9@2":
        args.update(first_materials=["枳实","厚朴"])
    if k=="WB02C.39@2":
        args.update(first_materials=["茵陈"],water_reduction=[1,2])
    if k in ("WB02F.9@2","WB02F.9@3"):
        args.update(materials=["通草"] if seq==2 else ["余药"], yield_count=8 if seq==2 else 3, unit="杯")
    if k=="WB03F.35@3":
        args.update(reduction=dict(value=2,unit="杯"))
    if k.startswith("WB01C.9@") and seq in (1,3,5,7):
        out.update(joint=[k,line+"@"+str(seq+1)],role="member")
        args.update(base="银翘散",amount=loc["items"][seq]["object"],amount_includes_base=seq==7)
    if r in ("煮取","煎取","用水","煎液"):
        if m:=re.fullmatch("(八分|浓煎|甘澜水|急流水)?([两二三八十])(杯|碗|小杯)(半)?",v):
            value=2 if m[2]=="两" else _N[m[2]]
            args.update(quantity=dict(unit=m[3],dimension="vessel",
                                      numerator=value*2+1 if m[4] else value,denominator=2 if m[4] else 1))
            if m[1]=="八分":
                args.update(qualifier="八分",additional_water=False)
            if m[1] in ("甘澜水","急流水"):
                args.update(liquid=m[1])


def _numbers_and_order(it,out,args):
    s,r,v,k=(it[t] for t in ("subject","relation","object","id"))
    if k=="WB02G.17@4":
        args.update(material="桂枝",amount_includes_base=True,
                    quantity=dict(unit="两",dimension="mass",numerator=2,denominator=1))
    if k in ("WB02I.22@6","WB02I.22@7"):
        args.update(cardinality=35 if k.endswith("@6") else 12,unit="条" if k.endswith("@6") else "方",
                    counted_by="吴瑭",local_numbering=False)
    if k in ("WB04C.2@7","WB04C.2@9","WB04C.2@10"):
        args["products"]={"WB04C.2@7":[[6,6,36]],"WB04C.2@9":[[1,3,3],[3,3,9],[9,9,81]],
                          "WB04C.2@10":[[36,36,1296]]}[k]
    if k in ("WB04C.12@39","WB04C.12@53","WB04C.12@58"):
        a,b={"WB04C.12@39":(7,8),"WB04C.12@53":(2,3),"WB04C.12@58":(9,11)}[k]
        args.update(visible=a,hidden=b)
    if k in ("WB03G.23@29","WB03G.23@30"):
        args.update(days=5 if k.endswith("@29") else 15,cycles=1 if k.endswith("@29") else 3,cycle_unit="元")
    if k in ("WB02D.9@8","WB02D.9@9"):
        args.update(denominator=10,numerators=[8,9] if k.endswith("@8") else [1,2],
                    exact_ratio=False)
    if k in ("WB01I.3@6","WB01I.3@8"):
        args.update(comparison="greater_than",days=60 if k.endswith("@6") else 72,period=s)
    if k in ("WB01E.4@5","WB01E.4@6"):
        out.update(time=dict(op="before" if k.endswith("@5") else "after",event="夏至",scope="year"))
        args.update(time_role="guard")
    if k in ("WB03D.43@7","WB03D.43@8"):
        out.update(time=dict(op="day_choice" if k.endswith("@7") else "day_in",
                             days=[3,5] if k.endswith("@7") else [7,8],scope="course"),
                   basis="轻者三、五日按原标点取两个日数，不补第四日。重者另列七、八日。")
        args.update(time_role="result",outcome="解")
    if k in ("WB03G.23@25","WB03G.23@34"):
        args.update(endpoint="十五日" if k.endswith("@25") else "月尽",time_role="result")
    if k=="WB03I.7@19":
        args.update(duration=dict(value=1,unit="年"))
    if r=="时序":
        if v in ("受病之初","仅初起"):
            args.update(phase="onset",exclusive=v.startswith("仅"))
        if v in ("夏秋之间","冬令","夏令","多见秋月","四时皆可","寄旺四时","暑月最多"):
            args.update(seasons={"夏秋之间":["夏","秋"],"冬令":["冬"],"夏令":["夏"],
                        "多见秋月":["秋"],"暑月最多":["暑月"]}.get(v,["春","夏","秋","冬"]))
        if v in ("先入心","先用","先微温"):
            args.update(stage="initial",event=v[1:])
        if v in ("一感即痉","产下即服","外感已即复虚"):
            args.update(immediate_after=v.split("即")[0],event=v.split("即")[1])
        if v=="令初微令末盛":
            args.update(phases=[["初","微"],["末","盛"]])
        if v=="孕九月后":
            args.update(months=9,relative_to="孕",relation="after")
        if v=="休数日乃作":
            args.update(ordered_events=["休","再作"],gap=dict(unit="日",exact=False))
        if v=="至相应年月日时复发":
            args.update(recurrence_axes=["年","月","日","时"])
    if k=="WB01C.33@14":
        args.update(cardinality=3,unit="等")
    if k in ("WB06C.6@14","WB06D.2@4","WB06D.8@1","WB06D.14@18","WB04C.2@12"):
        args.update(exact_count=False)
        if v=="约三":args.update(estimate=3)
        if v=="古来不下数十":args.update(comparison="at_least", magnitude="数十")
        if v=="无穷":args.update(finite_bound=False)
    if k in ("WB01I.46@7","WB01I.46@8"):
        args.update(duration_class="brief" if k.endswith("@7") else "extended",exact_duration=False)
    if r=="时序" and k in ("WB02J.20@21","WB03E.16@1"):
        out.update(predicate="movement",basis="上逆与来复于下分别限定方向和处所，不充当时间长度。")
        args.update(direction="上" if k.startswith("WB02") else "下")
    if k=="WB02K.25@4":
        args.update(recurrence=["痛","便"])
    if k=="WB03H.46@8":
        args.update(alternating=["作","辍"])
    if k in ("WB03C.1@1","WB03C.2@12","WB03G.29@2","WB05A.7@1","WB06D.8@3"):
        args.update(duration_class="brief" if k in ("WB03C.2@12","WB06D.8@3") else "prolonged",
                    exact_duration=False)
    if k=="WB04A.9@7":
        args.update(calendar_marker="大寒")
    if k=="WB04A.11@27":
        args.update(start_period="汉",continuing=True)
    if k=="WB04B.2@4":
        args.update(predecessor="厥阴",successor="少阳",immediate=True)
    if k=="WB04C.8@7":
        args.update(ordered_events=["愈","阳气暴复"])
    if k=="WB05B.4@2":
        args.update(priority="末",scope="杂病")
    if k.startswith("WB06B.7@") and v in ("风之正令","阳气发泄之候","君火主气"):
        out.update(joint=["WB06B.7@1","WB06B.7@2","WB06B.7@3"],role="context")
        args.update(seasonal_context=["风之正令","阳气发泄之候","君火主气"])
    if k=="WB06D.2@32":
        args.update(coincident=["君火","相火"],event="加临")


# 这里的“位于”表示方中角色。其余确系器官、部位的二元关系保留直接表示。
_FORM_ROLES = {
    "WB02B.11":"增液汤","WB02C.40":"茵陈蒿汤","WB02E.20":"紫雪丹",
    "WB02F.24":"四苓加木瓜厚朴草果汤","WB02F.36":"椒附白通汤","WB02G.2":"理中汤",
}
_REFERRED = {
    "WB02L.3@1":["五汁饮"],"WB02L.13@1":["玉女煎"],"WB03D.33@1":["桂枝汤"],
    "WB03D.41@1":["五汁饮"],"WB03D.41@2":["牛乳饮"],"WB03D.42@1":["益胃汤"],
    "WB03H.20@1":["桃花汤","桃花粥"],"WB03I.4@1":["三甲复脉汤"],
    "WB03I.4@2":["小定风珠","大定风珠"],
}
_ROUTES = {
    "WB00B.33@23":["喉咙","舌本"], "WB00B.33@35":["目内眦","颧","足太阳"],
    "WB00B.33@45":["耳前","客主人前","颊","目锐眦","足少阳"],
    "WB00C.14@4":["跟","腨内"],"WB00C.14@10":["巅","脑","项"],
    "WB00C.14@14":["小指下","足心涌泉"],"WB02J.5@8":["血脉","毛窍"],
    "WB03C.28@8":["心","胸中"],"WB03F.37@12":["胃","脾"],
    "WB03F.42@52":["心","肺"],"WB03F.42@53":["肺系","喉"],
    "WB03G.3@9":["肺","肛门"],"WB06E.4@55":["肺","心"],
}


def _role_scope(it,out,args):
    s,r,v,k=(it[t] for t in ("subject","relation","object","id"))
    line=k.split("@")[0]
    if r=="位于" and line in _FORM_ROLES and v in ("君","佐","臣","使","反佐","紫雪丹中君药","胃守药","脾守药"):
        out.update(predicate="recipe_role",basis="方论所列君臣佐使及守药是该方中的角色，不能作为解剖部位。")
        args.update(prescription=_FORM_ROLES[line],material=s,role="君" if v=="紫雪丹中君药" else v)
    if k=="WB01D.19@1":
        out.update(predicate="comparison",basis="上文差异所在指是否已经发汗，不指解剖位置。")
        args.update(comparison_parameter="已发汗")
    if k in _REFERRED:
        args.update(reference_candidates=_REFERRED[k],same_recipe_assumed=False)
        if k=="WB03D.33@1":
            args.update(override_equal_amounts=["桂枝","芍药"])
    if k in ("WB02J.3@1","WB02K.28@1","WB03H.51@1"):
        args.update(reference_direction="prior", exact_formula_undetermined=True)
    if k in _ROUTES:
        args.update(ordered_sites=_ROUTES[k])
    if k in ("WB02A.5@9","WB02A.5@11","WB02A.5@13","WB02A.5@15","WB02A.5@16"):
        first,second=v.split("至")
        args.update(origin=first,destination=second)
    if k in ("WB02A.5@24","WB02A.5@25"):
        args.update(origin=s[:-1],destination=v[:2],organs=list(v[2:]))
    if k in ("WB02B.20@1","WB02B.20@2","WB02B.20@3"):
        args.update(ordered_events={"WB02B.20@1":["下","还表"],"WB02B.20@2":["上极","下"],
                                    "WB02B.20@3":["下极","上"]}[k])
    if k=="WB06C.6@55":
        args.update(direction="only_if",target="麻黄发汗",requires="去节")
    if k=="WB01C.7@5":
        args.update(material="元参",factor=[2,1],final_quantity=[1,"两"],source_amount_specified=False)
    if k=="WB01B.7@5":
        args.update(additions=[["元参",2,"钱"],["犀角",1,"钱"]])
    if k=="WB01G.20@3":
        args.update(added_liquid="荷叶汁",amount_choices=[2,3],unit="茶匙")
    if k=="WB05C.10@1":
        args.update(months=[5,6],operator="or")
    if k=="WB06B.29@31":
        args.update(amount_choices=[4,5],unit="钱",per="日")
    if k=="WB06B.29@32":
        args.update(portions=2)
    if k=="WB02B.40@15":
        args.update(pulse_site="左尺",not_site="左寸",target="小肠")
    if k in ("WB01D.3@25","WB01D.3@26"):
        args.update(side="右" if k.endswith("@25") else "左",quality="大",only=k.endswith("@25"))
    if r=="命名" and k not in ("WB02I.35@9","WB06B.3@12","WB06B.3@13"):
        out.update(predicate="naming_rationale",basis="本句说明立名缘由，宾项不是另一名称。")
    if k in ("WB06B.3@12","WB06B.3@13"):
        out.update(predicate="naming_basis",basis="不以此药立名，不能据此否定它在方中。")
    if k=="WB02A.5@6":
        args.update(origin="足经",excluded_destination="手经")
    if k=="WB00A.9@7":
        args.update(exclusions=["温毒","暑温","湿温"],exhaustive=False)
    if k=="WB00A.17@3":
        args.update(members=["识证不真","有方无法"])
    if k=="WB00B.8@31":
        args.update(restricted_to="摇动其精的人事",direction="member_to_collection")
        out["quantifier"]="forall"
    if k in ("WB00B.33@36","WB00B.33@47"):
        family="太阳" if k.endswith("@36") else "少阳"
        args.update(intersection=["手"+family,"足"+family])
    if k=="WB00C.25@3":
        args.update(group=["金","水"],material_affected="津液",organ_count=2)
    if k=="WB01A.13@24":
        args.update(expected=["微汗","寒解","热解"])
    if k=="WB01C.19@8":
        args.update(populations=["大人","小儿"],restriction="因热")
    if k=="WB01H.6@5":
        args.update(cups_prepared=3,affected_positions=[2,3])
    if k in ("WB01I.56@33","WB01I.56@34"):
        args.update(route_stages=([["脏真"],["别络","大络"],["筋经","经络"],["皮毛"]]
                    if k.endswith("@33") else [["脏络","腑络"],["六腑"],["九窍"]]))
        out.update(joint=["WB01I.56@33","WB01I.56@34"],role="parallel_route")
    if k=="WB02A.12@5":
        out.update(conditions=["逐邪外出"],basis="逐邪外出则愈，限定促脉本证的预期结果。")
    if k=="WB02D.13@14":
        args.update(days=100,outcome="死",time_role="result")
    if k=="WB02F.32@1":
        args.update(channels=["足少阴","足厥阴"])
    if k=="WB02G.19@16":
        args.update(features=["欲吐不吐","欲利不利","腹痛"])
    if k=="WB02K.10@14":
        args.update(boundaries=[["小肠","末"],["大肠","始"]])
    if k in ("WB03G.27@12","WB03G.27@13"):
        args.update(location="络中",division="气分" if k.endswith("@12") else "血分",
                    exclusive=k.endswith("@13"))
    if k=="WB03H.46@1":
        args.update(recurrent=True,order=["止","复作"])
    if k=="WB04A.9@59":
        args.update(path=["南","西","北","东"],initial_period="早")
    if k=="WB04B.9@30":
        args.update(members=["痔疮","疝","瘕","疳疾","外感遗邪"],collective_name="𤺏")
    if k=="WB06C.8@38":
        args.update(parallel_changes=[["腹满","日增"],["肢体","愈瘦"]])


# 这里补的是实际改变规则适用范围的限定。保留每条的原语气及校读分支。
def _review_scope(loc,it,out,args):
    line=loc["key"]
    k=it["id"]
    j=int(k.split("@")[1])
    if k in ("WB03A.8@4","WB03A.18@2"):
        require("藏精" in it["quote"] and it["object"]=="藏精",k)
        organ="脏" if k=="WB03A.8@4" else "肾"
        out.update(subject=organ,relation="藏",predicate="property",object="精",
                   basis="脏者藏也、藏精者也说脏的所藏。少阴藏精紧接下焦少阴厥阴、乙癸同源，取肾义，不作药效。")
        for name in ("bearer","role","content","action","target","material"):
            args.pop(name,None)
        args.update(organ=organ,stored="精",source_term_text=it["subject"],direction="forward")
    if k=="WB03H.2@2":
        require("久痢無他證，而且能飲食如故，知其病之未傷臟真胃土，而在腸中也" in loc["text"],k)
        out.update(conditions=list(loc["items"][0]["conditions"]),joint=["WB03H.2@1",k],
                   basis="第六十三条注文以知其病之总领两项，未伤脏真胃土与病在肠中都以无他证且饮食如故为据。")
    if k=="WB02D.1@2":
        out.update(conditions=list(loc["items"][0]["conditions"]),joint=["WB02D.1@1",k],
                   basis="第二十九条甘苦合化与冬地三黄汤同承实证未剧等四项。原表实未剧在此为同句省称。")
    if line in ("WB02J.48","WB02J.49") and j in (3,4):
        args.update(patient_class="少阳疟",prescription="小柴胡汤",removed=["半夏"],added=["栝蒌根"])
        out["basis"]="第八十四条正文及注，渴甚加减均在小柴胡汤中；少阳疟是病名。"
    if line=="WB02J.49" and j in (2,3,4,7,9,10,12,13,14):
        require("少陽瘧如傷寒少陽證" in loc["text"] and "脈弦遲則寒更重" in loc["text"],k)
        guards=["如伤寒少阳证"]
        if j in (3,4):guards+=["内躁","渴甚"]
        if j>=7:guards.append("脉弦迟")
        if j>=9:guards.insert(0,"少阳疟")
        out.update(conditions=guards,basis="第八十四条注承少阳疟如伤寒少阳证。若内躁渴甚与脉弦迟分别限定两种加减；由中达外等语紧接加干姜、陈皮。")
        if j>=9:
            args.update(patient_class="少阳疟",prescription="小柴胡汤",added=["干姜","陈皮"])
            out["joint"]=["WB02J.48@5",line+"@7",*[line+"@"+str(i) for i in range(9,15)]]
    if line=="WB03C.17" and j in (6,7):
        out.update(guard=["and","下焦虚寒",*(
            ["不下利"] if j==6 else [["or","下利稀水","便脓血"]])],
            joint=["WB03C.16@3","WB03C.17@5","WB03C.17@6","WB03C.17@7"],
            basis="温补承下焦空虚则寒。即不下利和况又下利对举，后一支稀水、脓血依本条正文或字分列。")
    if line=="WB05A.9" and 11<=j<=14:
        out.update(attribution="reported_observation",attributed_to="吴瑭",role="report",
                   quantifier="instance",joint=[line+"@"+str(i) for i in range(9,16)],
                   basis="余每用承本脏自病的产后痉厥，末言浅深次第临时斟酌，不能推出数方同时投或每位产妇都用。")
        args.update(clinical_context="产后本脏自病痉厥",frequency="每用",joint_use_required=False)
    if line=="WB06B.22" and 13<=j<=16:
        out.update(conditions=["内伤饮食痉","虚寒甚"],joint=[line+"@"+str(i) for i in range(12,18)],
                   basis="理中加味承本条虚寒甚，之类为举例。因他病伤寒凉药者亦同此例另记，未断所有用理中者都须兼用四味。")
        args.update(prescription="理中",patient_class="内伤饮食痉",joint_use_required=False)
    if line=="WB03F.30" and j==6:
        out.update(time=dict(op="after",event="去滓",scope="recipe"),
                   basis="方后煮取三碗，去滓后温服一碗。得效缓后服与不知再服各另列。")
        args.update(prescription="小青龙汤",time_role="step",temperature="温",
                    quantity=dict(dimension="vessel",unit="碗",numerator=1,denominator=1))
    if k=="WB00C.8@7":
        require("凡實痛，皆邪正相爭" in it["quote"],k)
        out.update(quantifier="forall",basis="原病篇第十一条注以凡、皆说实痛的通则。卒心痛归热争是随后举例，不能反推凡实痛皆热争。")
        args.update(restricted_to="实痛",mechanism="邪正相争",direction="forward")
    if k=="WB03F.6@15":
        require("凡子皆達下焦" in it["quote"],k)
        out.update(quantifier="forall",basis="鹿附汤方论以草果为例，凡子皆达下焦限于此处所称子类药物，不是所有同字的名物。")
        args.update(restricted_to="子类药物",destination="下焦",example="草果")
    if k in ("WB01A.7@1","WB01A.7@2","WB01A.8@3","WB01A.8@25","WB04B.11@2","WB04B.11@3"):
        out.update(time=dict(op="phase",phase="始病",scope="course"),time_role="result",
                   basis="始、起均为起病定位。第二条在手太阴承始于上焦。只由病名推起点，不推后来始终在此。")
        args.update(time_role="result",location_kind="region" if k=="WB01A.7@1" else "channel")
        if k.startswith("WB01A.7@"):
            out["quantifier"]="forall"
    if line=="WB02A.5" and j in (23,24,25):
        a,b={23:("肺病逆传","心包"),24:("上焦病不治","中焦"),25:("中焦病不治","下焦")}[j]
        out.update(time=dict(op="before",first=a,second=b,scope="course"),time_role="result",
                   basis="传入只给严格先后，未给相隔日数。肺病逆传为另一支，原本的逆传与不治前件各自保留。")
        args.update(first_event=a,second_event=b,time_role="result",delayed=True)
    if k=="WB02B.2@1":
        args.update(simultaneous_sites=["上焦","中焦阳明"],upper_cleared=False,
                    entered="中焦阳明",scope="same_observation")
    if line=="WB02K.11" and j in (12,13,14,15):
        action=it["object"]
        require("可汗則汗，可下則下，可清則清，可補則補" in loc["text"] and
                it["conditions"]==["可"+action],k)
        out.update(subject="痢疾",basis="第八十七条注论倪氏痢门四禁。吴瑭是说话人；可字要求先辨本例是否可施，不由此句取得许可。")
        args.update(patient_class="痢疾",requires_prior_eligibility=True)
    if line=="WB02A.17" and j in (2,4,5):
        require("指首條所列陽明證" in loc["text"] and "諸證悉有" in loc["text"],k)
        out.update(subject="阳明温病",conditions=["诸证悉有而微","脉不浮"],
                   joint=[k,"WB02A.16@1","WB02A.16@2"],
                   basis="中焦第三条注承诸证悉有而微、脉不浮者。阳明证据本注回指首条，所说下法限小承气微和。")
        if j!=5:args.update(patient_class="阳明温病")
        args.update(prescription="小承气汤",degree="微和")
    if k=="WB02A.20@2":
        out.update(subject="阳明温病",conditions=[*loc["items"][0]["conditions"],"已与牛黄丸","不大便"],
                   time=dict(op="after",event="与牛黄丸",scope="course"),
                   basis="第五条及注先与牛黄丸，服后仍不大便才再与调胃承气；前句所列条件保留。")
        args.update(patient_class="阳明温病",prior_prescription="牛黄丸",time_role="history")
    if k=="WB02C.36@2":
        out.update(subject="阳明温病",conditions=["不甚渴","腹不满","胃不甚实"],
                   joint=[k,"WB02C.29@1","WB02C.36@1"],
                   basis="第二十八条自注回看第二十七条。保留明示鉴别条件，‘上条’指前述阳明温病，非任意同名上条。")
        args.update(patient_class="阳明温病",comparison="阳明温病发黄",reference="前述发黄支")
    if k=="WB01A.13@11":
        out.update(conditions=["恶风寒"],joint=[k,"WB01A.13@12","WB01A.13@22","WB01A.13@23"],
                   basis="据 WBA.97.b 取同注前后互释。初起原可用之承后文恶风寒者、内热外寒的解肌说。另读只限初起留作对照。")
        args.update(indication="解肌", exterior="外有风寒")
    if line=="WB06B.25" and (14<=j<=21 or 24<=j<=28):
        common=["发热","面时青时赤","梦中呓语","手足蠕动","细询病家确有所见"]
        if j>=24:
            require(it["conditions"][0]=="确有惊吓",k)
            common.extend(it["conditions"][1:])
        out.update(conditions=common,
                   joint=[line+"@"+str(n) for n in (*range(8,22),*range(24,29),31,32,33)],
                   basis="客忤痉正文先列所见，或有汗或无汗皆可，方后仍要求细询确情。加减均限该例。")
        args.update(sweat_required=j>=26,prescription="复脉汤",
                    removed=["参","桂","姜","枣"],added=["丹参","丹皮","犀角"])
    if k=="WB06B.14@21":
        args.update(added=["钩藤","丹皮","羚羊角"])
        out.update(joint=[line+"@"+str(n) for n in (21,22,23,24)],
                   basis="暑痉段明言清营汤加钩藤、丹皮、羚羊角，只在神识不清支。即用是处置时机。",
                   time_role="result")
        args["time_role"]="result"
    if line=="WB02K.7" and j in (21,24,25,26):
        a,b={21:("滞","利"),24:("利","滞"),25:("滞","疟"),26:("疟","滞")}[j]
        require(it["time"]=="先"+a+"后"+b,k)
        out.update(time=dict(op="before",first=a,second=b,scope="episode"),time_role="guard",
                   quantifier="forall",basis="中焦第八十六条以滞、利或疟的先后判易治难治。先后是所给条件，不能从滞下反推四种病程同时出现。")
        args.update(first_event=a,second_event=b,time_role="guard")
    if line=="WB01F.2":
        common=loc["items"][0]["conditions"]
        if j in (2,3,4,5,6,7,8):
            out.update(subject="湿温",conditions=[*common,*it["conditions"]],
                       basis="上焦第四十三条先列脉证再命名。状若阴虚、病难速已、误治结果与三仁汤均承该条所列证候。")
            args.update(shared_course=True)
            if j==3:args["from_state"]="湿温"
            if j==8:
                out["time"]=dict(op="season_in",seasons=["长夏","深秋","冬日"],scope="course")
                args.update(patient_class="湿温",same_method=True)
    if line=="WB02H.51":
        common=loc["items"][0]["conditions"]
        require(common==loc["items"][1]["conditions"] and "汗出熱解，繼而復熱" in loc["text"],line)
        if 3<=j<=6:
            out.update(subject="湿温",conditions=[*common,*it["conditions"]],
                       basis="中焦第六十三条名下同一内外湿合之证。误认、徒清热、徒祛湿各有附加条件，末方不以先犯误治为前提。")
            if j==6:args["patient_class"]="湿温"
            if j in (4,5):args["bearer"]="湿温"
        out.update(joint=[x["id"] for x in loc["items"]],role="result")
        args.update(shared_course=True,ordered_events=["汗出热解","复热"],time_role="guard")
        out["time"]=dict(op="before",first="汗出热解",second="复热",scope="episode")
    if k=="WB02C.29@2":
        out.update(predicate="prescribed",subject="阳明温病",
                   conditions=[*loc["items"][0]["conditions"],"已发黄"],
                   basis="中焦第二十七条由必发黄转言黄者。栀子柏皮汤须本条病者已经发黄，不能把预后直接作观察。",
                   role="result",joint=["WB02C.29@1",k])
        args.update(patient_class="阳明温病",requires_observation="已发黄",forecast_is_evidence=False)
    if line=="WB02I.22" and 21<=j<=28:
        out.update(conditions=["疸病",*it["conditions"]],
                   basis="承本段即以黄疸一证而言、治有不紊之法。酒客等分支不适用于未给疸病的其他病者。")
    if k=="WB01D.12@1":
        out.update(exceptions=["暑病","湿温"],basis="暑温第二十四条注紧接暑病不忌和下文湿温论中不惟不忌辛温。")
    if line=="WB01D.17" and j in (8,9,10):
        out.update(exceptions=["暑温","湿温"],basis="暑温第二十五条注若暑温、湿温则又不然，限其前发汗、辛温和辛凉解肌所论治法。")
    if line=="WB04A.3" and j in (17,18,19):
        out.update(conditions=[*loc["items"][15]["conditions"],*it["conditions"]],
                   basis="汗论此支承阳气有余、阴精不足、为温热所烁。止其自出之汗另须汗自出，养阴不另加汗出。")
    if line=="WB05B.10" and j in (2,3):
        require("當歸、川芎，為產後要藥" in loc["text"] and "血虛而熱者斷不可用" in loc["text"],k)
        out.update(predicate="treatment",subject="产后",relation="用药",object="用当归、川芎",
                   conditions=["血寒","滞"] if j==2 else ["血虚","热"],
                   basis="产后所论药为当归、川芎。血寒而滞与血虚而热是两项适用条件，后者不作方名。")
        args.update(patient_class="产后",action="用当归、川芎",materials=["当归","川芎"])
        if j==2:
            args.update(only_if=["血寒","滞"])
            args.pop("judgment",None)
            args.pop("restriction",None)
        else:
            args["prescription"]=None
    if line=="WB05C.12":
        if j in (8,9,10,11):
            out.update(conditions=["每三月殒胎",*it["conditions"]],
                       basis="保胎论二本段先限定每殒胎必三月者。轻重两支都在这一论域，重者括注另明既往次数。")
            if j in (10,11):
                out["conditions"].append("曾殒胎三次或曾殒胎四次")
                args.update(previous_losses=[3,4])
            if j==11:
                args.update(outcome_scope="永不堕胎",speaker="吴瑭")
        if j in (20,21):
            # 以同一人反复成胎、殒胎为序，不把先后逆向强加到同一对事件。
            out.update(time=dict(op="before",first="成胎" if j==20 else "堕胎",
                                 second="堕胎" if j==20 else "成胎",
                                 first_occurrence=0,second_occurrence=0 if j==20 else 1,scope="course"),
                       joint=[line+"@20",line+"@21"],role="sequence",
                       basis="速成速堕，速堕速成承下文一年内反复之说。取成胎、堕胎、再次成胎三个事件，不补日数。")
            args.update(ordered_events=["成胎","堕胎","成胎"],event_pair=[j-20,j-19],time_role="result")
    if line=="WB04C.8":
        if j in (9,10,19,20,21,22,23):
            conditions=["风温或温热","愈后阳气暴复","阴仍亏"]
            out.update(conditions=conditions,basis="据风温、温热气复论的若字及愈后阳气暴复、阴尚亏歉之至。引仲景的腰上腰下肿和吴又可静养说各依原署。")
        if j in (19,20,21,22,23):
            out.update(exceptions=["暑温","湿温"],joint=[line+"@"+str(n) for n in range(19,24)],
                       role="report",quantifier="instance",attribution="reported_observation",
                       attributed_to="吴瑭")
            out["basis"]+="余治是证至千治千得属吴氏所述治验，末句暑温、湿温不在此例至少限定本治验。"
            args.update(reported_treatment="复脉汤重加甘草",shared_course=True)
            if j==20:
                args.update(prescription="复脉汤",material="甘草",operation="重加")
    if (line=="WB01I.24" and j<=34 or line=="WB05C.2" and 6<=j<=22 or
            line=="WB05C.4" and 5<=j<=31 or line=="WB06B.26" and j<=21):
        case={"WB01I.24":"车某","WB05C.2":"死胎不下案妇人","WB05C.4":"所治妇人","WB06B.26":"吴瑭之子"}[line]
        out.update(quantifier="instance",attribution="reported_observation",attributed_to="吴瑭")
        out["basis"]=out.get("basis","")+"本段为吴氏叙述的单一医案，保留案内判断的语气，不推广为同病通则。"
        args.update(case_subject=case,shared_course=True)
    if k=="WB05C.12@39":
        out.update(quantifier="instance",strength="typical",attribution="reported_observation",
                   attributed_to="吴瑭",basis="获效多矣为吴氏自述频度，不能推出每例皆然。")
    if it["layer"]=="方文" and it["speaker"]!="吴瑭":
        out.update(attribution="cited_recipe",attributed_to=it["speaker"],
                   basis="原方与煎服、方后说明按本段所署来源保留，不把转引作吴氏亲验。")
    if line=="WB02G.8" and j in (3,4,5) or line=="WB03F.44" and 9<=j<=23 and j!=19:
        args.update(provenance="吴瑭治验")
        out["basis"]="依此条非仲景原文、余治验也或此证系余治验，保留吴氏明确所作判断及原有强度。"
