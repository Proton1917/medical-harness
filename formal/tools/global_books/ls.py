"""《灵枢》分书迁移及《内经》《难经》公用的分项核查。"""
import re
from collections import Counter
from fractions import Fraction

from . import ls_limits

_NS = "MedicalHarness.Global.Books.LS."


def _require(ok, key):
    if not ok:
        raise ValueError(f"原文、前提或证明结果不符 {key}")


def _item(loc, subject, relation, obj, mode="陈述", conditions=(), time=""):
    target = subject, relation, obj, mode, list(conditions), [], time
    fields = "subject relation object mode conditions exceptions time".split()
    hits = [i for i in loc["items"] if tuple(i[k] for k in fields) == target]
    _require(len(hits) == 1, (loc["key"], target))
    return hits[0]["id"]


def _amounts(lines, findings):
    # 仅就数量对齐血与气，太阴、厥阴不互换。原词留在旧表，分项号按读回结果给出。
    forms = {"多血少氣": (True, False), "多氣少血": (False, True), "多血多氣": (True, True)}
    old = findings["LS78.amounts"]["data"]
    rows = []
    for chapter, line, table in [("五音五味", 2733, "chapter65"), ("九针论", 2849, "chapter78")]:
        loc = lines[line]
        for raw, value in old[table]:
            channel = raw.replace("陽", "阳").replace("陰", "阴")
            _require(raw + ("常" if line == 2733 else "") + value in loc["text"], loc["key"])
            blood, qi = forms[value]
            if line == 2733:
                ids = [_item(loc, channel, "常数", value.replace("氣", "气"))]
            else:
                ids = [_item(loc, channel, "血气常数", obj)
                       for obj in ("多血" if blood else "少血", "多气" if qi else "少气")]
            variant = channel == "少阴" and line == 2733
            rows.append(dict(ids=ids, chapter=chapter, channel=channel, blood=blood, qi=qi,
                             reading="底本" if variant else "共用"))
            if variant:
                ref = _item(loc, channel, "常数", "多血少气", "异文")
                rows.append(dict(ids=[ref], chapter=chapter, channel=channel, blood=True, qi=False,
                                 reading="异读"))
    _require(len(rows) == 13, "LS78.amounts")
    trials = []
    for reading, fid in [("底本", "X19.conflict"), ("异读", "X19.selection")]:
        table = {(x["chapter"], x["channel"]): (x["blood"], x["qi"]) for x in rows
                 if x["reading"] in ("共用", reading)}
        _require(len(table) == 12, fid)
        conflict = []
        for row in findings[fid]["data"]["常数"]:
            channel = row["经名"]
            for chapter in ["五音五味", "九针论"]:
                _require(table[chapter, channel] == ("多血" in row[chapter], "多气" in row[chapter]), fid)
            if table["五音五味", channel] != table["九针论", channel]:
                conflict.append(channel)
        _require(conflict == (["厥阴"] if reading == "底本" else ["少阴", "厥阴"]), fid)
        trials.append(dict(reading=reading, case="LS.2733.shaoyin", study=fid,
                           minimal=[[s] for s in conflict], subsets=64, feasible=2 ** (6-len(conflict)),
                           proof=_NS+"all_selections"))
    return rows, trials


def _routes(lines, findings):
    loc = lines[2546]
    names = {"小腸": "小肠", "腎": "肾", "雞鳴": "鸡鸣"}
    joined = {x["起病"]: x for x in findings["X18.days"]["data"]}
    courses = []
    for row in findings["LS42.routes"]["data"]:
        source = names.get(row["raw"], row["raw"])
        data = joined[source]
        ids = [_item(loc, "病传", "起处", source, time="首发")]
        needs = ["病始于"+source]
        days = []
        for i, visit in enumerate(row["visits"], 1):
            site = names.get(visit["site"], visit["site"])
            days.append(visit["after"])
            time = ("初发后" if i == 1 else "上次传变后") + "〇一二三四五"[days[-1]] + "日"
            ids.append(_item(loc, "病传", "上传至" if site == "心" and source in ("胃", "肾")
                             else "传至", site, conditions=needs, time=time))
            needs.append(f"第{i}传至{site}")
        days.append(row["persistent"])
        wait = "末传后" + "〇一二三四五六七八九十"[days[-1]] + "日"
        needs.append(wait+"不已")
        ids.append(_item(loc, "病传", "结果", "死", conditions=needs, time=wait))
        ids.append(_item(loc, "病传", "死时", names.get(row["winter"], row["winter"]),
                         conditions=needs, time="冬"))
        ids.append(_item(loc, "病传", "死时", data["灵枢夏校读"], conditions=needs, time="夏"))
        if source == "肾":
            ids.append(_item(loc, "病传", "死时", row["summer"], "异文", needs, "夏"))
        _require(row["summer"] == data["灵枢夏原词"] and row["winter"] == data["灵枢冬原词"] and
                 days == data["灵枢日数"] and sum(days) == row["elapsed"] == data["灵枢总日"] and
                 days[:3] == data["素问日数"][:3] and
                 data["素问总日"]-sum(days) == (4 if source == "胃" else 0), ids)
        courses.append(dict(origin=source, ids=ids, intervals=days, elapsed=sum(days),
                            summer=data["灵枢夏校读"], winter=data["灵枢冬原词"],
                            last=needs[-1], difference=data["素问总日"]-sum(days)))
    _require(len({c["origin"] for c in courses}) == len(joined) == 7, "X18.days")
    ban = _item(loc, "病传", "用", "针刺", "禁", ["如上依次相传"])
    allow = _item(loc, "病传", "用", "针刺", "可", ["间一脏或二脏或三脏或四脏"])
    return dict(studies=["LS42.routes", "X18.days", "X18.hours"], cases=["LSA.2546.a", "LSA.2546.b"],
                unit="日", courses=courses, scope="同一病程同一传变段。末候另需不已",
                by_skipped=[dict(skipped=k, applies=ban if k == 0 else allow if k in (1,2,3,4)
                                 else None) for k in (None,0,1,2,3,4,5)],
                proofs=[_NS+name for name in ("stomach_gap", "no_joint_advice", "both_reachable",
                                              "distinct_segments")])


def _fifth(lines, findings):
    loc = lines[2416]
    cond = ["汗不出", "呕", "下血"]
    ban = _item(loc, "热病", "处置", "刺", "禁", cond)
    outcome = _item(loc, "热病", "预后", "死", conditions=cond)
    old = findings["LS19.feverBans"]["data"][4]
    joint = findings["X16.adopted"]["data"]
    required = ["热病"] + cond
    _require(old["line"] == 2416 and old["fixed"] == ["热病", "呕", "下血"] and
             old["condition"] == cond[0] and old["conclusion"] == {"role":"禁令","statement":"不可刺"} and
             joint["灵枢"]["requires"] == joint["校读"]["requires"] == required and
             joint["原引"]["requires"] == ["热病","汗大出","呕","下血"], ban)
    return dict(ban=ban, prognosis=outcome, requires=required, studies=["LS19.feverBans", "X16.adopted"],
                missing=[required[:k]+required[k+1:] for k in range(4)], proof=_NS+"fifth_open")


# 分书内的检索论域。关系原词仍保留，不据这些分组做等价替换或前向推导。
_DOMAINS = {
    "数量": """重 长 长度 数 计数 数量 合计 分计 左叶 右叶 叶数 耳数 枚数 孔数 毛数 各长
    行度 六脉合长 径 广 宽 深度 深浅 针长 痏数 刺数 到数 至数 动数 服次 次数 频次 受谷 受水
    受水谷 合受水谷 总长 常留谷 常留水 留水 留谷 便次 每次 日量 总计 周身 整周 余段 补泻次数
    释值 积数 分类数 血气常数 用量 煎得量 增量 用水 煎取 曲数""",
    "传变": """传 传变 传至 上传至 传向 传舍 起处 传入 受还 欲还 当传 所传 损及 演变 转归""",
    "器官部位": """位于 病位 部位 形态 形制 循行 路径 流向 注入 走向 经脉分部 位置 经脉形态
    络 根 标 内属 外合 上合 相表里 起于 会于 注于 入于 溜于 出于 止于 外应 舍 内舍 所至
    藏 所藏 上注 外在 留于 所合 脏 分部 走 入 出 方向""",
    "症候": """表现 病候 脉候 形候 预后 是动病 所生病 外证 内证 所候 应见 当见 或见 梦见 提示
    外候 所见 第二组所见 阳脉 阴脉 阴阳脉 浮取 沉取 尺候 色 脉形 恶候 证候 诊法 诊断 取脉""",
    "病因": "病因 病机 所伤 受邪 伤 造成 易患 易受 或致 损伤 所因",
    "时间": "死期 死时 得病时日 日数 年龄 次序 时机 王时 适王 据传变定时 留时 次第 时 节气 所值日 日 发作",
    "治则": """处置 所取 治法 取法 补 泻 刺 操作 治 取 取穴 刺法 所刺 用针 手法 刺处 宜食 主治
    定位方法 应对 所调 专治 治则 所宜 所禁 宜味 补并留针 刺候""",
    "类属": "名为 称为 归属 属 同列 列举 类别 包括 各有 所指 解释 命名依据 血气分型",
    "制法": "制法 服法",
    "文献": "提问 断句 异读 原读 错简归属 比喻 比作 譬喻 比于 图位 卦 年代 编者所计 地位 引题 引出 所述 私览 请求 答复",
}
_DOMAIN = {k: domain for domain, words in _DOMAINS.items() for k in words.split()}
_SCOPE = {"设问":"保留本层问题为待验目标，问中的前设另核。", "设例":"限该设例给出的主体和条件。",
          "语境":"保留发言或编排位置。", "异文":"限异读分支，不与另一读法同时采用。",
          "推测":"保留原推测的语气，不据此确立事实。", "待考":"候选并列，取值未定。",
          "宜":"建议限原主体，不推出已经实施。", "禁":"禁止限原主体，不推出没有发生。",
          "可":"仅保留本项可行、可用或可能的语气。", "否定":"仅否定原关系所指。",
          "陈述":"按原主体和关系正向陈述。"}
_AUX = {"设例","语境","异文","推测","待考","设问"}


def _classify(loc, i, context):
    mode, rel, layer = i["mode"], i["relation"], i["layer"]
    domain = _DOMAIN.get(rel, "其他")
    if rel == "深浅" and i["object"] in ("浅取","深取"):
        domain="治则"
    if rel == "大" and any(x in i["object"] for x in "寸尺丈"):
        domain = "数量"
    if layer == "方文" and rel == "组成":
        domain = "药材"
    elif layer == "方文" and domain == "其他":
        domain = "方剂"
    if mode in _AUX:
        kind = mode
        if mode == "设例" and domain in ("其他","文献"):
            domain = "实例"
    elif rel in ("年代","编者所计","地位","断句","图位") or layer == "图表":
        kind = "记载"
    elif layer in ("引文","校语","注文") or rel in ("评价","比作","比喻","比于","取象","譬喻","自述"):
        kind = "观点"
    elif rel in ("称为","名为","解释","命名依据","所指"):
        kind = "定义"
    elif rel in ("组成","列举","分计","同列","前提","条件","循行","路径"):
        kind = "组成"
    elif i["conditions"] or i["exceptions"] or mode in ("宜","禁","可") or rel in (
            "结果","预后","预期","宜食","治法","处置","病因","提示","易患","当传"):
        kind = "规则"
    elif rel in ("状态","有","具有","特点","特征","形态","形制","数量","数","长度","重","长","表现"):
        kind = "事实"
    else:
        kind = "关系"
    scope = _SCOPE[mode]
    if layer in ("引文","校语","注文"):
        scope = "限本层所述，接受引述另需依据。" + scope
    if i["conditions"] or i["exceptions"]:
        scope += "原条件同需。"
    if i["exceptions"]:
        scope += "须有证据排除例外。"
    if i["time"]:
        scope += "限原时序。"
    if mode != "语境":
        scope += context
    limit = ""
    if mode == "推测":
        limit = "原有推测不足以确定这一判断。"
    elif any("或" in x for x in i["conditions"]):
        limit = "或项保留原组合，分支各自适用的充分条件未逐支证明。"
    return dict(kind=kind, domain=domain, scope=scope, limit=limit)


_LS = {
    "LS01":"区分手法、操作次序与所期虚实。", "LS04":"按原脉位、程度及形气条件判别。",
    "LS08":"分盛衰、躁与不躁，未记躁不作不躁。", "LS10":"限对应经脉及分支，是动与所生各列。",
    "LS11":"脉水对应限本文列项，深度和留时分记。", "LS13":"经筋循行与骨度分列。",
    "LS15":"行度、时刻、周数各依本项量纲。", "LS19":"按原病候和时间分支，禁令不替代预后。",
    "LS25":"先后限同一病程内的事件对，兼治另看病浅。", "LS26":"兼症同需，前法未已才续行相应步骤。",
    "LS30":"保留起算部位，常留与可受分列。", "LS33":"区分部位和有余不足，未列不推出反面。",
    "LS37":"保留形体、部位和月日条件。", "LS42":"依原病程、时段及常例或变例分别判断。",
    "LS47":"限相应诊候与脏腑，外候不逆推唯一内因。", "LS50":"保留人物、年龄及体质限定。",
    "LS55":"区分所处阶段与施行，两个其次共用等级。", "LS56":"先走、所宜、所禁的条件分列。",
    "LS60":"所走不蕴含过食后果，原次序保留。", "LS64":"体征与本篇常数分列，同经跨篇同值另验。",
    "LS66":"传舍、留着与成积逐段区分。", "LS71":"人物类型、病候与具体方文各依原主体。",
    "LS74":"昼夜行度的余分和诊候各依本项时序。", "LS77":"九宫图位、节气和风候分列。",
    "LS78":"限定本篇经名、所主及所取对象。", "LS81":"限同一病灶及阶段，保留转归条件。",
}


def classify(loc, item):
    n, rel = loc["line"], item["relation"]
    result = _classify(loc, item, _LS[loc["batch"]])
    if n in (2733,2849) and rel in ("常数","血气常数"):
        result.update(domain="数量", scope="同一经的血、气分量分别对齐，少阴异读只换五音五味一格。")
    elif n == 2546 and item["subject"] == "病传":
        result.update(domain="治则" if rel == "用" else "传变",
                      scope="同一病程逐段计日。末候须不已，禁与可分依次相传及间传一至四脏。", limit="")
    elif n == 2416 and item["conditions"] == ["汗不出","呕","下血"]:
        result["scope"] = "热病、汗不出、呕及下血须同见。未记汗不触发，禁刺与预后各为一项。"
    elif n == 2427 and item["subject"].startswith("先"):
        result["scope"] = "同一病程比较指定两事件。反序不沿用，后治他病须已调泄。"
    elif item["layer"] == "方文":
        result["scope"] = _SCOPE[item["mode"]] + "分清方中药味、制法、单位和施用时序，主治不下移到单味。"
    elif item["layer"] == "图表":
        result["scope"] = "限本图所载方位、节气和对应，不把图格顺序当作实际病程。"
    elif item["subject"] == "用兵":
        result.update(domain="文献", scope="本段为类比，不能直接当作针刺条件。")
    ls_limits.classify(item,result)
    return result


def _inventory(research, book, batches, count, classify_item):
    rows = [l for l in research["locations"] if l["book"] == book]
    lines = {l["line"]:l for l in rows}
    _require(len(lines) == len(rows) and set(batches) == {l["batch"] for l in rows}, book)
    findings = {f["id"]:f for s in research["studies"] for f in s["findings"]}
    stats = []
    for key, context in batches.items():
        locations = [l for l in rows if l["batch"] == key]
        kinds, domains = Counter(), Counter()
        limited, guards = [], 0
        for loc in locations:
            for j,i in enumerate(loc["items"], 1):
                ident, a, b = i["id"], i["start"], i["end"]
                _require(ident == f"{loc['key']}@{j}" and 0 <= a < b <= len(loc["text"]) and
                         loc["text"][a:b] == i["quote"], ident)
                info = classify_item(loc, i)
                kinds[info["kind"]] += 1
                domains[info["domain"]] += 1
                if info["limit"]:
                    limited.append(ident)
                aux = i["mode"] in _AUX
                test = i["test"]
                guard = 0 if aux else len(i["conditions"])+len(i["exceptions"])
                _require(test["full"] == ("仅供回查" if aux else "本项适用") and
                         test["reversals"] == test["omissions"] == guard and test["context_changes"] == 5
                         and (not aux or info["kind"] == i["mode"]), ident)
                guards += guard
        fs = [f for f in findings.values() if f["id"].startswith(key+".")]
        _require(kinds and fs and all(f["proofs"] and f["evidence"] and f["premises"] for f in fs), key)
        stats.append(dict(batch=key, scope=context, kinds=dict(kinds), domains=dict(domains),
                          guard_tests=guards, limited=limited, findings=[f["id"] for f in fs],
                          conflicts=[f["id"] for f in fs if f["status"]=="前提矛盾"]))
    _require(sum(sum(x["kinds"].values()) for x in stats) == count, book)
    return lines, findings, stats


def _meridians(lines, findings):
    paths = []
    for j,row in enumerate(findings["LS10.paths"]["data"]):
        loc = lines[2236+j]
        _require(loc["text"].startswith(row["raw"]), loc["key"])
        items = [i for i in loc["items"] if i["start"] < loc["text"].index("是動")]
        branches = []
        cursor = 0
        for b,seg in enumerate(row["segments"]):
            # 「其支者」「其直者」是分支词，与后一个切片共用分项。
            words = seg[1:] if b else seg
            steps = items[cursor:cursor+len(words)]
            _require(len(steps) == len(words) and all(w in i["quote"] for i,w in zip(steps,words))
                     and len({i["subject"] for i in steps}) == 1
                     and ("".join(row["endpoints"][b]) == words[0] if len(words) == 1
                          else row["endpoints"][b] == [words[0],words[-1]]), (loc["key"],b))
            branches.append([i["id"] for i in steps])
            cursor += len(words)
        _require(cursor == len(items), loc["key"])
        paths.append(dict(label=row["label"], branches=branches,
                          moving=[i["id"] for i in loc["items"] if i["relation"] == "是动病"],
                          generated=[i["id"] for i in loc["items"] if i["relation"] == "所生病"]))
    _require(len({x["label"] for x in paths}) == 12, "LS10.paths")
    return paths


def _sequence(lines, findings):
    # 标本只比较所给两次发作，先后缺一不可。未经归类不得用热替换病。
    names = {"熱":"热", "中滿":"中满", "煩心":"烦心", "小大便不利":"二便不利", "標":"标"}
    pairs = []
    for row in findings["LS25.order"]["data"]:
        a,b,target = (names.get(row[k],row[k]) for k in ("first","second","target"))
        ident = _item(lines[2427],"先"+a+"后"+b,"主治",target,"宜")
        pairs.append(dict(before=a, after=b, target=target, id=ident))
    _require(len(pairs) == 10 and not any(x["before"] == "热" and x["after"] == "中满" for x in pairs)
             and any(x["before"] == "病" and x["after"] == "中满" and x["target"] == "标"
                     for x in pairs), "X03.bridge")
    return pairs


def _local_guide(pairs):
    broad = [dict(before="热",after=row["after"],target=row["target"],basis=row["id"])
             for row in pairs if row["before"] == "病"]
    narrow = [row for row in broad if row["after"] == "中满" and row["target"] == "标"]
    excluded = [row for row in broad if row not in narrow]
    _require(len(narrow) == 1 and {x["after"] for x in excluded} == {"逆","寒","泄"}, "X03.bridge")
    return dict(studies=["LS25.order","X03.bridge","X03.order"], conditional=narrow,
                limit="仅在先病后中满一支允许热归入病。热与中满必须同次发作，先后严格。",
                old_witness_extra=excluded, proofs=[_NS+x for x in (
                    "guide_model","preserve_target","unchanged","extra_branches","paired_iff","unknown_pair")])


def _nine_bans(lines, findings, routes):
    old = findings["LS19.feverBans"]["data"]
    rules = [r for r in old if r["conclusion"] == {"role":"禁令","statement":"不可刺"}]
    _require(len(rules) == 10, "LS19.feverBans")
    items = lines[2416]
    title = _item(items, "九者","处置","刺","禁")
    permit = routes["by_skipped"][2]["applies"]
    guards = [r["fixed"] + [r["condition"]] for r in rules]
    minimal = []
    for row, guard in zip(rules, guards):
        # 保留原表条件粒度。只在相应条目展开「热而腹满」「热而痉」并合校第七两支。
        n = row["index"]
        cond = guard[1:]
        if n in (1,5):
            cond = cond[-1:]+cond[:-1]
        elif n == 4:
            cond = ["老人或婴儿","热","腹满"]
        elif n in (7,8):
            cond = ["咳而衄","汗不出或出不至足"]
        elif n == 10:
            cond = ["热","痉"]
        ban = _item(items,"热病","处置","刺","禁",cond)
        # 删除间传证据后仍允许不会触发另一路许可的补全。只删一项热病证据时
        # 须对整张表重算，防止其他行仍能支持同一禁令。
        released = [dict(drop=permit, permitted=False, forbidden=True)]
        for x in guard:
            left = set(guard)-{x}
            _require(not any(set(g).issubset(left) for g in guards), ban)
            released.append(dict(drop=x, permitted=True, forbidden=False))
        minimal.append(dict(ban=ban, index=n, requires=guard, released=released))
    _require(len({x["ban"] for x in minimal}) == 9, title)
    return dict(study="LS19.feverBans", permit=permit, summary=title, minimal=minimal,
                scope="试设同一患者、同一时点的刺法相同，可与禁互斥，间传一至四脏足以许可。以九禁旧表条件为单位，第七项分两支。未断定这些条件实际同见。",
                proofs=[_NS+x for x in ("needle_iff","joint_needle_iff","all_bans","incomparable")])


def _tables(lines, findings):
    # 沿用 LSMore 的同表合取，候选项为研究者对照；仅保存原表位置，避免另抄一份规则。
    checked = []
    for fid,f in findings.items():
        table = f["data"]
        if not (fid.startswith("LS") and isinstance(table,list) and table and
                isinstance(table[0],dict) and "conclusion" in table[0]):
            continue
        def run(inputs, rows=table):
            return [v["conclusion"] for v in rows
                    if v["condition"] in inputs and set(v["fixed"]).issubset(inputs)]
        for idx,t in enumerate(table,1):
            pos = run([t["condition"]]+t["fixed"])
            neg = run([t["contrast"]]+t["fixed"])
            _require(t["index"] == idx and lines[t["line"]]["items"] and
                     pos == t["supported"] and neg == t["afterChange"] and
                     t["conclusion"] in pos and t["conclusion"] not in neg, (fid,idx))
        checked.append(dict(finding=fid, rules=len(table)))
    return checked


def _volume(lines, findings):
    ref = [_item(lines[2484],"胃","受水谷","三斗五升",conditions=["横屈"])]
    for s,r,v in [("小肠","受谷","二斗四升"),("小肠","受水","六升三合合之大半"),
                  ("回肠","受谷","一斗"),("回肠","受水","七升半"),("广肠","受谷","九升三合八分合之一")]:
        ref.append(_item(lines[2485],s,r,v))
    total = _item(lines[2486],"肠胃","受水谷","九斗二升一合合之大半")
    parts = [350*24,240*24,63*24+16,100*24,75*24,93*24+3]
    _require(findings["LS30.capacity"]["data"] == dict(parts=parts,sum=sum(parts),stated=921*24+16),
             total)
    return dict(ids=ref, total=total, per_he=24, parts=parts, printed=921*24+16,
                computed=sum(parts), studies=["LS30.capacity","X15.capacity","X15.emended"])


def check(research):
    lines, fs, stats = _inventory(research,"灵枢",_LS,9709,classify)
    amounts, trials = _amounts(lines,fs)
    routes, pairs = _routes(lines,fs), _sequence(lines,fs)
    volume = _volume(lines,fs)
    return dict(batches=stats, bindings=_binding_checks(lines,amounts,routes,volume), amounts=amounts,
                wording=_wording(lines),
                spine=_spine(lines[2342]), unification=trials, routes=routes,
                spread=_spread(lines[2738],fs),original_cases=_alternates(lines,original_binding),
                original_models=_original_models(research,lines,fs),
                joint_bans=_nine_bans(lines,fs,routes), guide=_local_guide(pairs),
                fifth=_fifth(lines,fs), meridians=_meridians(lines,fs), sequence=pairs,
                volume=volume, tables=_tables(lines,fs))


# 原词与读数分离。脉度按每丈十尺、每尺十寸，四十二难按每两二十四铢。
# 日行分度不借用长度的分；五十营的时制另有专用约束。
_DIGITS = {c:n for n,c in enumerate("〇一二三四五六七八九")}
_DIGITS.update({"两":2,"零":0})
_POWERS = {"十":10,"百":100,"千":1000,"万":10000}
_NUM = r"[一二三四五六七八九十百千万零〇两0-9]+"
_MEASURE = re.compile(r"([一二三四五六七八九十百千万零〇0-9]+|半|两)([丈尺寸分斤两铢斗升合])")
_DIMENSIONS = {
    "length": ("fen", {"丈":1000,"尺":100,"寸":10,"分":1}),
    "mass": ("zhu", {"斤":384,"两":24,"铢":1}),
    "capacity": ("he", {"斗":100,"升":10,"合":1}),
}


def _number(word):
    if word.isascii() and word.isdigit():
        return int(word)
    if word == "半":
        return Fraction(1,2)
    value, place, digit = 0, 100000, None
    for c in word:
        if c in _DIGITS:
            if digit:
                return None  # 六七尺等不能按六十七尺代入
            digit = _DIGITS[c]
        elif c in _POWERS and _POWERS[c] < place:
            place = _POWERS[c]
            value += (1 if digit is None else digit)*place
            digit = None
        else:
            return None
    return value+(digit or 0)


def _ratio(value, dimension, unit):
    return dict(dimension=dimension,unit=unit,numerator=value.numerator,denominator=value.denominator)


def _measure(text):
    # 「合之大半」等先保存为相对于末一单位的分数。
    suffix = {"又三分之一寸":Fraction(1,3),"又三分之一分":Fraction(1,3),
              "又八分之一合":Fraction(1,8),"八分合之一":Fraction(1,8),
              "寸之大半":Fraction(2,3),"寸之少半":Fraction(1,3),"分之少半":Fraction(1,3),
              "合之太半":Fraction(2,3),"合之大半":Fraction(2,3),"大半":Fraction(2,3),
              "半":Fraction(1,2)}
    text = text.removeprefix("各")
    if "，长" in text:
        text = text.split("，长")[-1]
    if "得" in text:
        text = text.split("得")[-1]
    if text == "千里以外流水八升":
        text = "八升"
    if text == "一斗五升而满":
        text = "一斗五升"
    if text in ("一寸四分分之一","九寸八分分之七"):
        # 上节与七节同一读法分支，有据的两种余分在分书参数中一并处理。
        return None
    for dimension,(unit,scales) in _DIMENSIONS.items():
        total = 0
        rest = text
        scale = None
        while m := _MEASURE.match(rest):
            part = _number(m[1])
            if part is None or m[2] not in scales:
                break
            scale = scales[m[2]]
            total += part*scale
            rest = rest[m.end():]
        if scale is not None and (not rest or rest in suffix):
            value = total + scale*suffix.get(rest,0)
            return _ratio(value,dimension,unit)
    return None


def _time(t):
    if t in ("春","夏","秋","冬","长夏","季夏","春夏","秋冬"):
        return dict(op="season",allowed=list(t) if t in ("春夏","秋冬") else [t])
    if t in ("月郭空","月满"):
        return dict(op="lunar_phase",phase="full" if t == "月满" else "empty")
    if t in ("昼","夜","朝","平旦","旦","日中","日入","夜半","夕","日西"):
        return dict(op="day_period",period=t)
    if t in ("春分","秋分","冬至","夏至","立春"):
        return dict(op="solar_term",term=t)
    if t in ("一日一夜","一昼夜","昼夜"):
        return dict(op="span",unit="day_night",count=1)
    if t in ("一呼","一吸","呼吸定息"):
        return dict(op="respiration",phase={"一呼":"expire","一吸":"inspire","呼吸定息":"cycle"}[t])
    if t in ("首发","始发","始起","初袭","始生"):
        return dict(op="onset",scope="episode",stage=t)
    if t in ("七八日","一日半"):
        return (dict(op="day_index",choices=[7,8]) if t=="七八日"
                else dict(op="duration",amount=_ratio(Fraction(3,2),"time","day")))
    if m := re.fullmatch(f"(初发后|上次传变后|末传后)({_NUM})日",t):
        return dict(op="day_gap",anchor={"初发后":"onset","上次传变后":"previous","末传后":"last"}[m[1]],
                    count=_number(m[2]),scope="episode")
    if m := re.fullmatch(f"(日行|夜行|水下|第)?({_NUM}|半)(日|岁|息|舍|刻|度)",t):
        amount = _number(m[2])
        if amount is not None:
            return dict(op={"岁":"age","日":"day_marker","息":"breaths","舍":"stations",
                            "刻":"clepsydra","度":"circuits"}[m[3]],
                        count=amount if isinstance(amount,int) else _ratio(amount,"time","day"),
                        anchor=m[1] or "unspecified")
    if t.endswith("后") and len(t)>1:
        return dict(op="after",reference=t[:-1])
    if t.endswith("前") and len(t)>1:
        return dict(op="before",reference=t[:-1])
    if t in ("先","后","继取"):
        return dict(op="relative_order",position="earlier" if t=="先" else "later")
    if t == "间日":
        return dict(op="repeat",interval=2,unit="day")
    return None


def _quantities(loc, i):
    s, rel, obj = i["subject"], i["relation"], i["object"]
    if rel == "余段" and obj.startswith("十分身之"):
        return _ratio(Fraction(int(obj[4:]),10),"cycle","circuit")
    if rel=="动数" and obj=="再动":
        return _ratio(2,"count","pulse")
    if rel=="合计" and obj=="三百六十日成一岁":
        return _ratio(360,"count","days_per_year")
    if rel=="分度" and obj=="三十六分":
        return _ratio(36,"solar_arc","solar_fen")
    if rel in ("每脏腧数","每腑腧数","部数","经数","终数","起数","神数","表现数","计为","各王","下"):
        if m:=re.fullmatch(f"({_NUM})(经|周|日|刻)?",obj):
            if (num:=_number(m[1])) is not None:
                return _ratio(num,"count",m[2] or rel)
    if s == "日" and rel == "循行" and loc["line"] == 2348:
        # 按五十营一宿三十六分，分子分母均用整数。
        if obj == "二十八宿":
            return _ratio(28*36,"solar_arc","solar_fen")
        if obj.endswith("分"):
            rest = obj[:-1].removeprefix("五宿")
            n = Fraction(rest) if rest.isascii() else _number(rest)
            return _ratio(n+(180 if obj.startswith("五宿") else 0),"solar_arc","solar_fen")
    if rel in ("释值","积") and obj in ("九分之一","四分之一","六分之一","九分之二","二分之一","三分之一"):
        return _ratio(Fraction(_number(obj[-1]),_number(obj[0])),"ratio","one")
    if rel == "分计" and loc["line"] == 2357:
        obj = obj[2:]
    if rel == "次序":
        return None
    if any(c in obj for c in "丈尺寸斤两铢斗升合") or (
            rel in ("针长","深度","长度","重","径","长","宽","距离","广","行度","深","扁广","常度")
            and "分" in obj):
        amount = _measure(obj)
        if amount is not None:
            return amount
    if rel in ("数","叶数","左叶","右叶","孔数","耳数","毛数","动数","数量","次数","分类数",
               "息数","周身度数","周身","合计","分计","痏数","整周","刺数","日数","节数","行阳","行阴","曲数"):
        if m := re.fullmatch(f"({_NUM})(周|度|营|日|刻|脉|宿|会|气|枚|叶|次|痏|种)?",obj):
            n = _number(m[1])
            if n is not None:
                return _ratio(n,"count",m[2] or rel)
    return None


_DISJUNCTIVE = {
    "浮而坚或明而大":["or",["and","浮","坚"],["and","明","大"]],
    "阴阳俱有余或俱不足":["or","阴阳俱有余","阴阳俱不足"],
    "伤而血出多及中风寒或堕坠":["or","伤而血出多及中风寒","堕坠"],
    "脉不躁或躁不散数":["or","脉不躁","脉躁不散数"],
    "老人或婴儿":["or","老人","婴儿"],
    "汗不出或出不至足":["or","汗不出","出不至足"],
    "击坠恶血在内或肉伤痛未已":["or",["and","击坠","恶血在内"],["and","肉伤","痛未已"]],
    "耳中有脓或干耵聍":["or","耳中有脓","耳中有干耵聍"],
    "间一脏或二脏或三脏或四脏":["or","间一脏","间二脏","间三脏","间四脏"],
    "泻实使虚或补虚使实":["or","泻实使虚","补虚使实"],
    "志有所恶或有所慕":["or","志有所恶","志有所慕"],
    **{s+"青或黄或赤或白或黑":["or"]+[s+c for c in "青黄赤白黑"] for s in ("唇色","目色")},
}

# 原词在结构中仍分列。不同关系可以共用参数的类型，不能自动交换主客或消去限定。
_PULSE = re.compile(r"(微)?(急|大|缓|涩|滑|小|沉)(甚)?$")
_SIDES = re.compile(r"(手|足)(太阳|少阳|阳明|太阴|少阴|厥阴)")
_MODAL = {"目的":"purpose","预期":"forecast","期望":"purpose","预后":"expected",
          "应见":"expected","当见":"expected","死时":"expected","死期":"expected",
          "常态":"typical","易患":"possible","或见":"possible","可能所着":"possible"}
_APPEARANCE = {"表现","病候","是动病","所生病","脉候","形候","外证","内证","外候","梦见","体征"}


def _common_math(loc, i):
    s, r, v, m = (i[k] for k in ("subject","relation","object","mode"))
    out, args = {}, {}
    if i["time"] and (t := _time(i["time"])):
        out["time"] = t
    if i["conditions"] and any(c in _DISJUNCTIVE for c in i["conditions"]):
        guards = [_DISJUNCTIVE.get(c,c) for c in i["conditions"]]
        out.update(guard=guards[0] if len(guards)==1 else ["and",*guards],
                   basis="按分项中或字的作用范围分别保留同需和备选条件。")
    if s=="发际" and r=="痏数" and loc["line"]==2416:
        args.update(margins=_number(v),reading="original" if m=="异文" else "adopted")
    if i["exceptions"]:
        args["exclude"] = [["and",*e.split("且")] if "且" in e else e for e in i["exceptions"]]
        args["require_negative_evidence"] = True
    if m == "设例":
        out["quantifier"] = "instance"
        args["case_domain"]="hypothetical"
    if m in ("陈述","否定") and not (i["conditions"] or i["exceptions"]):
        # 一般性叙述未给一位实际患者。一例与文中有名的问答参与者另辨。
        if s.startswith(("本例","所举")) or s in ("黄帝","岐伯","伯高","雷公","少俞","黄帝与雷公"):
            out["quantifier"]="instance"
        elif r in ("归属","名为","称为","所指","解释","属","类别","类属","列举","包括"):
            out["quantifier"]="definition"
        elif i["layer"]=="正文" and r not in ("提问","语境"):
            out["quantifier"]="unspecified"
    if m == "陈述" and r in _MODAL:
        out["strength"] = _MODAL[r]
    if (amount := _quantities(loc,i)) is not None:
        args["quantity"] = amount
        if r in ("数","数量","分类数","叶数","耳数","毛数","左叶","右叶","曲数","孔数","节数"):
            out["quantifier"] = "count"
    _arguments(s,r,v,m,i,args,out)
    _typed_parameters(i,args)
    if r in ("名为","称为"):
        args.update(defined_name=v, applies_to=s, direction="subject_to_name")
        if m == "陈述":
            out["quantifier"] = "definition"
    elif r in ("列举","类别","包括","同列"):
        args.update(collection=s, member=v, direction="member_to_collection" if r!="同列" else "coordinate")
    elif r in _APPEARANCE:
        args.update(context=s, sign=v, sign_role=r, direction="context_to_sign")
    elif r in ("所取","处置","治法","补","泻","刺","取","取穴","主治","刺法","操作","服法","制法"):
        args.update(action=r, target=v, context=s)
    elif r in ("病因","病机"):
        args.update(effect=s, cause_or_mechanism=v, direction="effect_to_attribution")
    elif r in ("结果","变化","预后","目的","预期","易患","转归","期望"):
        args.update(antecedent=s, consequent=v, direction="forward")
    elif r in ("归属","内属","外合","相表里","部位","病位","位于","所应","对应"):
        args.update(source=s, target=v, relation=r, direction="forward")
    if r == "路径" and v.count("至") == 1:
        args["start"],args["end"] = v.split("至")
    if i["layer"] == "方文":
        if r == "组成":
            args.update(formula=s,ingredient=v)
        elif r == "用量":
            args["ingredient"] = s
        elif r == "制法":
            args.update(process=v, material=s)
    if (q := _SIDES.search(s)):
        args.update(limb="hand" if q[1]=="手" else "foot",channel=q[2])
    if "脉" in s and r in _APPEARANCE:
        for c in i["conditions"]:
            if (p := _PULSE.fullmatch(c)):
                args["pulse"] = dict(form=p[2],degree="slight" if p[1] else "severe" if p[3] else "unspecified")
    if args:
        out["bind"] = args
    return out


def _joint(out, items, role):
    out.update(joint=[x["id"] for x in items],role=role)


def _stage(loc, i, out, args):
    """病始、三次传变、不已及冬夏时称共用一条路，路线键不依赖底本行号。"""
    c, r, obj = i["conditions"], i["relation"], i["object"]
    if r in ("用","具有"):
        if c == ["如上依次相传"]:
            args.update(skipped=[0],route="successive")
        elif c == ["间一脏或二脏或三脏或四脏"]:
            args.update(skipped=[1,2,3,4],route="intermittent")
        return
    origin = obj if r == "起处" else c[0].removeprefix("病始于")
    seq = [origin] + [x.split("传至",1)[1] for x in c if "传至" in x]
    if r in ("传至","上传至"):
        args.update(from_site=seq[-1], to_site=obj, transition=len(seq), upward=r=="上传至")
        seq.append(obj)
    group = [u for u in loc["items"] if (u["relation"]=="起处" and u["object"]==origin)
             or (u["conditions"] and u["conditions"][0]=="病始于"+origin)]
    args.update(origin=origin, path=seq, route="successive")
    if r in ("结果","死时"):
        n = c[-1].removeprefix("末传后").removesuffix("日不已")
        args["persists_days"] = _number(n)
        args["persistence"] = dict(op="persists",anchor="last",days=_number(n),scope="episode")
        out["strength"] = "expected"
    if r=="死时":
        args.update(season=i["time"],period=obj)
        if origin == "肾" and i["time"]=="夏":
            args["reading"] = "original" if i["mode"] == "异文" else "adopted"
    if i["mode"] == "异文":
        return
    _joint(out,[u for u in group if u["mode"] != "异文"],{"起处":"origin","传至":"step","上传至":"step","结果":"result","死时":"timing"}[r])


def math_binding(loc, item):
    out = _common_math(loc,item)
    args = out.get("bind",{})
    key, n = loc["batch"],loc["line"]
    s, r, v = (item[k] for k in ("subject","relation","object"))
    if key=="LS77" and item["layer"]=="图表" and item["conditions"]:
        board = {"图一":1,"图1":1,"图二":2,"图2":2}[item["conditions"][0]]
        args.update(board=board,palace=s)
        if r=="图位":
            row,col = re.fullmatch(r"第([123])行第([123])列",v).groups()
            args.update(row=int(row),column=int(col))
        elif r=="卦":
            args["trigram"]=v
        elif r=="节气":
            args["solar_term"]=v
        elif r=="数":
            args["number"]=_number(v)
    elif n==2546 and s=="病传":
        _stage(loc,item,out,args)
    elif n==2427 and s.startswith("先") and "后" in s:
        first, second = s[1:].split("后",1)
        args.update(first=first,second=second,same_episode=True)
        out.update(predicate="ordered_treatment",role="result")
        out.update(time=dict(op="before",first=first,second=second,scope="episode"))
        if item["time"]:
            args["action_order"] = item["time"]
    elif n in (2733,2849) and r in ("常数","血气常数"):
        out.update(predicate="channel_amounts",strength="typical")
        args.update(channel=s, context="五音五味" if n==2733 else "九针论")
        if "血" in v:
            args["blood_high"] = "多血" in v
        if "气" in v:
            args["qi_high"] = "多气" in v
        if n==2849:
            _joint(out,[u for u in loc["items"] if u["subject"]==s and u["relation"]==r],
                   "blood" if "血" in v else "qi")
        if n==2733 and s=="少阴":
            args["reading"] = "alternative" if item["mode"]=="异文" else "base"
    elif n==2416 and s=="热病" and item["quote"][:2] in {x+"曰" for x in "一二三四五六七八九"}:
        args["branch"] = _number(item["quote"][0])
        _joint(out,[u for u in loc["items"] if u["start"]==item["start"]],
               "ban" if item["mode"]=="禁" else "prognosis")
    elif 2236<=n<=2247 and item["start"] < loc["text"].index("是動"):
        # 每条支脉各有序列；不把一支的末端与下一支的起点拼成连续路径。
        rows = [u for u in loc["items"] if u["subject"]==s and u["start"]<loc["text"].index("是動")]
        idx = next(j for j,x in enumerate(rows) if x["id"]==item["id"])
        args.update(channel_subject=loc["items"][0]["subject"],branch=s, ordinal=idx+1,
                    segment=v)
        if idx:
            args["previous"]=rows[idx-1]["object"]
        _joint(out,rows,"step")
    elif r=="循行" and "quantity" not in args:
        args.update(path_subject=s, segment=v)
        if m := re.match(r"^(上行|下行|上|下|入|出|循|络|注|结|至|起于|从)(.+)$",v):
            args.update(motion=m[1],site_phrase=m[2])
    elif n==2854 and s=="贼风" and r=="入" and v in ("浅","深"):
        args.update(depth=v, exposure="遇贼风")
    elif n==2348 and s=="日" and r=="循行":
        if item["mode"]=="异文" or item["conditions"]:
            args["reading"] = "original" if item["mode"]=="异文" else "recomputed"
    elif key=="LS74" and r in ("整周","余段") and item["time"].startswith("日行"):
        rows = [x for x in loc["items"] if x["time"]==item["time"] and x["relation"] in ("整周","余段")]
        _joint(out,rows,"whole" if r=="整周" else "remainder")
    elif s=="其次" and r=="刺" and n==2648:
        args.update(rank="next",stage=v)
    elif r=="次序" and v.endswith("合") and key=="LS11":
        args.update(ordinal=_number(v[:-1]), pair=s)
    if r=="次序" and s in ("九刺","十二节","五刺","五部"):
        group = [u for u in loc["items"] if u["subject"]==s and u["relation"]==r]
        ordinal = 1+next(idx for idx,u in enumerate(group) if u["id"]==item["id"])
        prefix = "〇一二三四五六七八九十"[ordinal] if ordinal<=10 else ("十一" if ordinal==11 else "十二")
        _require(v.startswith(prefix),item["id"])
        args.update(ordered_set=s,ordinal=ordinal,member=v.removeprefix(prefix))
        _joint(out,group,"member")
    if r=="计数" and v in ("五五二十五","六六三十六"):
        args.update(factors=[_number(v[0]),_number(v[1])],product=_number(v[2:]))
    if r=="次数" and v=="以知为数":
        args.update(stop_condition="知",limit_type="observed_response")
    if r=="次数" and v=="超过三行":
        args.update(operator="gt",count=3,unit="行")
    if r in ("服次","便次") and v in ("日二","日三"):
        args.update(occurrences=_number(v[1]),days=1)
    if r=="增量" and v=="逐渐增加":
        args.update(trend="increasing",amount="unspecified")
    if r=="痏数" and v=="各一":
        args["each"]=1
    if r=="所值日" and (k:=re.fullmatch("([甲乙丙丁戊己庚辛壬癸])([子丑寅卯辰巳午未申酉戌亥])",v)):
        args.update(site=s,heavenly_stem=k[1],earthly_branch=k[2])
    if (p:=re.fullmatch("(人迎|脉口)([一二三])盛",s)):
        args.update(pulse_source=p[1],level=_number(p[2]))
        if r=="补泻次数":
            args.update(drain=_number(v[v.index("泻")-1]),supplement=_number(v[v.index("补")-1]))
    if r=="频次" and v in ("日一取之","日二取之","二日一取之","间日一次","日二"):
        args.update(occurrences=2 if v.startswith("日二") else 1,days=2 if v.startswith(("二日","间日")) else 1)
    if r=="痏数" and "共" in v:
        each,total=v.split("共")
        args.update(each=_number(each[1:]),total=_number(total))
    if (r,v) in (("数量","六七巾"),("长度","六七尺")):
        args.update(choices=[6,7],unit=v[-1])
    if v in ("一寸四分分之一","九寸八分分之七"):
        coefficient=1 if s=="上节" else 7
        out.update(predicate="spinal_length",basis="骨度上节与上七节共用余分选择。按马莳一厘、杨上善七分之二分并列，不能混读。")
        args.update(segment_count=coefficient,selection="upper_spine_residue",
                    variants=dict(ma=_ratio(coefficient*Fraction(141,10),"length","fen"),
                                  yang=_ratio(coefficient*Fraction(100,7),"length","fen")))
        _joint(out,[u for u in loc["items"] if u["subject"] in ("上节","上七节至膂骨")],
               "per_segment" if coefficient==1 else "subtotal")
    if n==2357 and r in ("合计","长度") and s in ("手六阳","手六阴","足六阳","足六阴","蹻脉","督任"):
        args.update(factor=2 if s in ("蹻脉","督任") else 6,role="total" if r=="合计" else "per_member")
    _special(loc,item,out,args)
    ls_limits.apply(loc,item,out,args)
    if item["time"] or out.get("time"):
        out["time_role"]=_time_role(loc,item,out)
    if args:
        out["bind"] = args
    return out


def _arguments(s,r,v,m,i,args,out):
    """按本项关系确定参数的角色。比拟不许可替换，判断所据与施治前提各有方向。"""
    if r in {"刺处","避","应对","守","刺期","针数","引","补并留针","所宜","所便","取法","用针","方法","施","索","攻","治","宜味","用","所刺","宜食","要求","调",
             "治则","法","施行","所调","手法","入针","调整","治所","用以"}:
        args.update(context=s, action=r, target=v)
        if match := re.fullmatch("第([一二三四五六七八九])针",v):
            args["needle_ordinal"] = _number(match[1])
    elif r in {"比作","比于","取象","比喻","所比","似","仿照","形如"}:
        args.update(tenor=s,vehicle=v,relation="analogy")
    elif r in {"别名","所指","指","解释","名称","所述","含","为","属","所系","所含","分属","分为"}:
        args.update(term=s,relation=r,referent=v)
    elif r in {"路径","注入","位置","客","下注","渗入","过于","所舍","起处","输于","上出","络","经过","位于","所至","出于","起于","止于","始于","走向","注于","入于","溜于","上注","走",
               "出","入","行于","藏","内舍","留于","结","会","溜","会于","客于","舍","初入",
               "内温","外濡","外络","注","运行","流向","方向","所向","来源","生于","入属","发于","下行",
               "维于","络于","聚于","传舍","经历","存于","上连","归于","气留","进入","生成与运行","止候",
               "上走","受气","外在","合于","受气于","上输","下输","所藏","上合","合","先走","根","本",
               "标","所合","脉象","经脉分部","分部","可能所着","治所","至","留处","发作","气化"}:
        args.update(bearer=s,relation=r,complement=v)
    elif r in {"所论","关键","先辨","第二组所见","第三组所见","验证","先知","按之","所候","察","诊法","所察","提示","所见","观察","明辨","判断","辨据","占验","依据","相应",
               "必知","须知","定位方法","征象","候法","审","尺候","所知","前提","辨","应","区分","知","所量",
               "占应","所中","所闻","已闻","必辨","候","判据","可知","所述效果","条件","已知","应见",
               "用以辨","所用","所应","验","确知","原文部位","外应","所伤","知觉","第一逆","第二逆","第三逆",
               "第四逆","第五逆","脉象","刺候","见","所述结果","所系"}:
        args.update(context=s,relation=r,criterion=v)
    elif r in {"所配","化为","所感","通","所系","相合","适用","依赖","运动","胜","符合","所属","有","具有","能力","能","可治","可行","能耐","耐受","功用","作用","所主","主","所能","用途",
               "常见","评价","所乐","声","色","臭","味","液","谷","畜","果","音","食","特点","制用","形态",
               "形制","属性","状态","职掌","职责","大小","特征","差别","差异","经脉形态","部位","方位",
               "善","所恶","关系","可","体征","原因","病势","阶段","范围","应答","趋势","损伤","程度","存亡",
               "血气分型","血气","形色","所指","共同","常度","气候","功能","受","受邪","易受","致","或致",
               "伤","损及","所害","能令","判断","根本","常数","疾病","病","十全","常态"}:
        args.update(entity=s,attribute=r,value=v)
        if r=="十全" and _number(v) is not None:
            args.update(total=10,part=_number(v))
    elif r in {"终止","止候","日","年龄","节气","时","时机","适王","次第","先于","得病时日","据传变定时",
               "顺序","先后","次序","王时","周期","所值日","发时"}:
        args.update(target=s,temporal_relation=r,marker=v)
        if r=="先于":
            out["time"]=dict(op="before",first=s,second=v,scope="episode")
        elif v.startswith("先") and v.count("后")==1:
            a,b=v[1:].split("后")
            if a and b:
                out["time"]=dict(op="before",first=a,second=b,scope="episode")
    if r in ("各有","皆有","各配","皆为","皆系于"):
        args.update(collection=s,predicate=r,object=v)
        if m=="陈述":
            out["quantifier"]="forall"
    if r in ("可能","或然","可能结局") and m=="陈述":
        out["strength"]="possible"
        args.update(antecedent=s,consequent=v)
    if r in ("类属","列入","三隧","当数"):
        args.update(member=v if r!="列入" else s,collection=s if r!="列入" else v)
        if r=="三隧":
            args["cardinality"]=3
    if r=="传" and s in ("圣人之道","传授者"):
        out["predicate"]="textual_relation"
        args.update(transmitter=s,transmitted=v)
    elif r=="传" and s=="谷":
        args.update(source=s,destination=v)
    if r in ("蓄积","云气所行","所周","包裹","出入屈折徐疾","分别"):
        args.update(carrier=s,path_or_site=v)
    if r in ("犯","毁伤","多食","停止","谨候","明"):
        args.update(action=r,target=v,actor=s)
    if r in ("须","指向","定","在于"):
        args.update(judgment=s,criterion=v)
    if r in ("入口后","基准","循环","终于"):
        args.update(reference=s,phase=v)
    if r=="占数" and v.startswith("十有"):
        args.update(count_expression=[10,_number(v[-1])],denominator_known=False)
    if v=="四七二十八" or (r=="合数" and s=="五五"):
        args.update(factors=[4,7] if r=="星数" else [5,5],product=28 if r=="星数" else 25)
    if r=="行阴" and v=="如行阳二十五周":
        args.update(quantity=_ratio(25,"cycle","周"),compared_to="行阳")
    if r=="数量" and v in ("奇","偶"):
        args.update(parity=1 if v=="奇" else 0,modulus=2)
    if r=="刺期" and v in ("半其日","倍其日"):
        args["factor"]=_ratio(Fraction(1,2) if v=="半其日" else 2,"ratio","one")
    if r in ("深度","留时") and v in ("超过二分","超过一呼"):
        args.update(operator="gt",quantity=_measure("二分") if r=="深度" else _ratio(1,"respiration","expire"))
    if r=="前提" and "&" in v:
        args["requires"]=["and",*v.split("&")]
    if m=="设例" and s=="汗" and v.startswith("或出于"):
        args.update(location=v[3:], alternatives=True)
    if i["conditions"] and any("脉" in c for c in i["conditions"]):
        for c in i["conditions"]:
            if match:=re.fullmatch("(心脉|肝脉|脾脉|肺脉|肾脉|脉)(微)?(急|大|缓|涩|滑|小|沉)(甚)?",c):
                args["pulse"] = dict(site=match[1],form=match[3],degree="slight" if match[2] else
                                     "severe" if match[4] else "unspecified")


def _binding_index(lines, binding):
    index = {}
    by_batch = {}
    for loc in lines.values():
        stats = by_batch.setdefault(loc["batch"],Counter())
        for i in loc["items"]:
            ident = i["id"]
            entry = binding(loc,i)
            index[ident] = entry
            stats["source"] += 1
            stats["special"] += int(bool(entry))
            stats["parameters"] += int(bool(entry.get("bind")))
            stats["quantities"] += int("quantity" in entry.get("bind",{}))
            stats["time"] += int("time" in entry)
            if "joint" in entry:
                _require(ident in entry["joint"] and entry["role"],ident)
                stats["joint"] += 1
            if entry.get("exceptions",i["exceptions"]):
                _require(entry["bind"]["require_negative_evidence"],ident)
            elif i["exceptions"]:
                _require(entry["basis"] and entry["bind"]["excluded_members"]==i["exceptions"],ident)
            if any("或" in c for c in i["conditions"]):
                _require("guard" in entry,ident)
            if i["mode"]=="设例":
                _require(entry["quantifier"]=="instance",ident)
    for ident,entry in index.items():
        for other in entry.get("joint",[]):
            _require(index[other].get("joint")==entry["joint"], (ident,other))
    return index,{k:dict(v) for k,v in by_batch.items()}


def _read_quantity(index, ident, unit):
    q = index[ident]["bind"]["quantity"]
    _require(q["unit"]==unit,ident)
    return Fraction(q["numerator"],q["denominator"])


def _binding_checks(lines, amounts, routes, volume):
    index, stats = _binding_index(lines, math_binding)
    for row in amounts:
        values = {}
        for ident in row["ids"]:
            values.update(index[ident]["bind"])
        _require((values["channel"],values["blood_high"],values["qi_high"]) ==
                 (row["channel"],row["blood"],row["qi"]),row["ids"])
    for row in routes["courses"]:
        start,*steps = row["ids"]
        previous = index[start]["bind"]["origin"]
        for ordinal, ident in enumerate(steps[:3],1):
            step = index[ident]
            args = step["bind"]
            _require((args["transition"],args["from_site"],step["time"]["count"]) ==
                     (ordinal,previous,row["intervals"][ordinal-1]), ident)
            previous = args["to_site"]
        for ident in steps[3:]:
            _require(index[ident]["bind"]["persists_days"]==row["intervals"][-1],ident)
    _require([_read_quantity(index,k,"he")*24 for k in volume["ids"]] == volume["parts"] and
             _read_quantity(index,volume["total"],"he")*24 == volume["printed"],"LS30.capacity")
    # 旧诸篇的「分」和「合」不可按表面字形合并量纲。等速日行须另有给定假设。
    for i in lines[2348]["items"]:
        if i["subject"]=="日" and i["conditions"]:
            ident=i["id"]
            _require(_read_quantity(index,ident,"solar_fen")*13500 ==
                     1008*index[ident]["time"]["count"],ident)
    for i in lines[2854]["items"]:
        if i["subject"]=="贼风" and i["object"]=="深":
            _require(index[i["id"]]["time"]["phase"]==
                     ("full" if i["mode"]=="否定" else "empty"), i["id"])
    return stats


def _spine(loc):
    pairs = [("膂骨下至尾骶","节数","二十一"),("膂骨下至尾骶","长度","三尺"),
             ("上节","长度","一寸四分分之一"),("奇分","位于","下"),
             ("上七节至膂骨","长度","九寸八分分之七")]
    ids = [_item(loc,*p) for p in pairs]
    args = {i["id"]:math_binding(loc,i)["bind"] for i in loc["items"]}
    size = args[ids[0]]["quantity"]["numerator"]
    total = args[ids[1]]["quantity"]["numerator"]*70
    models = []
    for key in ("ma","yang"):
        one,seven = [args[ids[j]]["variants"][key] for j in (2,4)]
        unit = 70*Fraction(one["numerator"],one["denominator"])
        top = 70*Fraction(seven["numerator"],seven["denominator"])
        _require(top==7*unit and total==21000 and size==21 and
                 ((size*unit==total)==(key=="yang")) and top.denominator==unit.denominator==1,ids)
        models.append(dict(reading=key,one=int(unit),upper=int(top),remaining=int(total-top),
                           equal_segments=size*unit==total))
    return dict(ids=ids, unit="七十分之一分", models=models, decision="并列",
                scope="三尺与二十一节固定。上七节按同一余分相乘，下十四节只计合长，等长另为试设。",
                witnesses=[
                    dict(reading="ma", book="黄帝内经灵枢注证发微",section="骨度第十四",
                         quote="上節每節長一寸四分一釐也，其奇分當在下節",
                         url="https://jicheng.tw/tcm/book/黃帝內經靈樞註證發微/index.html"),
                    dict(reading="ma",book="类经",section="八卷十八、骨度",
                         quote="即一寸四分一釐也。故上之七節，共長九寸八分七釐。",
                         url="https://jicheng.tw/tcm/book/類經/index.html"),
                    dict(reading="yang",book="黄帝内经太素",section="卷第十三·身度·骨度",
                         quote="每節餘分七分分之二，七節有餘分十四，以七除十四得二分，二分並九寸八分，故為一尺也。",
                         url="https://jicheng.tw/tcm/book/黃帝內經太素/index.html")],
                proofs=[_NS+x for x in ("spine_models","no_mix","uniform_segments")])


def _time_role(loc, item, effect):
    """区分触发时点、输出所指时点和既往史。不能在临床输入中预置预后。"""
    relation, value, t = item["relation"], item["object"], item["time"]
    if effect.get("predicate") == "ordered_treatment":
        return "guard"
    if item["id"]=="LS04.29@3" or (loc["key"]=="LS08.18" and item["mode"]=="禁" and value=="刺"):
        return "guard"
    if item["id"] in ("LS19.37@12","LS19.37@14","LS19.37@15","LS19.37@18"):
        return "guard"
    if item["id"] in ("LS33.8@19","LS33.8@20","LS33.8@21","LS33.8@22",
                      "LS78.20@4","LS78.20@5","LS78.3@63"):
        return "result"
    if item["id"] in ("LS19.30@17","LS19.42@5","LS19.42@9","LS47.33@15","LS78.20@8",
                      "LS78.10@13","LS78.10@14","LS78.10@15","LS78.10@26","NJ69.3@3","NJ22.3@9"):
        return "result"
    if effect.get("time",{}).get("op")=="occasional":
        return "result"
    if relation in ("预后","死期","死期上限","所述效果","叙事结果","占验","占应","复会","王时"):
        return "result"
    if relation in ("传至","上传至","起处") and item["subject"]=="病传":
        return "result"
    if relation=="死时":
        return "guard"  # 冬、夏是输入，时称另在宾语。
    if relation=="结果" and (value in ("死","笃","病已","已","得终","水肿","精","不寤","不精","不得寐")
                         or t in ("立即","次日","日久","久之","半日","一日","十日","七日")):
        return "result"
    if loc["batch"]=="LS81" and relation in ("内有","起发"):
        return "result"
    if t in ("先","后","先以左手","乃","继取","间日","每日","每一日一夜","每刺","明日起每日"):
        return "result"
    if effect.get("time",{}).get("op")=="after" or t in ("已发针","已刺","已醉","已饱","已饥","已渴"):
        return "history"
    return "guard"


def _variant(loc, item, adopted, case, raw, changes, note):
    """同案可改多处。核对底本锚句后重算全部依存参数，禁止原读沿用采用值。"""
    _require(case in loc["readings"] and raw in loc["text"], (item["id"],case,raw))
    old = adopted(loc, item)
    override = dict(changes)
    changed = dict(item, **{k:v for k,v in changes.items() if k in ("subject","object","conditions","exceptions")})
    revised = adopted(loc,changed)
    for k in ("guard","quantifier","strength","predicate","time"):
        if revised.get(k) != old.get(k):
            override.setdefault(k,revised.get(k))
    override.setdefault("bind",revised.get("bind",{}))
    override["basis"] = f"{case}，{note}"
    return override


# 专门分支均据本地版本三的正文与相应书证。无字面差别、仅有他本候选者不切换。
_BASE_OBJECTS = {
    "LS10.6@5": ("LSA.2239.a","上踹（腨）內","上踹内","括外作踹，采用分支依太素取腨。循行顺序不变。"),
    "LS37.9@5": ("LSA.2525.a","血少黑而濁","血少黑浊之因","少与出只换本问，答语的黑浊不变。"),
    "LS66.19@2": ("LSC.2760.1","何氣出行","何气出行","底本问题作出行，采用支据甲乙经作不行。"),
    "LS77.10@13": ("LSC.2838.1","病風折樹木","病风折树木","保留原字病风，风势解释仍限换宫之日。"),
    "LS77.10@14": ("LSC.2838.1","病風折樹木","病风扬沙石","扬沙石承前同一风候。"),
    "LS81.2@23": ("LSC.2869.1","從虛去虛","从虚去虚","底本从虚，类经释作从治虚之法；从实另见太素等。"),
    "LS08.5@25": ("LSA.2215.b","志傷則喜忘，其前言","喜忘","依底本逗号只保留喜忘，前言属忘另作校读。"),
    "LS10.5@3": ("LSA.2238.b","旁納（約）太陽之脈","旁纳太阳之脉","括外作纳，采用分支从马本作约。"),
    "LS10.12@10": ("LSA.2245.a","散落（絡）心包","散落心包","括外作落，另读络。"),
    "LS11.5@4": ("LSA.2281.a","十四顴（椎）","十四颧","保留括外颧，不以本项证明颧与椎同义。"),
    "LS11.7@5": ("LSA.2283.a","此為一（二）合也","一合","括外为一，采用读法按相邻次序及括注作二。"),
    "LS33.12@24": ("LSA.2504.a","陷於肉盲","针陷肉盲并中气穴","底本作盲，采用读法取肓。"),
    "LS47.35@17": ("LSA.2614.a","赤甚者為血痛，甚為攣","血痛","痛属前句，底本下一句甚所指未明。"),
    "LS50.3@33": ("LSC.2619.1","目大而不減","目大而不减","底本减，另依张注作缄。"),
    "LS50.18@21": ("LSC.2642.1","膽汁始滅","胆汁始灭","原词灭，不预设与减等值。"),
    "LS56.10@9": ("LSC.2662.1","久者離藏","离藏","底本离藏，采用分支以离岁解经年。"),
    "LS56.18@23": ("LSC.2674.1","受益而益腦髓","骨空受益","首益按原字保留，不先改作液。"),
    "LS60.4@30": ("LSC.2681.1","不過一時而死","一时","时的具体长短有歧义，不换算为时辰或一日。"),
    "LS66.16@17": ("LSC.2755.2","即而痛深","即时痛深","原字即，采用支据甲乙经作沉。"),
    "LS71.2@25": ("LSC.2769.2","陽氣盛則陽蹻陷","阳跷陷","底本作陷，采用支作满，大惑论作盛另计。"),
    "LS78.3@28": ("LSC.2844.3","為瘤病者也","瘤病","保留瘤字，另据太素等取痼病。"),
    "LS78.4@5": ("LSC.2845.1","去末寸半","距末一寸半骤锐","寸半为一寸半，距末的距离与针全长分列。"),
    "LS78.7@22": ("LSC.2848.2","并肺則憂","忧","底本此处作忧，采用支以悲对应肺。"),
    "LS78.16@7": ("LSC.2861.1","胃脘寒","寒","本段胃脘寒与下一项承接，改读塞须两处同步。"),
    "LS78.19@3": ("LSC.2864.1","皮膚濕","皮肤湿","同段三处原字湿，采用支均读涩。"),
    "LS81.3@75": ("LSC.2870.6","其狀不甚，變而","其状不甚","按原句句界，不将变移到甚之前。"),
    "LS81.3@76": ("LSC.2870.6","其狀不甚，變而","变而痈脓搏骨","底本变字在下句。"),
    "LS81.4@22": ("LSC.2871.2","上之皮大以堅","大","本处保留大字，不预置夭字所释晦暗。"),
}


def original_binding(loc, item):
    k=item["id"]
    def change(case,raw,note,**fields):
        return _variant(loc,item,math_binding,case,raw,fields,note)
    if k in _BASE_OBJECTS:
        case,raw,value,note = _BASE_OBJECTS[k]
        ext = {}
        if k=="LS11.5@4":
            ext.update(predicate="numbered_landmark",quantifier="definition",
                       bind=dict(path=item["subject"],marker="颧",number=14,
                                 unresolved_slots={"referent":{"type":"anatomical_site","value":None}}))
        elif k=="LS33.12@24":
            ext.update(predicate="requires",quantifier="definition",
                       bind=dict(direction="only_if",claim="一下三下",required=["陷于肉盲","中气穴"],
                                 unresolved_slots={"landmark":{"type":"tissue","term":"肉盲","value":None}}))
        elif k=="LS50.3@33":
            ext.update(predicate="observed_sign",bind=dict(bearer="怯士",site="目",
                       conjunction=["目大","大小不减"],attribute="size",decreasing=False))
            note="保留底本减，按本案对照读作大小不减。采用读法以缄解释目神不固。"
        elif k=="LS56.10@9":
            ext.update(predicate="located",relation="离于",quantifier="unspecified",conditions=["久"],
                       bind=dict(bearer="肠覃",relation="separated_from",reference="脏腑之脂膜",
                                 source_layer="commentary"))
            note="依《灵枢集注》水胀篇注，以离藏作久则离于脏腑之脂膜，采用支读离岁。"
        elif k=="LS60.4@30":
            ext.update(predicate="duration_bound",strength="expected",
                       bind=dict(event="死",comparator="at_most",amount=1,unit="时",
                                 unresolved_slots={"duration":{"type":"time_unit","value":None,
                                 "candidates":["时辰","季","日"],"closed":False}}))
        return change(case,raw,note,object=value,**ext)
    if k=="LS08.5@24":
        return change("LSA.2215.a","腎盛恕而不止","恕与怒不可在全书替换。",conditions=["盛恕","不止"])
    if k in ("LS10.5@4","LS10.6@6","LS10.12@11"):
        prior = {"LS10.5@4":"LS10.5@3","LS10.6@6":"LS10.6@5","LS10.12@11":"LS10.12@10"}[k]
        case,raw,previous,_ = _BASE_OBJECTS[prior]
        args = math_binding(loc,item)["bind"]
        if "previous" in args:
            return change(case,raw,"循行段承前一段的括外原字。",bind=dict(args,previous=previous))
    if k=="LS26.26@16":
        return change("LSA.2459.a","足少陰唏者","底本足少阴在句号后，原句不单独断为哕的取处。",
                      predicate="textual_reading",subject="足少阴唏者",object="足少阴",
                      bind=dict(attachment="following",token="足少阴",topic="唏",
                                unresolved_slots={"role":{"type":"phrase_attachment",
                                "candidates":["上句哕的取处","下句唏的限定语"],"value":None}},
                                original_action_asserted=False))
    if k in ("LS26.26@17","LS26.26@18","LS26.26@19"):
        return change("LSA.2459.a","足少陰唏者","按底本句界保留整段主语，不与另篇的唏直接合并。",
                      subject="足少阴唏者")
    if k=="LS33.10@44":
        return change("LSA.2502.c","無問虛實，工在疾寫","仍限三里。必要条件依答辞两处盲一并回读，见 LSA.2504.a。",
                      conditions=["针陷肉盲","中气穴"])
    if k=="LS33.12@26":
        return change("LSA.2504.a","鍼不陷盲，則氣不行","同一论述两处盲联动。不能用采用支不陷肓代入底本。",
                      conditions=["针不陷盲"],bind=dict(action="行",subject="气",landmark="盲",
                        unresolved_slots={"landmark":{"type":"tissue","term":"盲","value":None}}))
    if k in ("LS37.10@17","LS37.10@18"):
        return change("LSA.2526.b","刺之血出多，色不變而煩悗者","底本此答尚有血出多，校读据前问与甲乙经不取为必要条件。",
                      conditions=[*item["conditions"],"刺之血出多"])
    if k=="LS47.32@2":
        return change("LSA.2611.a","其色麤以明，沉夭者為甚","底本只列粗而明，缺少断缓的后件。者为间另见甲乙经。",
                      object="所断未明",predicate="textual_reading",
                      bind=dict(observed=["色粗","色明"],unresolved_slots={
                          "consequent":{"type":"severity","value":None,"adopted_only":"缓"}}))
    if k=="LS47.35@18":
        return change("LSA.2614.a","赤甚者為血痛，甚為攣","痛字留在血痛，后句未定甚的主语，不据此推出痛甚。",
                      subject="甚所指之候",conditions=["甚"],predicate="textual_reading",
                      bind=dict(antecedent=dict(operator="severe",argument="sign"),
                                consequent="挛",direction="forward",scope="same_observation",
                                unresolved_slots={"sign":{"type":"clinical_sign","value":None,
                                "closed":False,"comparison":"痛","adopted_only":True}}))
    if k=="LS47.35@31":
        return change("LSA.2614.b","不明不澤，其病不甚","底本此句未明列排除沉夭；采用支依注加此限定。",
                      exceptions=[])
    if k.startswith("LS50.6@") and item["relation"]=="位于" and "椎之间" in item["object"]:
        raw = item["object"].lstrip("第").replace("椎之间","焦之間")
        return change("LSC.2624.1",raw,"底本保留焦，不能误作三焦腑，采用支六个位置共取椎的序号。",
                      object=raw.replace("間","间"),predicate="numbered_landmark",quantifier="definition",
                      bind=dict(reference="焦",ordinal=_number(raw.split("焦")[0]),site=item["subject"],
                                region="背",axis="back_sequence",unresolved_slots={
                                    "reference":{"type":"counted_site","value":None,"shared":"back_sequence"}}))
    if k=="LS56.18@24":
        return change("LSC.2674.1","受益而益腦髓","依本案所列集注读法，后益为益脑髓，不能仍以采用支所受液为主体。",
                      subject="骨空",relation="益",object="脑髓",predicate="anatomical_relation",conditions=["受益"],
                      bind=dict(bearer="骨空",action="益",target="脑髓",requires="受益"))
    if k=="LS71.2@27":
        return change("LSC.2769.2","陽氣盛則陽蹻陷","承本段阳跷陷，随上文同案切换。",
                      conditions=["阳跷陷" if c=="阳跷满" else c for c in item["conditions"]])
    if k.startswith("LS71.11@") and item["subject"]=="少阳人":
        # 原句「强」若未上属，身强没有独立判断依据。
        if k=="LS71.11@28":
            return change("LSC.2780.2","獨寫其絡脈，則強氣脫而疾","底本强字在气脱之前，依本案下属读法与同句气脱而疾只取一个后果，不独立断身强。",
                          object="气脱而疾",conditions=["独泻络脉"])
        if k in ("LS71.11@29","LS71.11@30","LS71.11@31"):
            conditions={"LS71.11@31":["独泻络脉"],"LS71.11@29":["独泻络脉","气脱而疾"],
                        "LS71.11@30":["独泻络脉","气脱而疾","中气不足"]}[k]
            return change("LSC.2780.2","獨寫其絡脈，則強氣脫而疾","底本按独泻络脉直接承接气脱而疾，采用支据注另须过泻。",
                          conditions=conditions)
    if k=="LS78.10@19":
        return change("LSC.2853.1","故其病稍益，至其內搏","底本至字属下，病稍益读作病势渐重，不得作为发作时刻渐早的依据。",
                      predicate="result",relation="变化",object="病势渐重",bind=dict(bearer="疟发",axis="severity",trend="increasing"))
    if k=="LS78.12@49":
        return change("LSC.2855.3","四月已不暑","底本作已，不用采用支的巳日地支。",conditions=["四月已不暑"])
    if k=="LS78.14@9":
        return change("LSC.2859.1","獨博獨眩","底本独博未明义，不能取转字的旋转感。独眩另见本句下一分项。",
                      predicate="textual_reading",object="独博",bind=dict(observer="黄帝",
                        unresolved_slots={"sign":{"type":"clinical_sign","value":None,"adopted_only":"旋转感"}}))
    if k=="LS78.14@14":
        return change("LSC.2859.2","卒然自上","原问作自上，采用支改自止。",subject="惑忽自上")
    if k=="LS78.16@8":
        return change("LSC.2861.1","胃脘寒，故不嗜食","承底本胃脘寒，不能沿用胃脘塞。",conditions=["胃脘寒"])
    if k in ("LS78.19@2","LS78.19@4"):
        args=math_binding(loc,item)["bind"]
        args["example_features"]=["皮肤湿" if x=="皮肤涩" else x for x in args["example_features"]]
        return change("LSC.2864.1","皮膚濕","承同一多卧者的三项所见，湿与涩分支不能混用。",bind=args)
    if k in ("LS78.19@6","LS78.19@7","LS78.19@13"):
        return change("LSC.2864.1","皮膚濕","同一病程与本段三处湿字共用选择。",
                      conditions=["皮肤湿" if c=="皮肤涩" else c for c in item["conditions"]])
    if k=="LS81.2@36":
        return change("LSC.2869.2","草萓不成","地经失纪的比喻中保留萓，不能据校读合并物种。",subject="草萓")
    if k=="LS81.3@115":
        return change("LSC.2870.12","初如小指發","如按太素和底本作大小比喻；采用支从字才定位起处。",
                      object="小指",relation="大小比喻",predicate="comparison",
                      bind=dict(reference="小指",axis="size",stage="初发",relation="similar_size"))
    if k=="LS81.3@53":
        return change("LSC.2870.4","去其寒熱，十歲死","顺读为去寒热后十岁死；采用支据甲乙经另分未急治。",
                      conditions=["去其寒热"])
    if k=="LS81.3@112":
        return change("LSC.2870.11","急治之，百日死","底本无不字，百日死与前句关系未明，只录连接候选。",
                      predicate="textual_reading",conditions=[],
                      bind=dict(event="死",days=100,unit="日",scope="same_lesion",
                                unresolved_slots={"guard":{"type":"condition_set","value":None,
                                    "candidates":[[],["急治后"]],"closed":False}}))
    return {}


_SUBJECT_OPTIONS={
    "形胜色或色胜形":["形胜色","色胜形"],
    "色黄或赤":["面黄","面赤"],"色青或白":["面青","面白"],
    "卒然外中寒或内伤忧怒":["卒然外中寒","内伤忧怒"],
    "用力过度或入房汗出浴":["用力过度",["and","入房","汗出","浴"]],
    "针逆或数刺病剧":["针逆","数刺病剧"],
    "喜怒不节或饮食不适或寒温失时":["喜怒不节","饮食不适","寒温失时"],
}


def _special(loc,i,out,args):
    n,r,s,v = loc["line"],i["relation"],i["subject"],i["object"]
    _path_group(loc,i,out,args)
    _remaining_roles(i,out,args)
    _scope_bindings(loc,i,out,args)
    if 2236<=n<=2247:
        if "ordinal" in args:
            args.update(trajectory_kind="meridian",sequence_kind="description_order")
            out["quantifier"]="definition"
        elif r in ("是动病","所生病"):
            args.update(channel_subject=s,syndrome_group=r,feature=v)
            out.update(predicate="disease_sign",quantifier="definition" if not i["conditions"] else "forall",
                       conditions=[s+r,*i["conditions"]],basis="经脉第十的是动与所生分属两组病候；原句另有甚等限定时同需。")
    if 2319<=n<=2334 and s.endswith("之筋") and r=="表现":
        out.update(conditions=[s+"病",*i["conditions"]],quantifier="forall",
                   basis="经筋第十三的其病承本条经筋，病候限该经筋患病时，原附加条件仍同需。")
    if i["id"]=="LS01.10@9":
        out.update(attribution="quoted",attributed_to="或说",basis="九针十二原先引或说，紧接非其说也。久疾不可取是所驳之说。")
        args.update(condition="久疾",topic="取其疾",accepted=False)
    if i["id"]=="LS37.9@6":
        args.update(reading="original",query_condition=["血少","黑","浊"],target="原因")
    if i["id"]=="LS74.9@16":
        args.update(operator="gt",duration_reference=dict(event="人行",distance=1,unit="里"))
    if i["id"]=="LS66.17@9":
        args.update(action="熨",purpose="热入中")
        out.update(time=dict(op="after",event="刺",scope="episode"))
    if r in ("询","法则","先察","行为","自裁","更","取治","限于"):
        args.update(actor_or_context=s,action=r,target=v)
    if r in ("主张","忧","揣测"):
        args.update(source=s,reported=v,act=r)
    if r in ("成立","禀受","具","发生"):
        args.update(bearer=s,attribute=r,value=v)
    if n==2546 and r=="起处":
        out.update(conditions=["病始于"+v],quantifier="forall",
                   basis="七条病传各从一处首发起算，不能从病传总题推出七处同时起病。")
    if n==2546 and r in ("结果","死时"):
        _require(i["conditions"][-1].endswith("不已"),i["id"])
        args["requires_continuous_course"]=True
    if n==2738 and s=="虚邪" and r in ("始中","传舍"):
        route=[x for x in loc["items"] if x["subject"]==s and x["relation"] in ("始中","传舍")]
        j=next(j for j,x in enumerate(route) if x["id"]==i["id"])
        args.update(transition=j,to_site=v,scope="course")
        if j:
            prior=route[j-1]["object"]
            args.update(from_site=prior,retention_required=True)
            out.update(predicate="transmission",conditions=["虚邪在"+prior,*i["conditions"]],
                       basis="百病始生六次传舍各承前站，留而不去与留而不出仍为条件。")
        _joint(out,route,"step" if j else "origin")
    if n==2738 and i["id"]=="LS66.3@28":
        args.update(from_site="肠胃外募原间",to_site="成积",transition=7,scope="course",
                    retention_required=True,attachment="脉")
    if n==2738 and r=="可能所着":
        out.update(strength="possible",quantifier="unspecified")
        args.update(site=v,process="成积",alternation="inclusive")
    if s in _SUBJECT_OPTIONS:
        alternatives=_SUBJECT_OPTIONS[s]
        guard=["or",*alternatives]
        out.update(subject="病者",guard=["and",guard,*i["conditions"]],quantifier="forall",
                   basis="沿用本项已有的或读，展开各备选主体，仍须满足同项其余条件。")
        args.update(antecedent=guard,scope="same_episode")
        if n==2733:
            out.update(basis="承圣人视其颜色，按本次所见颜面分读。不能用脏色配属、目色或小便颜色代入。")
            args.update(observation_site="面",method="望",alternative="太素作真色，所见须为真色")
    if i["id"]=="LS64.23@4":
        args.update(observation_site="面",method="望")
    if i["id"] in ("LS19.20@2","LS19.20@3","LS19.20@4"):
        args.update(observation_bearer="脾胃",yin="足太阴",yang="足阳明")
        out.update(basis="五邪此段限邪在脾胃。依太素，阳气指足阳明、阴气指足太阴。不可由同名直接替代营卫层次。")
    if n==2740 and s=="醉以入房汗出当风":
        out.update(subject="病者",conditions=["醉以入房","汗出","当风"],quantifier="forall",
                   basis="百病始生伤脾一支的三个条件按同一次经历连读。")
        args["antecedent"]=["and",*out["conditions"]]
    if i["id"]=="LS33.12@24" and v=="针陷肉肓并中气穴":
        out.update(predicate="requires",quantifier="definition")
        args.update(direction="only_if",claim="一下三下",required=["陷于肉肓","中气穴"])
    if i["id"]=="LS50.3@33" and v=="目大而不缄":
        args.update(site="目",conjunction=["目大","目神不固"],attribute="consolidation",firm=False)
    if i["id"]=="LS56.10@9" and v=="经年":
        args.update(relation="elapsed",duration_unit="年",duration_reference="经年")
    if i["id"]=="LS60.4@30" and v=="一日":
        out.update(predicate="duration_bound",strength="expected")
        args.update(event="死",comparator="at_most",amount=1,unit="日")
    if n==2624 and r=="位于" and (m:=re.fullmatch(f"第({_NUM})椎之间",v)):
        out.update(predicate="numbered_landmark",quantifier="definition")
        args.update(reference="脊椎",ordinal=_number(m[1]),site=s,region="背",axis="back_sequence")
    if n==2675 and r=="名为" and s=="年龄":
        age=_number(i["conditions"][0].removesuffix("以上").removesuffix("岁"))
        args.update(minimum_age=age,inclusive=True,unit="岁",upper_bound="unspecified")
        out["quantifier"]="definition"
    if n==2853 and r=="时间" and v in ("日渐早","日渐迟"):
        args.update(axis="onset_time",trend="earlier" if v=="日渐早" else "later")
    if n==2861 and s=="胃脘" and r=="表现":
        args.update(site="胃脘",state=v)
    if n==2864 and s=="本例多卧者":
        rows=[x for x in loc["items"] if x["subject"]==s]
        out.update(quantifier="instance",basis="问多卧，答此人。三项同为一例所见，不推出所有多卧者皆具三项。")
        args.update(scenario="多卧",example_features=[v if x["id"]==i["id"] else x["object"] for x in rows])
        _joint(out,rows,"observation")
    if r in ("病因","病机") and i["mode"]=="陈述" and not i["conditions"]:
        out.update(quantifier="unspecified")
        args.update(direction="effect_to_attribution",exclusive=False)
    if s=="病传" and n==2546 and r=="具有":
        out["quantifier"]="forall"
    if r in ("气","血","气血") and v in ("有余","不足","俱不足"):
        args["level"]="excess" if v=="有余" else "deficient"
    if r in ("第一","第二","第三","第四","第五") and s=="五逆":
        args.update(collection=s,ordinal=_number(r[1]),signs=v)
    if i["id"]=="LS78.4@5":
        args.update(distance_from_tip=_measure("一寸半" if "一寸半" in i["object"] else "半寸"))


# 沿用分项中的关系，只补充论元角色，组名不进入概念等价或递推。
_ROLES = (
    ("speaker","attitude_to","态度 忧虑 赞同 困惑 理解 认 敢 感受 领悟 认知 意愿 愿望 所求 闻于 所问"),
    ("agent","object_of_action","抚养 收取 拟议 受教 私览 受学 掌握 受业 学习 行 令 斋宿 行礼 祝告 接受 嘱 已通 秘藏 再问 迎 击 收藏 保存 自处 独劳神于"),
    ("claim","basis","原则 归结 纲纪 形式 论断 归因 取譬 缘由 命名缘由 要义 要点 所赖 所使 所贵 资格 使 准则 规律 所明 原称 经称 篇法 同法"),
    ("procedure","criterion","终止条件 成立所需 须待 所辨 验法 所警示 原文所警 原文数次 所警 先明 所定 审察 应对 取处 文中所取 文中所戒 另支 时限 违逆 所免 所守 审守 所忘 救治时点 治前 所伐 对象 自治时点 遭遇时点 治道 必限于"),
    ("procedure","action_or_target","内刺 外刺 止汗 兼治 过程 停 重复 保 疾泻 去 配合 补益 按腹 推之 兼 施治 后行 后用 切按调理 溃治 外涂 砭法 先行 述法 取处 预防 触犯 所便 按 切 文中体位 能取 信"),
    ("anatomical_source","connected_site","主藏 聚 充 系 内阅 荣 大会 别 所别 交 还入 流入 前输 输往 受于 灌注 伏行 分支 并行 伏出 下循 依于 下走 内积 传流 同行 积于 内干 禀气于 灌溉 分行 循 所溢 下合 中合 气血所出 上至 外通 上络 所留 朝 上属 后出 常营于 并于 常留 运行于 常行于 久留 下入 前伤 内熏 下陷 内连 复会 复大会 通行 上关 独行 所行 所出 覆盖"),
    ("process","path_or_site","离 积 气行 所行 行于 动向 往来 上行 偕行 同出 所走 始中 承接 所着 行时 出处 气流 来向 始入阴 复合 留舍 流溢 内搏 横连 出入 周行 传 受拘于 所蓄 能过 气量 同飞扬 淫于 侵袭 常行 随 起发 末"),
    ("condition","observation","表应 同候 可见性 邪在 逆在 所苦 兼见 色部 理想外候 形位 所病 患 所见人群 第一组所见 势 至鱼际 脉动 运行失常 第二组所见 诊候 应象 占候 所病者 嗜 余有 内有 闻"),
    ("condition","determinant","起因 病因条件 成形条件 能长久条件 发作条件 判断依据 始生条件 成生所赖 不死依据 区别依据 受伤于 伤于 受伤部位 所在 侵袭 贼伤 中 再中 因"),
    ("context","outcome","成 所将 具备 转变 受伤部位 伤于 导致 能伤 能危 能陷 害 能害 危害 残伤 长养 养 熏 温 见效 叙事结果 能尽者 失 通利 嗜好 足以 主动 消 达 相搏"),
    ("entity","counterpart","配 参合 相参 同度 合纪 上应 下应 分于 所立 起 风 所属 相互 以为基 以为楯 比照 合为 多出 增置"),
    ("bearer","feature","可度 可量 可及 色部 适用范围 仅限 形体 预后原数 规律 心性 所贵 针大小 针宽 距离 规律 体征 余有 论断 形位 可即柔 偏离 能明 资格 准备 具备"),
    ("event","temporal_value","死期 死期上限 病程 寿数 留时 见效 成时 起讫 后于 旺于 行时 分时 记序 时点 尽时 复居 始居 常行 大禁日 行期 时间 时序 应时 随变 始生 尽"),
    ("work","reference","写于 传承 保存 传 文中所指 文中所称 原文试例 盟约 年代 编者所计距今 地位 众称 再问 祝告"),
)
_SLOT = {rel:(x,y) for x,y,rs in _ROLES for rel in rs.split()}


def _typed_parameters(i,args):
    s,r,v=i["subject"],i["relation"],i["object"]
    if r in _SLOT and not (r=="传" and s!="圣人之道"):
        x,y=_SLOT[r]
        args.setdefault(x,s)
        args.setdefault(y,v)
    if r.endswith("条件") and "&" in v:
        args["requires"]=["and",*v.split("&")]
    if r in ("后于","先于"):
        args.update(earlier=v if r=="后于" else s,later=s if r=="后于" else v)
    if r in ("死期","死期上限","行期","寿数","留时","病程","编者所计距今"):
        if m:=re.fullmatch(f"({_NUM}|半)(日|月|岁|年|时|呼)",v):
            if (count:=_number(m[1])) is not None:
                args.update(quantity=_ratio(count,"duration",m[2]),operator="le" if r=="死期上限" else "eq")
    if r in ("月数","辰数","宿数","星数","舍数","合数","得数","味数","数至","推至"):
        if (count:=_number(v)) is not None:
            args.update(collection=s,cardinality=count)
    if r in ("数量","淫泆") and v=="不可胜数":
        args.update(collection=s,cardinality_known=False)
    if r in ("总刻数","水下") and v.endswith("刻") and (count:=_number(v[:-1])) is not None:
        args.update(quantity=_ratio(count,"duration","刻"))
    if r=="水下" and v=="三刻又七分刻之四":
        args.update(quantity=_ratio(Fraction(25,7),"duration","刻"))
    if r in ("合计奇分","奇分") and (m:=re.fullmatch(r"十分(身|脏)之([二四])",v)):
        args.update(quantity=_ratio(Fraction(_number(m[2]),10),"cycle",m[1]),
                    component="combined" if r=="合计奇分" else "single")
    if v=="一周又十分脏之八":
        args.update(quantity=_ratio(Fraction(18,10),"cycle","脏"))
    if r=="日行" and v=="半度":
        args["quantity"]=_ratio(Fraction(1,2),"cycle","度")
    if r=="间距" and v=="夹脊相去约三寸":
        args.update(quantity=_measure("三寸"),comparison="approximate",reference="脊")
    if r=="针宽" and (q:=_measure(v)):
        args["quantity"]=q
    if r=="至圊" and v=="两次":
        args.update(occurrences=2,days=1)
    if r=="得" and v in ("尺内一寸","寸内九分"):
        args.update(reference=v[:2],quantity=_measure(v[2:]))
    if r in ("深浅","信"):
        args.update(action=s,attribute=r,value=v)
    if r in ("气","血","气血","足太阳脉","太阳","少阳","阳明"):
        args.update(bearer=s,component=r,state=v)


def _path_group(loc,i,out,args):
    """记同一支的循行描述顺序。相邻不自动构成病传，更不能拼接分支。"""
    n = loc["line"]
    if not (2259<=n<=2273 or 2280<=n<=2291 or 2319<=n<=2334 or
            n in (2158,2353,2359,2367,2695,2696,2732,2771,2820)):
        return
    if i["relation"] not in ("起于","循行"):
        return
    rows = [x for x in loc["items"] if x["subject"]==i["subject"] and
            x["relation"] in ("起于","循行")]
    idx=next(j for j,x in enumerate(rows) if x["id"]==i["id"])
    group = ("collateral" if 2259<=n<=2273 else "divergent" if 2280<=n<=2291 else
             "sinew" if 2319<=n<=2334 else "circulation")
    args.update(trajectory_kind=group,branch=i["subject"],segment=i["object"],ordinal=idx+1,
                sequence_kind="description_order")
    if idx:
        args["previous"]=rows[idx-1]["object"]
    out.update(predicate="trajectory",quantifier="definition")
    _joint(out,rows,"step")


def _spread(loc, findings):
    """前六步按明列病位，末一步另需留着于脉。枚举的是证据子集，不将缺证作反证。"""
    rows=[i for i in loc["items"] if i["relation"] in ("始中","传舍") and i["subject"]=="虚邪"]
    end,=[i for i in loc["items"] if i["object"]=="息而成积"]
    raw=["皮膚","絡脈","經","輸","伏衝之脈","腸胃","募原之間","成積"]
    _require(findings["LS66.spread"]["data"]==raw and len(rows)==7 and
             all(term in loc["text"] for term in raw),"LS66.spread")
    sites=[i["object"] for i in rows]
    transitions=[]
    for pos,i in enumerate(rows[1:],1):
        x=math_binding(loc,i)
        _require(x["bind"]["from_site"]==sites[pos-1] and x["bind"]["to_site"]==sites[pos]
                 and x["conditions"]==["虚邪在"+sites[pos-1],*i["conditions"]],i["id"])
        transitions.append(dict(id=i["id"],at=sites[pos-1],to=sites[pos],requires=i["conditions"]))
    transitions.append(dict(id=end["id"],at=sites[-1],to="成积",requires=[end["subject"],*end["conditions"]]))
    counts=Counter()
    for bits in range(1<<len(transitions)):
        reached=0
        for j in range(len(transitions)):
            if not (bits & (1<<j)):
                break
            reached+=1
        counts[reached]+=1
    _require([counts[j] for j in range(8)]==[64,32,16,8,4,2,1,1],"LS66.spread")
    return dict(origin=rows[0]["id"],study="LS66.spread",transitions=transitions,
                limits="同一病程从皮肤起，留着于脉与稽留不去合为末段证据。所计为最多可推出的步数。",
                strongest_step_counts=[counts[j] for j in range(8)],
                proofs=[_NS+x for x in ("least_spread","path_exact","missing_stage","mixed_cases")])


def _alternates(lines, original):
    by_case = {}
    for loc in lines.values():
        for it in loc["items"]:
            delta = original(loc,it)
            if delta:
                case=delta["basis"].split("，")[0]
                by_case.setdefault(case,[]).append(it["id"])
    return by_case


def _remaining_roles(i,out,args):
    """依原句分开计数、比较、类比和阴性条件，原称数不据以计算发生率。"""
    k,s,r,v=(i[x] for x in ("id","subject","relation","object"))
    if k=="LS04.29@20":
        args.update(qualification="为工",knowledge=["年之所加","气之盛衰","虚实之所起"],
                    scope="用针者",direction="missing_knowledge_to_denial")
    elif r in ("可度","可量","可及") and k.startswith("LS11.18@"):
        args.update(agent="人力",measurement_target={"天":"天高","地":"地广","人力":"天高地广"}[s])
    elif k=="LS15.17@19":
        args.update(asserted=dict(event="死",count=2),denied=dict(event="生",count=2),
                    scope="人生",reading="原称")
    elif r=="针大小":
        args.update(comparator="similar_size",reference="氂",use=s)
    elif k=="LS26.11@15":
        args.update(instrument_count=9,channel_count=12,topic="阴阳之病")
    elif r=="心性":
        args.update(attribute="心性",quality=v,signs=i["conditions"])
    elif r=="色部":
        args.update(represented=s,facial_region=v,lateral=v=="夹两侧")
    elif r=="形位":
        args.update(compared="色形",features=["方圆","左右"],direction="appearance_to_shape")
    elif r=="偏离":
        args.update(action="偏离",baseline=v)
    elif k=="LS60.2@1":
        args.update(size="small",speaker="黄帝",topic="小针")
    elif r=="准备" and k.startswith("LS60.3@"):
        args.update(duration=1,unit="日",operation="谋" if v.endswith("谋") else "教",basis="analogy")
    elif r=="预后原数":
        args.update(deaths=10,survivals=1,denominator="unspecified",scope=s)
    elif k=="LS64.2@2":
        args.update(reference_number=5,scope="天地六合",relation="不离")
    elif k=="LS64.2@11":
        args.update(agent="伯高",object_kind="人型",number=25,ability="明辨")
    elif r=="命名依据":
        args.update(named=s,criterion=v,direction="locus_to_name")
    elif k=="LS71.9@5":
        args.update(axes=["阴","阳"],operator="exhaustive",scope="人")
    elif k=="LS71.16@13":
        args.update(observer="良工",contrast="粗者",criterion="粗者不见")
    elif r=="可即柔":
        args.update(state="柔",immediate=True,conditional_on=i["conditions"])
    elif k=="LS74.29@53":
        args.update(periodic=True,reference="天地同纪",subject="运行")
    elif k=="LS78.11@56":
        args.update(scope="individual",number=1,source="本论")
    elif r=="余有" and k.startswith("LS81.4@"):
        _require("何謂疽" in i["quote"] or "故命曰疽" in i["quote"],k)
        args.update(site="当其痈下",tissue=v,lesion="疽",stage="same_observation")
        out.update(conditions=["本段疽候"],basis="此句承何谓疽，筋骨良肉三者的否定限本段疽候下的同一处病灶。")


def _original_models(research,lines,findings):
    items={i["id"]:(l,i) for l in lines.values() for i in l["items"]}
    catalog={c["id"]:c for c in research["readings"]}
    def base(k):
        loc,i=items[k]
        delta=original_binding(loc,i)
        case=delta["basis"].split("，")[0]
        _require(loc["key"] in catalog[case]["keys"] and catalog[case]["sources"],(k,case))
        return delta
    positions=[]
    for n,row in enumerate(findings["LS50.back"]["data"]["back"],3):
        k=f"LS50.6@{n}"
        args=base(k)["bind"]
        adopted=math_binding(*items[k])["bind"]
        _require(args["ordinal"]==adopted["ordinal"]==row["index"] and
                 args["reference"]=="焦" and adopted["reference"]=="脊椎",k)
        positions.append([k,args["site"],args["ordinal"]])
    _require([x[-1] for x in positions]==[3,5,7,9,11,14],"LSC.2624.1")
    _require(base("LS33.12@24")["bind"]["required"]==["陷于肉盲","中气穴"] and
             base("LS33.12@26")["conditions"]==["针不陷盲"],"LSA.2504.a")
    _require(base("LS71.11@28")["conditions"]==base("LS71.11@31")["conditions"] and
             base("LS71.11@28")["object"]==items["LS71.11@31"][1]["object"],"LSC.2780.2")
    undecoded={}
    for k in ("LS26.26@16","LS47.32@2","LS47.35@18","LS78.14@9","LS81.3@112"):
        row=base(k)
        _require(row["predicate"]=="textual_reading" and row["bind"]["unresolved_slots"],k)
        undecoded[k]=dict(reading=row["basis"].split("，")[0],slots=row["bind"]["unresolved_slots"])
    # 固定已知痛甚；若所指未对齐，另一个未指明的症候可以不甚。
    comparisons=[dict(same_referent=same,pain_severe=True,referent_severe=severe,spasm=spasm)
                 for same in (False,True) for severe in (False,True) for spasm in (False,True)
                 if (not same or severe) and (not severe or spasm)]
    _require(any(not x["spasm"] for x in comparisons) and
             all(x["spasm"] for x in comparisons if x["same_referent"]),"LSA.2614.a")
    return dict(positions=positions,unresolved=undecoded,sign_comparisons=comparisons,
                attachment=dict(reading="LSA.2459.a",original=["手太阴"],adopted=["手太阴","足少阴"]),
                deadline=dict(reading="LSC.2870.11",days=100,
                              branches=[dict(urgent=x,unqualified=True,after_urgent=x is True,
                                             adopted_no_urgent=x is False) for x in (True,False,None)]),
                witness=dict(reading="LSC.2662.1",book="黄帝内经灵枢集注",section="水胀",
                             quote="久則離於臟腑之脂膜。如懷子之虛懸。",url="https://jicheng.tw/tcm/book/黃帝內經靈樞集註/index.html"),
                proofs=[_NS+"Original."+n for n in ("projection","same_axis","binding_iff","unresolved",
                        "criteria","bound_iff","common_condition","different_conditions","attachment")])


def _scope_bindings(loc,i,out,args):
    key=loc["key"]
    pos=int(i["id"].split("@")[1])
    if i["id"]=="LS26.13@3":
        out.update(object="口问",basis="此句愿得口问，岐伯接答先师口传后，黄帝方言愿闻口传。两次问语分列。")
        args.update(target="口问")
    elif i["id"]=="LS47.22@21":
        out.update(subject="传授者",basis="黄帝述先师所禁，坐私传之也。先师是所引禁令的来源。")
        args.update(agent="传授者",authority="先师",reported_by="黄帝")
    elif key=="LS01.8" and pos==14:
        points=[x["object"] for x in loc["items"][8:13]]
        _require(points==["井","荥","腧","经","合"] and
                 [x["object"] for x in loc["items"][5:8]]==["十二","十五","二十七气"],key)
        out.update(quantifier="forall",basis="每一经络之气的所行皆在五腧之中。未列逐气逐穴的对应，不推每一气遍历全部穴。")
        args.update(domain="二十七气",members=[dict(kind=kind,ordinal=j) for kind,total in
                    (("经脉",12),("络脉",15)) for j in range(1,total+1)],targets=points,
                    distribution="each_within_collection",direction="member_to_range")
    elif key=="LS01.17" and pos in (3,4):
        pairs=[dict(channel=c,foot=x,hand=y) for c,x,y in
               (("太阳","膀胱","小肠"),("阳明","胃","大肠"),("少阳","胆","三焦"))]
        out.update(quantifier="forall",basis="六腑出足三阳、上合于手。依类经三组手足配属解，未说六腑每一腑皆出三条足经。")
        args.update(domain="六腑",members=[p[name] for p in pairs for name in ("foot","hand")],
                    paired_channels=pairs,limb="足" if pos==3 else "手",
                    distribution="by_pair",direction="member_to_channel_pair")
    elif i["id"] in ("LS01.25@2","LS26.23@2","LS33.15@1"):
        out.update(quantifier="forall",basis="限定本句两类入口之物，各依原文终点，不用入胃代入口。")
        args.update(members=list(i["subject"]),distribution="each",direction="source_to_target")
    elif i["id"] in ("LS15.14@11","LS37.7@14"):
        out.update(quantifier="forall",basis="五脏六腑各承本句所受。区分受气于谷与受于冲脉。")
        args.update(members=["心","肝","脾","肺","肾","胆","胃","大肠","小肠","膀胱","三焦"],
                    distribution="each",direction="recipient_to_source")
    elif key=="LS19.37" and pos in (25,32,37,42,47,52):
        prior=loc["items"][pos-2]
        _require(prior["relation"]=="索" and prior["subject"]==i["subject"] and i["conditions"]==["不得"],i["id"])
        need="索"+prior["object"]+"不得"
        out.update(guard=["and",*prior["conditions"],need],
                   basis="依类经读不得、索之。承本支前索的兼候，前索不得才续索。太素有禁索读法，另列试验。")
        args.update(preceding_target=prior["object"],previous_outcome="不得",prior_source=prior["id"],
                    competing_reading="不得索",competing_force="forbidden")
    elif key=="LS19.37" and pos in (35,40,45,50):
        prior=loc["items"][pos-2]
        _require(prior["subject"]==i["subject"] and prior["conditions"],i["id"])
        out.update(conditions=list(prior["conditions"]),basis="热病本支所用针承前列病候，不能由主症单独取用。")
        args.update(prior_source=prior["id"],site=prior["object"])
    elif key=="LS19.40" and pos==3:
        prior=loc["items"][1]
        out.update(conditions=list(prior["conditions"]),time=dict(op="after",reference=prior["object"],scope="episode"),
                   basis="头脉痛、心悲善泣还需头动脉反盛，后调是本支次序，不预设已刺。")
    elif key=="LS33.8" and 19<=pos<=22:
        out.update(basis="气在臂足先去络血、后取荥输是一组所议次序。另两支不下、不知才须先有未应。")
    elif key=="LS50.10" and pos==14:
        out.update(time=dict(op="after",reference="按其处良久",scope="episode"),
                   basis="卫气取此者必先按，久应于手乃刺。气应是条件，先按后刺是所述次序。")
    elif key=="LS71.16" and pos==44:
        out.update(conditions=["气下"],basis="官能补法以气下为疾出的时点，不从补法名直接推出气已下。")
    elif key=="LS19.37" and pos in (72,73,74):
        # 「且」取将然；「及」分支范围另以马注合读试验。尚未说明已出汗。
        scope=["or","汗将出",["and","脉顺","可汗"]]
        actions=[] if pos==72 else ["已泻所列四穴" if pos==73 else "已补所列四穴"]
        out.update(guard=["and",scope,*actions],
                   basis="热病汗且出按将出之势。依类经分汗将出、脉顺可汗两支。写之、补之指此段四穴，须另给相应操作。")
        args.update(sites=["鱼际","大渊","大都","大白"],anticipation="汗将出",antecedent_ref="LS19.37@72",
                    competing_guard=["and","汗未甚出","脉顺","可汗",*actions],
                    competing_basis="马莳合读汗未甚出、其脉亦顺。未甚出不补定汗量。")
        if actions:
            args.update(required_action=actions[0],outcome_after=actions[0])
    elif key=="LS19.37" and pos==9:
        out.update(guard=["and","可刺","已急取","不汗出"],
                   basis="不汗出则泄承可刺者急取之，依类经指虽未汗出邪亦泄。集注另有从下泄读法。")
        args.update(previous_event="急取",outcome_sense="邪泄",other_reading="从下泄")
    elif key=="LS74.2" and pos==17:
        out.update(strength="expected",basis="论疾诊尺病且出为将然。集注释出于外，类经释渐愈，太素另作汗且出。")
        args.update(aspect="anticipated",object_readings=["病将外出","病将渐愈","汗将出"],actual_sweat=None)
    elif key=="LS08.11" and pos in (10,11):
        out.update(guard=["and","脉动","脉实","脉疾"] if pos==10 else ["and","脉虚","脉徐"],
                   basis="终始承足大指之间三脉的按诊。实与疾同需，虚与徐同需。脉疾不作操作须疾。")
        args.update(pulse_site="足大指之间三脉",same_observation=True)
    elif key=="LS19.26" and pos==4:
        out.update(guard=["and",["not","臂恶寒"]],basis="下齿龋承上句臂恶寒。须同臂明确不恶寒，不借全身恶寒代入。")
        args.update(observation_site="臂")
    elif key=="LS26.3" and pos in (5,6,9,10,11,12):
        term={5:"能言",6:"能言",9:"恶清饮",10:"恶清饮",11:"耳痛",12:"耳痛"}[pos]
        out.update(guard=["and",["not",term] if pos%2 else term],
                   basis="杂病分喉痹能否言、齿痛是否恶清饮、聋者耳痛与否。各按同处明证，异处疼痛不能替代。")
        args.update(observation_topic=term)
    elif (key=="LS47.26" and pos in (17,18)) or (key=="LS47.27" and pos in (27,28)):
        site="人迎" if key=="LS47.26" else "寸口"
        out.update(guard=["and",["not",site+"盛"],["not",site+"虚"]],
                   basis="禁服不盛不虚指本段脉位的两项明否，未给盛虚或另一部的盛虚均不足。")
        args.update(pulse_site=site,same_observation=True)
    elif key=="LS81.3" and pos in (123,124,125):
        out.update(guard=["and",["not","赤黑"],*i["conditions"][1:]],
                   basis="脱痈不赤黑否定本处赤黑合色。未治与经治不衰、未斩另辨，不把未记颜色当作不赤黑。")
        args.update(negated_feature="赤黑",observation_site="足指")
    elif key=="LS04.29" and pos==3:
        out.update(time=dict(op="phase",phase="按绝其脉前",scope="procedure"),
                   basis="官针脉浅勿刺承下文按绝其脉乃刺，依马莳限初时。未记按诊阶段不作按前。")
        args.update(next_phase="LS04.29@4",alternative="勿刺若独立读，须另解下句乃刺的适用对象。")
    elif key=="LS08.18" and pos in range(1,14,2):
        args.update(precedes="刺",counterpart=f"LS08.18@{pos+1}")
        out.update(basis="终始相邻两句先后相反。本项所述状态在先，不能由任意既往史触发。")
    elif key=="LS19.37" and pos==102:
        # 总句回指九项各自完整的证据。第四、第七项沿用相应分支，不能补一条独立的九者病类。
        branches=[]
        refs=[]
        for j in range(84,101,2):
            rule=loc["items"][j-1]
            _require(rule["mode"]=="禁" and rule["subject"]=="热病" and rule["conditions"],rule["id"])
            detail={}
            ls_limits.apply(loc,rule,detail,{})
            branches.append(detail.get("guard",["and",*rule["conditions"]]))
            refs.append(rule["id"])
        out.update(subject="热病",guard=["and",["or",*branches]],
                   basis="凡此九者回指本段九项，任一项完整才可援用，不增设第十项。")
        args.update(context="热病",summary_of=refs)
    elif key=="LS74.21" and pos in (65,66):
        _require([u["object"] for u in loc["items"][60:64]]==
                 ["遍身大热","狂而妄见妄闻妄言","足阳明","大络"],i["id"])
        out.update(conditions=["遍身大热","狂","妄见","妄闻","妄言","视足阳明及大络"],
                   basis="推而散之本段先有遍身大热、狂而妄见妄闻妄言，视足阳明及大络，才分虚与血实。")
        args.update(examined=["足阳明","大络"],preceding=[f"LS74.21@{j}" for j in range(61,65)])
    elif key=="LS50.3" and 2<=pos<=12:
        # 「余见其然」承四组所见；末组见难与痛须合观。
        group=next(g for g in ((2,3),(4,5),(6,7),tuple(range(8,13))) if pos in g)
        profile=i["subject"]
        out.update(quantifier="instance",attribution="reported_observation",attributed_to="黄帝",
                   basis="论勇黄帝自述余见其然。按勇怯和能否忍痛分四例，少俞的解释另列。")
        args.update(case_domain="reported",brave=profile.startswith("勇"),
                    tolerates_pain="不忍痛" not in profile)
        if pos>=8:
            out["conditions"]=["见难","见痛"]
        _joint(out,[loc["items"][n-1] for n in group],"observation")
    elif i["id"]=="LS50.4@9":
        out.update(conditions=["酒入胃"],basis="论勇末句气衰则悔承怯士得酒一段，不能只因气衰就断其悔。")
        args.update(previous_event="酒入胃",phase="气衰")
    elif key=="LS78.14" and (1<=pos<=13 or pos in (52,53)):
        place="清冷台" if pos<=13 else "东苑"
        out.update(quantifier="instance",attribution="reported_observation",attributed_to="黄帝",
                   basis="大惑论黄帝自述。登台中阶与往返东苑分两段，后者明确每至则惑，去之则复。")
        args.update(case_domain="reported",reporter="黄帝",place=place,repeat=pos>=52)
        if pos==4:
            out["conditions"]=["登清冷台","中阶回顾","匍匐前行"]
        if pos>=52:
            args["phase"]="到达" if pos==52 else "离开后"
    elif key=="LS60.16" and pos==2:
        out.update(quantifier="instance",attribution="reported_observation",attributed_to="黄帝",
                   basis="动输问今有其卒然遇邪气一例，所举会失非所有同类情形的必然结论。")
        args.update(case_domain="reported",observation_context=i["conditions"])
    elif key=="LS78.11" and 1<=pos<=5:
        out.update(attribution="quoted",attributed_to="黄帝所闻",
                   basis="岁露论问辞以余闻引出寒暑开闭，少师以不然答后面的问法。本项只记问者所据。")
        args["source_role"]="question_premise"
    elif key=="LS78.10" and pos in (27,28,34,35,36):
        out.update(attribution="quoted",attributed_to="黄帝所问",
                   basis="岁露论复问中的所据与岐伯答词分列。另有前文陈述者仍依原分项生效。")
        args["source_role"]="question_premise"
    elif key=="LS78.10" and pos in (13,14,15):
        out.update(conditions=["卫气日下一节"],basis="卫气之行风府，日下一节；日次限定所至部位，不是先要观察到同一结论。")
        args.update(actor="卫气",sequence="风府下行",day=i["time"])
    elif key=="LS78.10" and pos==26:
        out.update(time=dict(op="repeat",unit="day",interval=2,scope="course"),
                   basis="岁露论次日乃畜积而作承不能日作；据马莳、张志聪注与素问疟论释间日发作。")
        args.update(source_time="次日",preceded_by="蓄积",daily=False,reading="间日")
    elif i["id"] in ("LS19.42@5","LS19.42@9"):
        time=dict(op="before",first="取手",second="取足",scope="episode")
        out.update(time=time,strength="advised",basis="耳聋与耳鸣两支各自给出处置次序，无需预先实施才能援用。")
        args.update(order=time,action="取",first_site="手",second_site="足")
    elif i["id"]=="LS78.20@8":
        out.update(time=dict(op="before",first="明形志苦乐",second="取治",scope="episode"),
                   basis="先明形志苦乐是取治前的要求；下一项定乃取之才以前者已定为前件。")
    elif key=="LS19.42" and pos in (20,21,22,23):
        out.update(conditions=["病不可已",*i["conditions"]],
                   basis="风痹淫泺一段承病不可已者。久则目眩另留久字，未把全组均限定为久。")
    elif i["id"]=="LS56.14@11":
        out.update(conditions=["有热"],basis="贼风答辞其有热则汗出，汗出则受风，按本段有热之汗接读，不推广到所有汗出。")
        args.update(previous_condition="有热",application_scope="同一发作")


def _wording(lines):
    """重放经过公共条件解析的实际式，防止将然词被拆成两个现症。"""
    from global_math import contextualize, normal_forms, proposition

    def get(k):
        head,n=k.split("@")
        loc=by_key[head]
        item=loc["items"][int(n)-1]
        return proposition(loc,item,classify(loc,item),contextualize(loc,item,{}))

    def matches(tree,given):
        return any(all(given.get(x) is sign for x,sign in branch) for branch in normal_forms(tree))

    by_key={l["key"]:l for l in lines.values()}
    terms=[get(f"LS19.37@{i}") for i in (72,73,74)]
    _require("熱病而汗且出，及脈順可汗者，取之魚際大淵大都大白，寫之則熱去，補之則汗出，" in lines[2416]["text"],
             "热病且出")
    trials=[]
    for given,hits,ma in (
            ({},[],False),({"汗出":True},[],False),({"汗":True,"出及脉顺可汗":True},[],False),
            ({"汗将出":True},[72],False),({"脉顺":True},[],False),({"可汗":True},[],False),
            ({"脉顺":True,"可汗":True},[72],False),({"汗未甚出":True,"脉顺":True,"可汗":True},[72],True),
            ({"汗将出":True,"补":True},[72],False),({"已补所列四穴":True},[],False),
            ({"汗将出":True,"已补所列四穴":True},[72],False),
            ({"脉顺":True,"可汗":True,"已泻所列四穴":True},[72],False),
            ({"汗将出":True,**{"已补"+s:True for s in ("鱼际","大渊","大都","大白")}},[72,74],False),
            ({"脉顺":True,"可汗":True,**{"已泻"+s:True for s in ("鱼际","大渊","大都","大白")}},[72,73],False)):
        actual=[j for j,f in enumerate(terms,72) if matches(f["when"],given)]
        competing=matches(terms[0]["args"]["competing_guard"],given)
        _require(actual==hits and competing==ma,("汗候",given,actual,competing))
        trials.append(dict(given=given,adopted=actual,ma=competing))
    for k,expected in (
            ("LS08.11@10",["and","脉动","脉实","脉疾"]),("LS08.11@11",["and","脉虚","脉徐"]),
            ("LS19.37@9",["and","可刺","已急取","不汗出"]),
            ("LS19.37@16",["and","脉尚躁","喘","复热"]),
            ("LS19.26@4",["and",["not","臂恶寒"]]),("LS26.3@5",["and",["not","能言"]]),
            ("LS26.3@9",["and",["not","恶清饮"]]),("LS26.3@11",["and",["not","耳痛"]]),
            ("LS26.3@12",["and","耳痛"])):
        _require(get(k)["when"]==expected,k)
    for k,site in (("LS47.26@17","人迎"),("LS47.26@18","人迎"),("LS47.27@27","寸口"),("LS47.27@28","寸口")):
        guard=get(k)["when"]
        _require(matches(guard,{site+"盛":False,site+"虚":False}) and
                 not matches(guard,{site+"盛":False}) and not matches(guard,{site+"虚":False}),k)
    for n in (123,124,125):
        _require(get(f"LS81.3@{n}")["when"][1]==["not","赤黑"],"脱痈合色")
    _require(get("LS81.3@123")["unless"]==["or",["and","经治不衰","未斩"]] and
             get("LS66.9@9")["unless"]==["or",["and","颇有阴","阴阳离合难"]],"合取例外")
    _require(get("LS74.2@17")["strength"]==get("LS19.37@12")["strength"]=="expected","将然")
    return dict(tests=trials,scope="同一热病例中，按所给证据比较张介宾分读、马莳合读。这里只比较马注的所取条件。",
                witnesses=[dict(book=b,section=part,quote=q,url=f"https://jicheng.tw/tcm/book/{b}/index.html")
                  for b,part,q in (
                    ("類經","针刺四十","熱病陽氣外達、脈躁盛者，汗且出也。陽證得陽脈者，脈之順也。皆為可汗"),
                    ("黃帝內經靈樞註證發微","热病","熱病而汗且出，但未甚出也，其脈亦順，非不可治之脈也。"),
                    ("類經","针刺四十","若察其可刺者當急取之，雖不汗出，則邪亦從而泄矣。"),
                    ("黃帝內經靈樞集註","热病引沈亮宸","如邪在陽分。即出其汗。在陰分即從下泄。"),
                    ("黃帝內經太素","尺诊","尺脈盛而滑者，汗將出。平按：《靈樞》汗作病。"),
                    ("類經","诊尺论疾","故不久當愈。出，漸愈之謂。"),
                    ("黃帝內經靈樞集註","论疾诊尺","其脈盛而滑者。知病且出於外也。"),
                    ("類經","刺头项七窍病","但臂惡寒者多虛，故宜補；不惡寒者多實，故宜瀉。"),
                    ("黃帝內經靈樞註證發微","杂病","此言耳聾者，當審其痛與不痛，而分經以刺之也。"))])
