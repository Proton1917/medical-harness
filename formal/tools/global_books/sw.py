"""《素问》分项、旧条件表与全局模型的对照。原文切片和专题结果均从正式导出读回。"""
from collections import Counter
from . import sw_scope, sw_limits, sw_anaphora
from itertools import product
import re


LEAN = "MedicalHarness.Global.Books.SW."


def require(ok, where):
    if not ok:
        raise ValueError(f"《素问》分项或模型对照不符，{where}")


def rows_by_line(research):
    rows = {x["line"]: x for x in research["locations"] if x["book"] == "素问"}
    for row in rows.values():
        for n, it in enumerate(row["items"], 1):
            start, end = it["start"], it["end"]
            require(it["id"] == f"{row['key']}@{n}" and
                    0 <= start < end <= len(row["text"]) and
                    row["text"][start:end] == it["quote"], it["id"])
    return rows


def amounts(row, studies):
    """《血气形志》只在常数六项内允许血、气两分量调序。"""
    out = []
    require(len(row["items"]) >= 7, row["key"])
    for i, name, raw in zip(row["items"][1:7], ("太阳","少阳","阳明","少阴","厥阴","太阴"),
                        ("太陽","少陽","陽明","少陰","厥陰","太陰")):
        q = i["quote"]
        require(q[:3] == raw + "常" and q[3:-1].replace("氣","气") == i["object"] and
                i["subject"] == name and i["relation"] == "常态" and i["mode"] == "陈述" and
                not (i["conditions"] or i["exceptions"] or i["time"]), i["id"])
        parts = {q[4]: q[3], q[6]: q[5]}
        require(set(parts) == {"血","氣"} and set(parts.values()) <= {"多","少"}, i["id"])
        title = parts["血"] + "血" + parts["氣"] + "气"
        for fid in ("X19.conflict", "X19.selection"):
            cell, = [x for x in studies[fid]["data"]["常数"] if x["经名"] == name]
            require(cell["血气形志"] == title, fid)
        out.append(dict(id=i["id"], channel=name, blood=parts["血"] == "多", qi=parts["氣"] == "多"))
    return out


def seasonal_cases(rows, readings):
    """按所有给定输入验算，前件可并见与同一后果须分别检查。"""
    evidence = []
    for n, j, quote, time, mode, needs, obj in (
        (72, 6, "冬傷於寒，春必溫病。", "春", "陈述", [], "必温病"),
        (106, 24, "故曰冬傷於寒，春必溫病。", "春", "陈述", [], "必温病"),
        (82, 2, "故藏於精者，春不病溫。", "春", "否定", ["冬藏精"], "温病"),
        (81, 5, "秋不病風瘧，", "秋", "否定", ["冬不按蹻"], "风疟"),
        (82, 3, "夏暑，汗不出者，秋成風瘧。", "秋", "陈述", ["夏暑","汗不出"], "风疟"),
    ):
        i = rows[n]["items"][j-1]
        require((i["quote"], i["time"], i["mode"], i["conditions"], i["object"]) ==
                (quote, time, mode, needs, obj) and not i["exceptions"], i["id"])
        if n in (72,106):
            require(i["subject"] == "冬伤寒" and i["relation"] == "预期", i["id"])
        evidence.append(i["id"])
    require("冬不按蹻统领" in readings["SWA.81"]["preferred"] and
            "冬藏精" in readings["SWA.82"]["preferred"], "冬季条件的采用依据")
    labels = ["王注冬不按蹻则藏精", "春必温病落实为病温", "冬不按蹻统领秋不病",
              "秋成风疟落实为病风疟", "冬伤寒", "冬藏精", "冬不按蹻", "夏暑", "汗不出"]
    conclusions = ["藏精", "春必温病", "春病温", "秋成风疟", "秋病风疟"]
    values = list(product((False, True), repeat=len(conclusions)))
    witnesses = {}
    failed = []
    for edges in product((False,True), repeat=len(labels)):
        c, spring, scope, autumn, cold, stored, rest, heat, dry = edges
        key = frozenset(k for k, yes in enumerate(edges) if yes)
        models = [(a,b,d,e,f) for a,b,d,e,f in values if
                  (not stored or a) and (not (c and rest) or a) and (not cold or b)
                  and (not (spring and b) or d) and not (a and d)
                  and not (scope and rest and f) and (not (heat and dry) or e)
                  and (not (autumn and e) or f)]
        if not models:
            failed.append(key)
            continue
        least = (stored or (c and rest), cold, spring and cold, heat and dry, autumn and heat and dry)
        require(least in models, "季序赋值")
        witnesses[key] = least
    cores = [a for a in failed if all(a - {k} in witnesses for k in a)]
    require({tuple(sorted(a)) for a in cores} == {(1,4,5),(0,1,4,6),(2,3,6,7,8)}
            and (len(witnesses),len(failed)) == (419,93)
            and all(any(core <= a for core in cores) for a in failed), "季序冲突覆盖")
    withheld = {
        "SW03.7@10": "魄汗未尽之风疟没有指定本次秋季。",
        "SW03.20@8": "秋善病风疟只记倾向。",
        "SW17.39@8": "据呼吸、脉动、躁及尺热所诊未与同一人次春对齐。",
        "SW31.18@4": "夏至前的伤寒成温与本项冬伤未给同一病程、同一时间。",
        "SW71A.14@6": "太阳司天初之气所列民病未指向特定藏精者。",
        "SW71A.31@8": "少阳司天初之气所列病候不分配给每一位藏精者。",
    }
    require({i["id"] for row in rows.values() for i in row["items"]
             if i["object"] in {"温病","必温病","病温","风疟"}} == set(evidence) | set(withheld), "同名病候")
    return dict(evidence=evidence, withheld=withheld, reading=["SWA.81","SWA.82"],
                background="同一病程从冬到次秋。两处冬伤寒共一条。固定冬伤寒则春必温病、藏精则春不病温、夏暑且汗不出则秋成风疟。附加注解、作用域和应验分别检验。未给不当作明示否定，善病不当作实发。",
                parameters=labels, outcomes=conclusions, satisfiable=len(witnesses),
                unsatisfiable=len(failed),
                cores=[dict(enabled=[labels[k] for k in sorted(core)],
                            deletions={labels[k]: list(witnesses[core-{k}]) for k in sorted(core)})
                       for core in cores],
                old=["SW03.positions","SW03.quarters","SW03.winter","X05.spring"],
                proofs=[LEAN+n for n in ("autumn_sources","necessary","sufficient",
                                          "all_cycles_iff","as_course_valid","separate_cycles")])


_DEFINES = frozenset("定义 称为 兼称 命名 名称 原称 别称 分型 分类 命名依据".split())
_PARTS = frozenset("列举 例举 构成 分 条件 必要条件 佐数 君数 臣数 前提 设定 列次 所包 内容 条目".split())
_DOMAINS = {
    "数量": "数量 总数 合计 寸 度数 取数 寿命 年限 篇数 组数 数 复数 常数 痏数 正化度列值 正化日列值 推数 壮数 长度 间距 距离 原记间距 深度 用量 丸大 服数 火量 服量 天数 气数 行列",
    "类属": "属 归属 属表 归 同类 分型 分类 列举 例举 称为 类 别称 名称 定义 命名 在天 在地 在地为 归向 统属 岁类 上应 分 列次",
    "器官部位": "表里 病位 部位 俞位 位于 循行 上络 入通于 在藏 在窍 在体 开窍于 内舍 走 结于 络 所居 右 左 右寸 左寸 寸口 体位 部于 邪在 居于 起于 止于 通于 舍于 输于 行于 会于 外在 诊处 朝向 胜者 藏于 藏精于",
    "症候": "表现 病候 病候一 病候二 病候三 病候四 民病 民况 脉象 诊断 脉动 征兆 征象 先兆 病形 症状 余候 发暴 善病 多病 梦 诊候 汗出 民应 色 发象 发作 候 病势 预后",
    "病因": "所因 因 共因 原因 病机 皆属 所述病机 伤 伤及 伤于 受伤于 受伤原因 所伤 源于 本于 病本 致病条件 失于 受邪 先受邪 归因 受病 淫气伤 淫气害 淫气病 发于 生于 病出 受阻 受阻于",
    "传变": "传变 传为 传于 传入 藏传 转变 转归 移于 转为 病程 所述转归 反病 胜复 来复 复 胜 复气 胜气 复象 反胜者 变化 化为 后继 失守 失守机制 变疫 变候 死于 迁移 预期 后果 致 变 至而死",
    "治则": "治 治则 治法 治以 取治 刺 刺法 灸 补 泻 补泻 补法 写法 散法 缓法 收法 治于 治保 宜用 佐以 主治 取效方式 另取 另法 诊法 处置 处理 还刺 远避 趋避 逆治 用味 写味 补味 坚味 收味 泄味 润味 缓味 耎味 犯 上位药食 中位药食 下位药食",
    "制法": "制法 炊用 服法",
    "方剂": "方制 君数 臣数 佐数",
    "时间": "岁支 当令 时令变化 物候 气候 纪候 先于 早至 晚至 徐至 天数起刻 天数终刻 时序 次序 顺序 时点 时间 周期 日 久新 发时 死时 病时 同列岁组 气次 初候 间隔 先后 时差 卧时 期 应时 起时 起刻 令行 时化 常候 列运 统运 主运 主时 中运 在泉 司天 上临 下加 上位 中位 下位 司地 司化 运 本运",
    "文献": "作序时间 署名 题署 出处 引入 引出 转引 引述 叙事 异文 异读 原读 校作 句读 对读 回指 受书 传承 诵读 搜采 过失 所学 传习",
}
_DOMAIN = {rel: name for name, terms in _DOMAINS.items() for rel in terms.split()}
_INACTIVE = {
    "设问": "作为待判问题，问中条件按假设保留，反问不直接改作断言。",
    "设例": "仅作本段设定的例子，未给条件不补齐，不能推广给所有人或岁次。",
    "推测": "保留说话人的推断，不能当作已经发生。",
    "待考": "本处有文字疑点，保留原句及候选，暂停据此正推。",
    "异文": "只在选定的校读分支核查，不与本句另一读法叠加。",
    "语境": "用于确定发言者、上下文或篇章位置。",
}
_MODES = {
    "陈述": "按明说方向取判断，不倒推。",
    "否定": "只否定本项所指，未提及的仍未知。",
    "宜": "保留所宜，不推出实际施行或有效。",
    "禁": "保留禁令，不据此反推从未施行。",
    "可": "保留可能或许可，不推出必然。",
}


def domain(loc, it):
    if it["id"] in sw_anaphora.DOMAINS:
        return sw_anaphora.DOMAINS[it["id"]]
    r = it["relation"]
    if it["layer"] in {"序跋","校语"} or it["mode"] == "语境":
        return "文献"
    if loc["line"] == 518 and r == "常态":
        return "数量"
    if 1320 <= loc["line"] <= 1326:
        return "传变" if r != "死时" else "时间"
    if it["subject"] == "方制" or it["layer"] == "方文" and r not in _DOMAIN:
        return "方剂"
    if loc["batch"]=="SW70A" and r=="结果" and it["quote"].startswith("其果"):
        return "类属"
    if r in _DOMAIN:
        return _DOMAIN[r]
    if it["mode"] == "设例":
        return "实例"
    if it["mode"] in ("宜","禁") or r == "动作" and 1000 <= loc["line"] <= 1327:
        return "治则"
    if r == "结果":
        if loc["batch"] in {"SW50","SW63","SW74D"}:
            return "治则"
        if loc["batch"] in {"SW03","SW19","SW29","SW31","SW35","SW39","SW42","SW46","SW56","SW62"}:
            return "传变"
    if r in {"藏","所主","功能","作用","官职"} and it["subject"] in {
            "心","肺","肝","脾","肾","胃","胆","大肠","小肠","膀胱","三焦","五脏","六腑"}:
        return "器官部位"
    if r in {"属性","状态","特点","常态"} and "脉" in it["subject"]:
        return "症候"
    if r in {"比拟","比喻","所指","解释","提问"}:
        return "文献"
    if r in {"生","化","对应","上见","德化","令","政","气","畜","虫","谷","间谷"} and loc["batch"] in {
            "SW66","SW68","SW69","SW70A","SW70B","SW71A","SW71B","SW71C"}:
        return "类属"
    if it["time"]:
        return "时间"
    return "其他"


def classify(loc, item):
    mode, rel, layer = item["mode"], item["relation"], item["layer"]
    n, index = loc["line"], int(item["id"].split("@")[1])
    area = domain(loc, item)
    limit = ""
    if mode in _INACTIVE:
        kind, scope = mode, _INACTIVE[mode]
    else:
        if layer == "序跋":
            kind = "观点" if rel in {"评价","批评","目的","比拟","声称"} else "记载"
        elif layer in {"引文","注文","校语"} or rel in {"自述","所述后果","比拟","比喻","评价","引述"}:
            kind = "观点"
        elif rel in _DEFINES:
            kind = "定义"
        elif rel in _PARTS or n == 1206 and index <= 10:
            kind = "组成"
        elif (mode in ("宜","禁","可") or item["conditions"] or item["exceptions"] or
              rel in {"预期","皆属","诊断","治法","预后","规则","治则","所述病机"} or
              "則" in item["quote"] or "必" in item["quote"]):
            kind = "规则"
        elif rel in {"有","具有","状态","表现","病候","属性","特性","形状","动作","结果","物候","数量","脉象"}:
            kind = "事实"
        else:
            kind = "关系"
        scope = _MODES[mode]
        if kind == "观点":
            scope = "仅归于本层发言者。" + scope
        if item["conditions"] or item["exceptions"]:
            scope += "同一对象须满足全部条件并有依据排除所列例外。"
        if item["time"]:
            scope += "限所列时序。"

    if item["id"] == "SW56.33@8":
        limit = "气穴按旧校前文四名计得364或366，差额无据补足。"
    elif item["id"] == "SW56.58@8":
        limit = "气府两种扣重法皆得365，尚不能确定同一穴名录。"
    elif item["id"] == "SW73.19@43":
        limit = "总称五失守，实列心脾肾肝四段，未据此补第五段。"
    elif n == 1079 and index >= 17:
        limit = "九数、分度和候法的逐一对应尚无定读。"
    elif n == 1161 and 3 <= index <= 6:
        limit = "太素有除字，折臂与失枕两种断句的施治对象未定。"
    elif n == 1395 and rel == "令":
        limit = "北方所令的括内补词无定本。"
    elif n == 2130 and 43 <= index <= 45:
        limit = "明列阳明，缺少太阳不退位的独立岁例，不能推补第六组。"
    elif mode == "推测":
        limit = "缺少把有关" + rel + "的推测提升为断言的依据。"
    elif any("或" in c for c in item["conditions"]) and n != 1327:
        limit = sw_limits.LIMITS[item["id"]]

    if n == 1195 and index == 11:
        scope = "总称五十九穴。底本四组共49，另据传本补10，不写回底本。"
    elif n == 518 and 2 <= index <= 7:
        scope = "本篇该经的血、气多少各占一位。只调序，跨篇同值另验。"
    elif n == 1206 and index <= 10:
        scope = "五项各列两类状态。不给定病人和时点，不主张同时并见。"
    elif n == 1319 and item["time"]:
        scope = "同一病程的指定事件对按原次序取治。反序须另有原条。"
    elif 1320 <= n <= 1326:
        scope += "限以次相传，日数是相邻间隔，末候须持续不已。"
    elif 1634 <= n <= 1733 and rel in {"司天","中运","在泉","同列岁组","上位","中位","下位","属表"}:
        scope = "六元正纪按干支和所在位置对齐，前后表缺项保留来源差别。"
    elif (n == 1901 and index in (3,4)) or n == 1909:
        scope = "胜复须区分普通与客主之胜。常位不保证事件实发。"
    elif n == 1925 and 10 <= index <= 15:
        scope += "原引与王注的所禁分开。同一方次同时遵守远近和汗下是附加条件。"
    elif n == 1937:
        scope = "六气之所从，不能直接转为治本、治标的处置。"
    elif rel == "皆属" and 1959 <= n <= 1961:
        scope = "对满足本项全部病候的每一例正向归属，不能倒推病候或排他病因。"
    elif n in (72,106) and item["object"] == "必温病":
        scope += "冬伤寒则次春必温病，两处引证共用此规则。预期和病温的对齐另验。"
    elif n == 81 and index <= 6:
        scope += "依校读承冬不按蹻，不把善病当作已发病。"
    elif n == 82 and index in (2,3):
        scope += "按同一病程由冬到次秋，各季结果另验。"
    return dict(kind=kind, domain=area, scope=scope, limit=limit)


def calendar(rows, studies):
    """在第一列经名、第二列音名、第三列经名这个投影上比较，保留前后表全部行。"""
    front = {}
    for n in range(1634,1680):
        if n not in rows:
            continue
        items = rows[n]["items"]
        names = [i for i in items if i["relation"] == "属表"]
        if not names:
            continue
        places = [i for i in items if i["relation"] in ("司天","中运","在泉")]
        require([i["relation"] for i in places] == ["司天","中运","在泉"], n)
        triple = [i["object"] for i in places]
        for i in names:
            y = i["subject"][:-1]
            require(i["subject"] == y + "年" and i["object"] == triple[0] + "司天" + triple[1] + "运", i["id"])
            record = front.setdefault(y, dict(ids=[v["id"] for v in places], seats=triple))
            require(record["seats"] == triple, i["id"])
            record["ids"].append(i["id"])
    require(len(front) == 60, "六政")
    for g in studies["SW71A.schedule"]["data"]:
        slots = [i for i in rows[g["气次原行"]]["items"] if i["relation"] == "气次"]
        require([i["time"] for i in slots] == ["初之气","二之气","三之气","四之气","五之气","终之气"], g["司天"])
        for y in g["年位"]:
            x = front[y]
            require("phases" not in x and x["seats"][::2] == [g["司天"],g["在泉"]], y)
            x["phases"] = [i["id"] for i in slots]
    source = studies["SW71B.restored"]["data"]
    original = {v["行"]: v for v in source["original"]["逐年"]}
    require(source["original"] == studies["SW71B.years"]["data"], "六元原表")
    missing = []
    for r in source["adopted"]:
        n, years = r["local_line"], r["years"]
        # 仅对应同一列的太徵、少徵。行内原词仍由分项定位。
        middle = {"太徵火":"太征火", "少徵火":"少征火"}.get(r["middle"], r["middle"])
        if n is None:
            require(r["reading"] == "SWB.1727.a", years)
            links = [r["reading"]]
            missing.extend(years)
        else:
            t = original[n]
            require([t["岁"],t["上"],t["中"],t["下"]] ==
                    [years,r["sky"],r["middle"],r["earth"]], n)
            slots = [i for i in rows[n]["items"] if i["relation"] in ("同列岁组","上位","中位","下位")]
            require([x["subject"] for x in slots[:2]] == [y + "年" for y in years] and
                    [x["object"] for x in slots[2:]] == [r["sky"],middle + "运",r["earth"]], n)
            links = [i["id"] for i in slots]
        for y in years:
            x = front[y]
            require("later" not in x and "phases" in x and
                    [r["sky"][:2],middle[:2],r["earth"][:2]] == x["seats"], y)
            x["later"] = links
    require(sorted(missing) == sorted(source["original"]["缺列"]) and len(missing) == 4
            and all("later" in r for r in front.values()), "前表与后表对齐")
    return dict(years=front, omitted=missing, old=["SW71A.schedule","SW71B.years","SW71B.restored"],
                basis="按岁共用司天、中运音名、在泉。仅在徵音本列对应征字。后表两组依他本，前表辛卯两引并存。",
                proofs=[LEAN+"seats_checked", LEAN+"seats_shared"])


def rule_tables(rows, studies):
    """按原输入逐表重放，记录可回放的全前件见证，不能把有输出误认作疾病实发。"""
    checked = {}
    def tag(x):
        return (x["角色"], x["显示名"])
    for key, f in studies.items():
        d = f["data"]
        if not key.startswith("SW") or not isinstance(d, dict):
            continue
        table = d.get("条件与对照", d)
        if "条件表" not in table:
            continue
        rules = table["条件表"]
        tests = table["对照"]
        ins = [set(map(tag,r["前提"])) for r in rules]
        for t in tests:
            obs = set(map(tag,t["输入"]))
            require([r["判断"] for r,a in zip(rules,ins) if a <= obs] == t["本表触发"], key)
        witnesses = []
        for pos, (rule, guard) in enumerate(zip(rules, ins)):
            loc = rows[rule["行"]]
            require(loc["batch"] == key.split(".")[0] and loc["items"], key)
            # 非负索引指向旧对照，负数 -(j+1) 指向旧表第 j 项自身前件。
            j = next((i for i,t in enumerate(tests) if guard <= set(map(tag,t["输入"]))), None)
            chosen = tests[j]["输入"] if j is not None else rule["前提"]
            require(all(x in chosen for x in rule["前提"]), (key,pos))
            witnesses.append(j if j is not None else -(pos+1))
        checked[key] = dict(replayed=len(tests), witnesses=witnesses)
    require(len(checked) == 123 and sum(t["replayed"] for t in checked.values()) == 978 and
            sum(len(t["witnesses"]) for t in checked.values()) == 3921, "原条件表及对照总数")
    return dict(tables=checked, basis="旧表规则按原序逐项给见证。索引从零计，非负值指对照输入，负值取相反数减一后指该行前提。仅验证报告生成，传递须另有词义与主体对应。",
                proofs=[LEAN+n for n in ("reports_iff","reports_projection","reports_forced")])


def paths(rows, studies):
    """相邻间隔按各原句复算，病传末段附不已条件。"""
    out = []
    for n, r in enumerate(studies["SW65.transfer"]["data"],1320):
        row = rows[n]
        spans = ["一二三四五六七八九十".index(x)+1 for x in re.findall("([一二三四五六七八九十])日(?!中|入|出|昳)",row["text"])]
        require(spans == r["日间隔"] and sum(spans) == r["合计"], n)
        end = "一二三四五六七八九十"[spans[-1]-1] + "日不已"
        terminal = [i for i in row["items"] if i["relation"] in ("结果", "死时")]
        require([x["object"] for x in terminal] == ["死",r["冬"],r["夏"]] and
                all(x["conditions"] == ["以次相传",end] for x in terminal), n)
        out.append(dict(origin=r["起病"], intervals=spans, ids=[i["id"] for i in terminal],
                        condition=end, winter=r["冬"], summer=r["夏"]))
    require(len(out)==7, "七起病")
    return dict(courses=out,old=["SW65.transfer","SW65.locations","X18.days","X18.hours"],
                proofs=[LEAN+"terminal_gap",LEAN+"continuity_open"])


def interpretation(rows, studies, readings, pairs):
    """按典籍区别语气组合与附加的同一性、互斥或应验条件。"""
    def at(line, idx):
        return rows[line]["items"][idx-1]

    groups = []
    for n, neg, pos, guards, modes, sense in [
        (407,1,2,["善","恶"],["否定","陈述"],"同次脾脉评定所说的可见性"),
        (1327,2,3,["如上以次相传","间一藏止或间至三四藏"],["禁","可"],"同一病传、同次刺法的禁止与许可互斥"),
        (1925,12,10,["汗","近"],["禁","宜"],"同方次须服从奇制和奇禁"),
        (1925,14,11,["下","远"],["禁","宜"],"同方次须服从偶制和偶禁"),
    ]:
        x,y = at(n,neg), at(n,pos)
        require(x["object"] == y["object"] and x["subject"] == y["subject"] and
                [x["mode"],y["mode"]] == modes and [x["conditions"],y["conditions"]] ==
                [[k] for k in guards] and not x["exceptions"] and not y["exceptions"], n)
        groups.append(dict(negative=x["id"],other=y["id"],assumption=sense, guards=guards))
    require([(p["negative"],p["other"]) for p in pairs if p["negative"].startswith("SW")] ==
            [(g["negative"],g["other"]) for g in groups], "相反语气")
    require("非上述以次相传" in readings["SWB.1327.a"]["preferred"], "病传校读")
    groups[0]["scope"] = "善、恶分别可达。二者同判并同指可见性方冲突，文本未单立互斥公理。"
    groups[1]["scope"] = "依 SWB.1327.a，间传不属于上述顺次传变，两个前件不能同给。"
    for g in groups[2:]:
        g["scope"] = "本篇保留原引，王注异读两禁同时换向。须依全局读法核验。"
    for idx, guard, obj in [(13,"汗","偶"),(15,"下","奇")]:
        q = at(1925,idx)
        require((q["conditions"],q["object"],q["mode"]) == ([guard],obj,"异文"), q["id"])
    for c,n,s in product((False,True),repeat=3):
        y, = [t for t in studies["SW74C.order"]["data"] if
              [t["据王注"],t["近"],t["汗"]] == [c,n,s]]
        ban = at(1925,(12 if s else 14)+int(c))
        advice = at(1925,10 if n else 11)
        expect = [] if advice["object"] == ban["object"] else [advice["object"]]
        require(y["可选奇偶"] == expect and y["禁奇"] == (ban["object"]=="奇"), "方制奇偶")
    require(at(1901,3)["exceptions"] == ["客主之胜"] and at(1901,4)["mode"] == "否定" and
            at(1909,1)["object"] == "胜而无复", "胜复的例外")
    changes = {}
    for i in rows[1206]["items"][:10]:
        changes.setdefault(i["subject"],{})[i["object"]] = i["id"]
    require(len(changes)==5 and all(set(d)=={"有余","不足"} for d in changes.values()), "虚实五对")
    return dict(pairs=groups, changes=changes, change_scope="同一对象同刻互斥是附加假设，分时可兼有。",
                parity=dict(reading="SW.1925.order", alternative=[at(1925,k)["id"] for k in (13,15)],
                            contrast="近且汗与近且下各有相容读法，同时要求两例有解则无统一读法。"),
                victory=dict(ordinary=[at(1901,j)["id"] for j in (3,4)], guest=at(1909,1)["id"],
                             conflict=["客主","有胜","强令凡胜必复"], scope="客主无胜时复与否未定。"),
                old=["SW19.pulses","SW62.time","SW65.locations","SW74C.time","SW74C.order"],
                proofs=[LEAN+n for n in ("opposite_iff","pulse_sources","victory_iff","order_uniform",
                                         "order_not_per_case")])


def directions(rows, studies):
    # 引文与有序条件表逐项对照，保留所有合取。胘、眩只定位本句。
    items = [x for n in (1959,1960,1961) for x in rows[n]["items"] if x["relation"]=="皆属"]
    rules = studies["SW74D.classify"]["data"]["条件表"][:19]
    require(len(items)==len(rules)==19, "病机十九条")
    outputs = {}
    for i,r in zip(items,rules):
        signs = [x["显示名"] for x in r["前提"]]
        title = "".join(signs)
        require(title.replace("掉胘","掉眩") == i["subject"].lstrip("诸").replace("、","").replace("病水液","水液").replace("病胕","胕")
                and all(x["角色"]=="表现" for x in r["前提"])
                and r["判断"] == {"角色":"对应","显示名":"属"+i["object"]}, i["id"])
        outputs[i["id"]] = dict(all_of=signs, belongs_to=i["object"])
    def causes(signs):
        return {v["belongs_to"] for v in outputs.values() if set(v["all_of"]) <= signs}
    require(causes({"痉","项强","暴强直"}) == {"湿","风"} and
            not causes({"痉"}) and not causes({"项强"}), "病机并见和缺项")
    sequence = {}
    for r in studies["SW65.branch"]["data"]["条件表"]:
        if [x["角色"] for x in r["前提"]] == ["先","后"]:
            a,b = [x["显示名"] for x in r["前提"]]
            hits = [i for i in rows[1319]["items"] if i["time"].replace("后生","后") == f"先{a}后{b}"]
            require(len(hits) == 1, f"标本次序先{a}后{b}")
            i = hits[0]
            expected = r["判断"]["显示名"]
            if expected == "先调后治他病":
                i = rows[1319]["items"][10]
                require(i["object"] == "先调泄乃治他病",i["id"])
            else:
                require(expected == "治" + i["object"],i["id"])
            require(i["mode"] == "宜", i["id"])
            sequence[i["id"]] = dict(before=a, after=b, advice=expected, order_source=hits[0]["id"])
    require(len(sequence)==12,"标本次序")
    return dict(belongs=outputs, sequence=sequence,
                scope="病机按原项同现的病候正向取属。先后仅比较同次发作内的指定事件对。六气从本不能转成治本。",
                contrast=dict(signs=["痉","项强","暴强直"],belongs_to=["湿","风"],
                              without_stiffness=["风"], extra="同例湿与风排他时才冲突"),
                old=["SW65.branch","X03.order","SW74C.source","SW74D.classify","X06.causes"],
                proofs=[LEAN+n for n in ("ordered_iff","order_matters","multiple_causes")])


def numbers(rows, studies):
    counts = studies["SW56.counts"]["data"]
    prior = studies["SW56.preceding"]["data"]
    repeats = studies["SW56.duplicated"]["data"]
    require(prior["original"] == counts and sum(counts["气府分经"].values()) ==
            counts["分经和"] == repeats["original"] == 376, "气府名数")
    require(all(sum(t["列数"]) == t["小计"] for t in counts["按行"]) and
            sum(t["小计"] for t in counts["按行"]) == 358, "气穴名数")
    d = prior["adopted"]
    require(d["subtotal"]+4 == d["with_four"] == 364 and
            d["subtotal"]+6 == d["with_both_sides"] == 366 and d["unidentified"] == 1, "气穴前文")
    restored = studies["SW60.parallel"]["data"]
    require(restored["original"]["groups"] == [5*5,8,8,8] and
            sum(restored["original"]["groups"]) == studies["SW60.heat"]["data"]["热俞列数"] == 49 and
            restored["adopted"]["groups"] == restored["original"]["groups"]+[10] and
            sum(restored["adopted"]["groups"]) == 59, "热俞")
    require("五十九穴" in rows[1195]["items"][10]["quote"], "热俞总称")
    readings = repeats["adopted"]
    for r in readings:
        require(r["gross"]-sum(r["repeated"]) == r["net"] and (r["net"]==365)==r["matches"], r["reading"])
    return dict(totals=["SW56.33@8","SW56.58@8","SW60.37@11"],
                competing=[r["reading"] for r in readings if r["matches"]],
                thermal=dict(local=49, restored=59, supplement=10),
                old=["SW56.counts","SW56.preceding","SW56.duplicated","SW60.heat","SW60.parallel"],
                scope="不从总数相同推出名录相同，异本五脏组限热俞补读。")


def check(research):
    rows = rows_by_line(research)
    readings = {a["id"]:a for a in research["readings"] if a["id"].startswith("SW")}
    studies = {f["id"]:f for g in research["studies"] for f in g["findings"]}
    batches = {}
    for l in rows.values():
        b = batches.setdefault(l["batch"], dict(items=0, reference=0, limits=[], kinds=Counter()))
        for i in l["items"]:
            x = classify(l,i)
            b["items"] += 1
            b["kinds"][x["kind"]] += 1
            b["reference"] += i["mode"] in _INACTIVE
            if x["limit"]:
                b["limits"].append(i["id"])
            require((i["mode"] in _INACTIVE) == (i["test"]["full"] == "仅供回查"), i["id"])
    require(sum(bool(l["items"]) for l in rows.values()) == 1834 and len(batches) == 39 and sum(v["items"] for v in batches.values()) == 14241
            and sum(v["reference"] for v in batches.values()) == 1000, "分批总账")
    for batch, b in batches.items():
        b["studies"] = [k for k in studies if k.startswith(batch+".")]
        require(b["studies"] and all(studies[k]["proofs"] for k in b["studies"]), batch)
    require(sum(len(v["studies"]) for v in batches.values()) == 165 and len(readings) == 139, "研究与校读")
    pending = {k:x["issue"] for k,x in readings.items() if x["decision"] == "未决"}
    require(set(pending) == {"SWA.1079","SWB.1161.b","SWB.1395.b","SWB.2130.a"}, "未决校读")
    return dict(batches=batches, unresolved=pending, amounts=amounts(rows[518],studies),
                alignment=dict(old=["SW21.columns","X19.selection","X19.conflict"],
                               proofs=[LEAN+n for n in ("components_iff","amount_source","alignment_projection",
                                                       "alignment_iff","changing_scope")]),
                seasons=seasonal_cases(rows,readings), calendar=calendar(rows,studies),
                transfer=paths(rows,studies), reports=rule_tables(rows,studies),
                readings=interpretation(rows,studies,readings,research["contrasts"]["pairs"]),
                mechanisms=directions(rows,studies), numbers=numbers(rows,studies),
                binding_checks=binding_checks(rows,studies))


# 下面只给已有分项加可计算的参数。岁次以甲子为零，气次、列次、病程步数从一记。
_STEMS = "甲乙丙丁戊己庚辛壬癸"
_BRANCHES = "子丑寅卯辰巳午未申酉戌亥"
_YEAR = {_STEMS[i%10]+_BRANCHES[i%12]:i for i in range(60)}
_PHASE = dict(zip(("初之气","二之气","三之气","四之气","五之气","终之气","六之气"),(1,2,3,4,5,6,6)))
_SEASON = {"春":"spring","夏":"summer","秋":"autumn","冬":"winter","仲夏":"midsummer","长夏":"late_summer"}
_DIGIT = {v:k for k,v in enumerate("零一二三四五六七八九")}
_NUM = r"[一二三四五六七八九十百千]+|[0-9]+"
_SYMPTOMS = {"病候","表现","病候一","病候二","病候三","病候四","民病","脉象","梦","善病","多病","反病"}
_ROLES = {
    "司天":"sky","中运":"middle","在泉":"earth","上位":"sky","中位":"middle","下位":"earth",
    "上位药食":"sky","中位药食":"middle","下位药食":"earth",
}
_SHAO = ("太阳","少阳","阳明","少阴","厥阴","太阴")
_BRANCH_PAIRS = ("子午","丑未","寅申","卯酉","辰戌","巳亥")
_DAY_PAIRS = ("甲乙","丙丁","戊己","庚辛","壬癸")
_MOTION = ("木","火","土","金","水")


def numeral(raw):
    if raw.isdecimal():
        return int(raw)
    acc = 0
    digit = 0
    for c in raw:
        if c in _DIGIT:
            digit = _DIGIT[c]
        else:
            acc += (digit or 1) * {"十":10, "百":100, "千":1000}[c]
            digit = 0
    return acc + digit


def _guard(c):
    # 只切分原表已经标为选择的条件，复用同一语境中省略的成分。
    if c == "上临少阴或少阳":
        return ["or","上临少阴","上临少阳"]
    if c in ("丙申或丙寅水运太过先天而至","戊申或戊寅火运先天而至"):
        return ["or",c[:2]+c[5:],c[3:]]
    if c in {"脉实血实或脉虚血虚","谷盛气盛或谷虚气虚","气实形实或气虚形虚"}:
        return ["or",*(["and",p[:2],p[2:]] for p in c.split("或"))]
    if c == "春肺或夏肾或秋心或冬脾":
        return ["or",*(["and",p[0],p[1]+"脉"] for p in c.split("或"))]
    if c == "春夏沉涩或秋冬浮大":
        return ["or",["and",["or","春","夏"],"沉涩"],["and",["or","秋","冬"],"浮大"]]
    if c == "病热脉静或泄脉大或脱血脉实或病在中脉实坚或病在外脉不实坚":
        return ["or",["and","病热","脉静"],["and","泄","脉大"],["and","脱血","脉实"],
                ["and","病在中","脉实坚"],["and","病在外","脉不实坚"]]
    if "或" in c:
        return ["or", *c.split("或")]
    return c


def _time(loc, i):
    t = i["time"]
    n = loc["line"]
    if 1320 <= n <= 1326:
        # 逆向检查每一步的原文起点，连记同一症次的两项不再加一次日数。
        offsets = [m.start() for m in re.finditer("[一二三四五六七八九十]日",loc["text"])]
        spans = [numeral(loc["text"][j]) for j in offsets]
        step = sum(j <= i["start"] for j in offsets)
        require(len(offsets)==4 and step <= 4, i["id"])
        event = dict(op="day_gap",scope="episode",step=step+1,days=spans[step-1] if step else 0,
                     elapsed=sum(spans[:step]))
        event.update(count=event["days"],anchor="onset" if step<=1 else "last" if step==4 else "previous")
        if step == 4:
            event["persists"] = dict(from_step=4,through_step=5,days=spans[3])
            if t in _SEASON:
                event["season"] = _SEASON[t]
        return event
    if n == 1319 and (t or i["relation"] == "次序" and i["subject"] == "泄后他病"):
        if not t:
            t = "先泄后生他病"
        a,b = t[1:].replace("后生","后").split("后")
        return dict(op="before",scope="episode",first=a,second=b)
    if not t:
        return None
    if t in _PHASE:
        return dict(op="qi_phase",scope="year",index=_PHASE[t],period=6)
    if t in _SEASON:
        time = dict(op="season",season=_SEASON[t],allowed=[t])
        if n in (72,81,82,106):
            origin = {("春","冬伤寒"):"winter",("夏","春伤风"):"spring",
                      ("秋","夏伤暑"):"summer",("冬","秋伤湿"):"autumn"}.get((t,i["subject"]))
            if n == 81 or "冬藏精" in i["conditions"]:
                origin = "winter"
            elif "夏暑" in i["conditions"]:
                origin = "summer"
            if origin:
                time.update(scope="course",after=origin)
        return time
    if t in ("春夏","春秋","冬夏","秋冬"):
        return dict(op="one_of",seasons=[_SEASON[x] for x in t])
    if t.endswith("年") and t[:-1] in _BRANCH_PAIRS:
        return dict(op="year_branch",branches=list(t[:-1]))
    if t.rstrip("日") in _DAY_PAIRS:
        return dict(op="day_stem",stems=list(t.rstrip("日")))
    if t in {"初气至三气终","四气至终气"}:
        return dict(op="qi_range",scope="year",inclusive=[1,3] if t[0]=="初" else [4,6])
    if t in {"夏至前","夏至后"}:
        return dict(op="before" if t.endswith("前") else "after",reference="summer_solstice")
    if t in {"冬至四十五日","夏至四十五日"}:
        return dict(op="day_offset",reference=t[:2],days=45)
    if t in {"未满三日","满三日","满十日"}:
        return dict(op="elapsed",unit="day",comparison="lt" if t.startswith("未") else "ge",
                    value=numeral(t[-2]))
    if t in {"昼","夜","平旦","暮","日暮","旦","下晡","日中","日入","夜半","日西","日昳","日出"}:
        return dict(op="day_period",period=t)
    if t in {"一呼","一吸","呼","吸","呼吸定息"}:
        return dict(op="respiration",phase={"呼":"expire","吸":"inspire","息":"cycle"}[t[-1]])
    if t in {"立","即"}:
        return dict(op="immediate")
    if t.startswith("月生第"):
        return dict(op="lunar_day",index=int(t[3:-1]))
    if t.startswith("入疫室前第"):
        return dict(op="before",reference="入疫室",step=int(t[5:-1]))
    if t in {"先","后","次","终","中","继而","然后","继之"}:
        return dict(op="stage",stage={"先":"first","后":"later","次":"next","终":"last",
                                        "中":"middle"}.get(t,"subsequent"))
    if t in {"平旦至日中","日中至黄昏","合夜至鸡鸣","鸡鸣至平旦"}:
        return dict(op="time_range",start=t[:2],end=t[-2:])
    m = re.fullmatch(f"({_NUM})(岁|日|剂|年|月)",t)
    if m:
        k,unit = numeral(m[1]),m[2]
        if unit == "岁" and loc["batch"]=="SW01":
            return dict(op="age",years=k)
        if unit == "日" and loc["batch"]=="SW31":
            return dict(op="course_day",day=k)
        if unit == "剂":
            return dict(op="dose_number",index=k)
        if unit == "月" and loc["batch"]=="SW46":
            return dict(op="month",index=k)
        if unit == "日" and loc["batch"] in {"SW72","SW79"}:
            return dict(op="duration",days=k)
    return None


def _quantity(i):
    rel, obj = i["relation"], i["object"]
    if rel in ("天数终刻","天数起刻"):
        tick,part = obj.split("刻")
        return dict(whole=numeral(tick),unit="刻",fraction={"半":[1,2]}.get(part,[0,1]),
                    additional_fen=6 if part == "六分" else 0,endpoint="start" if rel == "天数起刻" else "end")
    if rel in {"正化度列值","正化日列值"}:
        what, val = obj.split("化")
        return dict(value=numeral(val),unit=rel[2],change=what)
    if rel not in {"数量","总数","行列","痏数","气数","用量","火量","度数","服数","长度","壮数","距离","年限","间距"}:
        return None
    m = re.fullmatch(f"(各|凡|合)?({_NUM})(余)?(穴会|穴|俞|脉|候|卷|篇|部|字|条|节|间|类|分|日|岁|年|两|斤|粒|丈|尺|寸|度|壮)?",obj)
    if m:
        return dict(value=numeral(m[2]),unit=m[4] or ("痏" if rel=="痏数" else "count"),
                    distribution={"各":"each","凡":"total","合":"total"}.get(m[1],"listed"),
                    comparison="gt" if m[3] else "eq")
    if obj in {"其生五","其气三"}:
        return dict(value=numeral(obj[-1]),unit="count",axis=obj[1])
    if m:=re.fullmatch(f"(合|别)?({_NUM})(气|变|病|阳|脏|处|法)",obj):
        return dict(value=numeral(m[2]),unit=m[3],distribution="total" if m[1]=="合" else "listed")
    if m:=re.fullmatch(f"(左右)?各({_NUM})(合|共)({_NUM})",obj):
        return dict(each=numeral(m[2]),total=numeral(m[4]))
    if m:=re.fullmatch(f"({_NUM})间各一",obj):
        return dict(each=1,intervals=numeral(m[1]))
    if obj=="三十度有奇":
        return dict(unit="度",comparison="gt",value=30,remainder="unspecified")
    if obj == "半两":
        return dict(numerator=1,denominator=2,unit="两",dimension="mass")
    if obj in {"五行各五","两行各五","五行每行五合二十五","每行五合二十五"}:
        rows = 2 if obj.startswith("两") else 5
        return dict(rows=rows,per_row=5,total=5*rows)
    return None


# 逐段比对后的并需项。其余原有例外（如“有假”、土、天刑六年）仍作例外。
_JOINT = {
    1161,1165,1166,1181,1216,1222,1228,1234,1240,1241,1246,1248,1263,1265,1278,1282,1290,
    1379,1485,1491,1499,1512,1569,1615,1616,1617,1622,1682,1808,1913,1914,2030,2052,
    2061,2068,2072,2073,2105,2113,2128,2134,2136,
}
_COMPLETE = {
    "SW62.16@6":["血气未并","五藏安定","皮肤微病"],
    "SW62.22@3":["血气未并","五藏安定","孙络外溢"],
    "SW62.28@4":["血气未并","五藏安定","肌肉蠕动"],
    "SW62.63@1":["阴阳并","血气并","病形成"],
    "SW62.65@1":["血气并","病形成","阴阳相倾"],
    "SW63.4@14":["留而不去","闭塞不通","不得入经"],
    "SW69.6@2":["知天文","知地理","知人事"],
    "SW69.33@2":["以道而去","去而速来","曲而过之"],
    "SW69.33@3":["久留而环","离或附"],
    "SW74C.16@42":["清复内余","咳不止","白血出"],
    "SW75.34@11":["上下经揆度阴阳","奇恒五中决以明堂","审终始"],
    "SW79.23@1":["一上不下","寒厥到膝","年少"],
    "SW79.23@2":["一上不下","寒厥到膝","年老"],
    "SW73.17@17":["癸亥天数有余","金既复","少阴如至"],
}
_SKY = {"心":["少阴司天","天数不及","太阴作接间至"],
        "脾":["太阴司天","天数不及","少阳作接间至"],
        "肝":["厥阴司天","天数不及","少阴作接间至"]}
_TRIGGER = {"心":["惊而夺精","汗出于心"], "肝":["疾走恐惧","汗出于肝"]}


def _scope_correction(loc,i,out):
    n,key = loc["line"],i["id"]
    if key=="SW03.28@1":
        require(i["quote"]=="歧伯曰：「有。",key)
        out.update(subject="五脏应四时",basis="有承五藏应四时、各有收受之问。东方青色是下文首例。")
    if key=="SW72.8@3":
        out.update(object="地晶窒抑",basis="SWB.2097.a 按类经地晶，限本次木欲降。")
    if n==2097 and i["conditions"]==["地皛窒抑"]:
        out.update(conditions=["地晶窒抑"],basis="SWB.2097.a 同段木欲降的窒抑条件共用校读。")
    if n == 79:
        block = i["start"]
        if 31 <= block < 61:
            require(loc["text"][31:61] == "西風生於秋，病在肺，俞在肩背。北風生於冬，病在腎，俞在腰股。", key)
            out.update(subject="西风" if block < 46 else "北风",
                       basis="按原文四方顺序及 SW03.positions，同一风的季、病位和俞位承前同主。")
    if i["exceptions"] and n in _JOINT and i["exceptions"] != ["天刑六年"]:
        terms = _COMPLETE.get(key, i["conditions"] + i["exceptions"])
        basis = "本句连述同时所需条件，旧分项误将并需项填入例外栏。"
        if i["mode"] == "设问":
            basis = "问中的情境同时给定，仍只作问题，不立断言。"
        if n == 2136:
            if i["subject"] == "心失守" and i["relation"] == "结果":
                terms = ["心已伤"] + _SKY["心"] + _TRIGGER["心"]
                basis = "原文明言又遇惊而夺精、汗出于心，依 SW73.heart 与人天同虚各项合取。"
            elif i["exceptions"] == ["遇上述岁气"]:
                previous = loc["items"][int(key.split("@")[1])-2]
                require(previous["relation"]=="所遇" and previous["subject"]==i["subject"], key)
                terms = i["conditions"]+[previous["object"]]
                basis = "所遇年例按前一句或项择一，是发生条件，未列作例外。"
        out.update(conditions=list(terms), exceptions=[],basis=basis)
    if key == "SW74C.16@37":
        require("甚而有血、手熱。" in loc["text"], key)
        out.update(conditions=["主胜","甚"],basis="手热与有血以顿号并列，同承甚而。")
    if n == 2136 and key in ("SW73.19@39","SW73.19@40"):
        out.update(conditions=["肝已伤"]+_SKY["肝"]+_TRIGGER["肝"],
                   basis="按同段肝例和 SW73.liver 展开人天同虚、疾走恐惧和汗出于肝。")


def _calendar_binding(loc,i,params):
    s,r,obj = i["subject"],i["relation"],i["object"]
    if s.endswith("年") and all(y in _YEAR for y in s[:-1].split("、")):
        params["years"] = [_YEAR[y] for y in s[:-1].split("、")]
        if r in _ROLES:
            params["position"] = _ROLES[r]
        if r in {"上位","下位","司天","在泉"} and obj[:2] in _SHAO:
            params["channel"] = obj[:2]
            if obj[2:]:
                params["modifier"] = obj[2:]
        if r in {"中运","中位","列运"} and obj[0] in "太少" and obj[1] in "角征宫商羽":
            params.update(tone=obj[1],level=obj[0])
            if r=="列运":
                series = [q["id"] for q in loc["items"] if q["relation"]=="列运" and q["subject"]==s]
                params["sequence_index"] = series.index(i["id"])+1
            if r=="中位":
                params["motion"] = obj[2]
        if r == "同列岁组":
            params["co_years"] = [_YEAR[y] for y in obj[:-1].split("、")]
    if r in {"天数起刻","天数终刻"}:
        params.update(year=_YEAR[s[:2]],phase=_PHASE[s[3:]])
    if r in {"统运","主运"} and s[0] in _STEMS:
        params.update(stem=_STEMS.index(s[0]),motion=obj)
    if r in {"岁支","上见"}:
        branch = obj if r=="岁支" else s.removesuffix("岁")
        if branch in _BRANCHES:
            params.update(branch=_BRANCHES.index(branch),channel=s[:2] if r=="岁支" else obj)
            if branch in ("巳","亥") and loc["line"] in (1351,1357,1675):
                # 己亥可另试为一干支年。已亥的已无干支位，亥仍有字面支位。
                literal = "己亥" in i["quote"]
                params.update(base_decodable=literal or branch=="亥",
                    base_years=[_YEAR["己亥"]] if literal else
                        [k for y,k in _YEAR.items() if branch=="亥" and y[1]=="亥"],
                    adopted_years=[k for y,k in _YEAR.items() if y[1]==branch])
    if r in {"上临","下加"} and s[:2] in _YEAR:
        params.update(year=_YEAR[s[:2]],position="sky" if r=="上临" else "earth",channel=obj,
                      tone=s[-1],level=s[-2])
    if r in {"左","右"} and loc["line"] in (1362,1364,1408):
        params.update(center=s[:2],neighbor=obj,side="right" if r=="右" else "left",
                      facing="north" if loc["line"]==1362 else "south",
                      position={1362:"sky",1364:"earth",1408:"same_center"}[loc["line"]])
    if r=="在下" and loc["line"]==1364:
        params.update(upper=s[:2],lower=obj)
    if r=="限度" and obj.startswith("十去其"):
        params.update(removed=numeral(obj[-1]),denominator=10,remaining=10-numeral(obj[-1]))
    if loc["batch"].startswith(("SW66","SW68","SW69","SW70","SW71","SW72","SW73","SW74")):
        if s[:2] in _SHAO and s[2:] in {"司天","在泉","之复","之胜","所至","不退位","不迁正","欲降","之政","之主","之客"}:
            params.update(channel=s[:2],position={"司天":"sky","在泉":"earth","之复":"return",
                          "之胜":"victory","所至":"arrival","不退位":"not_receded","不迁正":"not_advanced",
                          "欲降":"descent","之政":"government","之主":"host","之客":"guest"}[s[2:]])
        if len(s)==4 and s[0]=="岁" and s[1] in _MOTION and s[2:] in {"太过","不及"}:
            params.update(motion=s[1],excess=s[2:]=="太过")
        if len(s)==4 and s[0] in _MOTION and s.endswith("气欲升"):
            params.update(motion=s[0],position="ascent")
        for cond in i["conditions"]:
            if cond in {"客胜","主胜"}:
                params["winner"] = "guest" if cond=="客胜" else "host"


# 治法在总说、岁治、分经各有适用对象。注家所加的辨治条件与经文分项分列，
# 另见 sw_causes 对未加限定、改从他注、两法强合的试算。
_TREATMENT_SCOPE = {
    **{f"SW19.69@{j}":(["已度形之肥瘦","所调为气"],"《三部九候论》度形以调其气，虚实指所候之气。") for j in (2,3)},
    "SW42.66@16":(["六经脉之厥"],"《厥论》承六经脉之厥状，盛、虚及两非三支均限本问。"),
    "SW42.66@17":(["六经脉之厥"],"《厥论》虚则补之承六经脉之厥状。"),
    "SW42.66@18":(["六经脉之厥"],"《厥论》不盛不虚以经取之承六经脉之厥状。"),
    **{f"SW60.16@{j}":(["寒热"],"《骨空论》承灸寒热之法，王注及《类经》均释为伤食发寒热。") for j in range(8,12)},
    "SW70B.31@8":(["滞"],"《类经》消以去滞。"),
    "SW70B.31@9":(["坚"],"《类经》削以攻坚。"),
    "SW70B.31@10":(["上实"],"《五常政大论》久新同法依王注量气盛虚，《类经》以吐属上实。"),
    "SW70B.31@11":(["下实"],"同列治法依《类经》以下属下实，不从病在上取之下推出下法。"),
    "SW70B.31@12":(["正不足"],"同列治法依《类经》以补属正不足。"),
    "SW70B.31@13":(["邪有余"],"同列治法依《类经》以泻属邪有余。"),
    **{f"SW71A.23@{j}":(["岁治","已辨寒热轻重"],"阳明司天岁治，承以寒热轻重少多其制，未定个人处置。") for j in (57,58,59)},
    "SW74D.31@9":(["已辨阴阳","已定中外","本次限取汗下两法"],
        "调气承病之中外，随其攸利。校读列汗、下，二法至少取一仅在另给所论范围时使用。《直解》还列寒热温凉。"),
}


def math_binding(loc, item):
    """分书特有的参数，通用的变量、模态和引文由公共入口绑定。"""
    n = loc["line"]
    key,s,r,obj = item["id"],item["subject"],item["relation"],item["object"]
    out,params = {},{}
    _scope_correction(loc,item,out)
    time = _time(loc,item)
    if time:
        out["time"] = time
    q = _quantity(item)
    if q:
        params["quantity"] = q
    if item["mode"] == "设例":
        out["quantifier"] = "instance"
    if item["mode"]=="陈述":
        if r in _DEFINES:
            out["quantifier"] = "definition"
        if r == "预期":
            out["strength"] = "necessary" if obj.startswith("必") else "expected"
        elif r == "目的":
            out["strength"] = "purpose"
        elif r in {"善病","多病","常候"}:
            out["strength"] = "typical"
        elif r == "预测":
            out["strength"] = "forecast"
        if r in {"数量","总数","痏数","壮数"} and q:
            out["quantifier"] = "count"
    _calendar_binding(loc,item,params)
    if r in _SYMPTOMS and r.startswith("病候") and r[-1] in _DIGIT:
        params["group"] = _DIGIT[r[-1]]
        out["predicate"] = "disease_sign"
    if item["mode"]=="异文" and n==1925 and r=="制":
        out["strength"]="forbidden"
    if n in (72,106) and obj == "必温病":
        out.update(subject="人",conditions=["冬伤寒"],strength="necessary",predicate="seasonal_prediction",
                   basis="冬伤寒是同一病程的前件，主语为人。两处均言必，何时接到实际病温另验。")
        params.update(season_before="winter",season_after="spring",disease="温病",scope="course")
    if n in (81,82) and obj in {"温病","风疟"}:
        params.update(season_before="summer" if "夏暑" in item["conditions"] else "winter",
                      season_after=_SEASON[item["time"]],disease=obj,scope="course")
    if n == 79:
        params["direction"] = {"东风":"east","南风":"south","西风":"west","北风":"north","中央":"center"}[out.get("subject",s)]
        out["predicate"] = {"病位":"disease_site","俞位":"transport_site","生于":"season_of_origin",
                            "对应":"correspondence"}[r]
    if n in (1351,1357,1675) and "adopted_years" in params:
        out["basis"] = ("按 SWB.1675.a，两支对应厥阴十岁，纪名另试单年读。" if n==1675 else
                        "按 SWB.1351.a 只在上见岁支处读巳亥。已无干支位，己亥另存单年试读。")
        group = [x["id"] for x in loc["items"] if x["quote"]==item["quote"] and x["relation"]==r]
        out.update(joint=group,role="member")
    if n==518 and r=="常态":
        params.update(channel=s,context="血气形志",blood_high="多血" in obj,qi_high="多气" in obj)
        out.update(predicate="channel_amounts",strength="typical")
    if n==518 and r=="表里":
        params.update(limb="hand" if s.startswith("手") else "foot",outer=s,inner=obj)
        out["predicate"]="exterior_interior"
    if n == 1206 and r=="状态":
        params.update(subject_axis=s,excess=obj=="有余")
        out.update(predicate="degree_option",role="member",quantifier="definition")
    if 1210<=n<=1234 and len(s)==3 and s[:1] in "神气血形志" and s[1:] in {"有余","不足"}:
        params.update(subject_axis=s[:1],excess=s[1:]=="有余")
    if n==1319 and time:
        out.update(predicate="ordered_treatment",role="result")
        params.update(first=time["first"],second=time["second"],same_episode=True)
        if key=="SW65.5@10":
            out.update(joint=[key,"SW65.5@11"])
        if key=="SW65.5@11":
            out.update(joint=["SW65.5@10",key],basis="泄后生他病统领必且调之乃治其他病。")
            params["treatment_order"] = ["调泄","治他病"]
    if 1320<=n<=1326:
        out["joint"] = [x["id"] for x in loc["items"]]
        params.update(origin=s.removesuffix("病"),route="successive")
        if time["step"]==5:
            params["persists_days"]=time["days"]
            params["persistence"]=dict(op="persists",anchor="last",days=time["days"],scope="episode")
            out["strength"]="expected"
            if r=="死时":
                params.update(season=item["time"],period=obj)
        out["role"]={"表现":"step","结果":"result","死时":"timing"}[r]
    if n==1327:
        params["route"]="intermittent" if item["mode"]=="可" else "successive"
        if item["mode"]=="可":
            params.update(skipped=[1,3,4],excludes_successive=True)
    if n in (1901,1909,1930) and (s in ("有胜","无胜","有胜之气","客主之气") or r=="常候"):
        if r!="常候":
            params.update(victory=s!="无胜",returns=s not in ("无胜","客主之气"),
                          guest_host=True if s=="客主之气" else False if item["exceptions"] else "unspecified")
            out["predicate"]="victory_and_return"
            if obj=="必复":
                out["strength"]="necessary"
    if n==1925 and obj in {"奇","偶"}:
        params["odd"] = obj=="奇"
        if r=="方制":
            params.update(ruler=numeral(s[1]),minister=numeral(s[3]))
        else:
            params.update(commentary=item["mode"]=="异文",ban=item["mode"] in ("禁","异文"))
            if item["conditions"][0] in ("近","远"):
                params["near"] = item["conditions"]==["近"]
            else:
                params["sweat"] = item["conditions"]==["汗"]
        out["predicate"]="formula_parity"
    if n==1937 and r=="从":
        params.update(channel=s,include={"本":["root"],"本与标":["root","branch"],
                      "中而不从标本":["middle"]}[obj],exclude=["root","branch"] if obj.startswith("中") else [])
        out["predicate"]="qi_origin"
    if n==1955 and r=="用味":
        a,b=[t for t in loc["items"] if t["subject"]==s and t["relation"]==r]
        out.update(joint=[a["id"],b["id"]],role="first" if item["time"]=="先" else "second",
                   time=dict(op="before",first=a["object"],second=b["object"],scope="treatment"))
    if 1959<=n<=1961 and r=="皆属":
        parts = s.removeprefix("诸").replace("病水液","水液").replace("病胕","胕").split("、")
        if s=="诸痉项强":
            parts=["痉","项强"]
        out.update(quantifier="forall",predicate="attribution",subject="病候",conditions=parts,
                   basis="依 SW74D.classify 将明列病候作为同一实例的前件，皆属只正推，未要求唯一病因。")
        params.update(all_of=parts,belongs_to=obj,direction="forward")
    if n==2136 and r=="条件":
        if s=="天虚":
            params["all_of"] = next(v for v in _SKY.values() if obj.startswith(v[0]))
        elif s=="感邪之至":
            params["all_of"] = ["一藏不足","会天虚"]
        else:
            params["all_of"] = ["天虚","人虚"]
    cs = out.get("conditions",item["conditions"])
    if any("或" in c for c in cs):
        out["guard"] = ["and",*(_guard(c) for c in cs)]
    _arguments(loc,item,out,params)
    _decompose(loc,item,out,params)
    _correspondence(loc,item,out,params)
    _temporal_role(loc,item,out)
    _specialized(loc,item,out,params)
    _examples(loc,item,out,params)
    sw_scope.apply(loc,item,out,params)
    sw_limits.apply(item,out,params)
    if key in ("SW46.45@6","SW46.45@7"):
        out.update(conditions=["脾瘅","数食甘美多肥"],quantifier="instance",
                   basis="《奇病论》承口甘脾瘅问例，此人数食甘美而多肥。肥、甘两句各述其因，不扩至所有甘味药食。")
    if 356<=n<=360 and s in ("春脉","夏脉","长夏脉","秋脉","冬脉") and obj in ("死","秋病","冬病","春病","夏病"):
        # “曰”是当前脉诊所下的判断。所指四季为结果时段，不作当前诊察所需的另一季。
        season=_SEASON[s[:-1]]
        out.update(predicate="expectation",relation="预期",strength="expected",
                   basis="五季脉候以曰死判预后，以某季病区别于今病。诊时所断不作已经应验。")
        params.pop("assessment",None)
        params.update(observation=s,observed_season=season,source_relation=r,
                      antecedent=s,consequent=obj,direction="forward",judgment="prognosis")
        if obj!="死":
            out.update(time=dict(op="season",season=_SEASON[obj[0]],allowed=[obj[0]],scope="course",
                                 after=season),time_role="result")
    if key=="SW08.14@1":
        # 六六是两层周次，不能按普通汉字整数得到六。日法见同句后三项。
        params.pop("cardinality",None)
        params.update(ten_day_periods_per_cycle=6,cycles_per_year=6,
                      days_per_period=10,days_per_cycle=60,days_per_year=360,year_basis="day_standard")
        out.update(quantifier="count",basis="承日六竟、甲六复，按十日一周次，六十日周甲，再六周合日法三百六十日。")
    if key in _TREATMENT_SCOPE:
        extra,basis=_TREATMENT_SCOPE[key]
        out.update(conditions=[*item["conditions"],*extra],basis=basis)
    if params:
        out["bind"] = params
    if item["mode"]=="待考":
        out.setdefault("gap",classify(loc,item)["limit"])
    return out


# 名称按《五常政大论》问答次序，逐项与 SW70A.epochs 回查。
_EPOCH = {name:(motion,level) for level,names in (
        ("平气","敷和 升明 备化 审平 静顺"),("不及","委和 伏明 卑监 从革 涸流"),
        ("太过","发生 赫曦 敦阜 坚成 流衍"))
    for motion,name in zip(_MOTION,names.split())}
_ORGANS = {"心","肺","肝","脾","肾","胆","胃","小肠","大肠","三焦","膀胱"}
_PAIN = {"头","项","头项","颈项","腰","腰脊","腰背","背","心","胸","胸中","胁","胸胁","两胁","肩背","肩","臂",
         "腹","少腹","肠","髀","膝","足","目","耳","齿","咽","嗌","骨","筋","四肢","身"}
_TREAT = {"治法","取治","刺","治","灸","用味","治以","远避","佐以","泻","补","写法","补味","写味","缓味",
          "收味","泄味","用药","取效方式","另取","刺法","补泻","补法","散法","下法","治则"}
_AXIS = {"甚":"severe","微":"mild","虚":"deficient","实":"replete","有余":"excess",
         "不足":"insufficient","太过":"overabundant","不及":"inadequate"}
_LOCATIONS = {"腹","少腹","头","面","颈项","胸","胸胁","腰","腰股","髓","骨","皮肤","肌肉","筋","皮毛","经脉",
              "络脉","经络","孙络","髓空","寸口","两胁","背","舌","口","鼻","耳","目","四肢","肩背","肠胃"}
_TASTES = {"辛","甘","苦","酸","咸","淡"}


def _entity(name):
    if name in _ORGANS:
        return dict(type="viscus",organ=name)
    if name in _LOCATIONS:
        return dict(type="site",site=name)
    if name in _SEASON:
        return dict(type="season",season=_SEASON[name])
    if name in _AXIS:
        return dict(type="degree",value=_AXIS[name])
    if name in _TASTES:
        return dict(type="taste",taste=name)
    if len(name)==2 and name[0] in "东西南北" and name[1]=="方":
        return dict(type="direction",direction=name[0])
    if len(name)>=3 and name[0] in "手足" and name[1:3] in _SHAO and name[3:] in {
            "","脉","经","络","络客邪","络客邪嗌痛","经脉","之脉","之络","之经"}:
        return dict(type="channel",limb=name[0],channel=name[1:3],modifier=name[3:])
    if name.endswith("痛") and name[:-1] in _PAIN:
        return dict(type="sign",site=name[:-1],feature="痛")
    if name in {"脉","脉象","脉候"}:
        return dict(type="pulse",aspect=name)
    if name.endswith("脉") and name[:-1] in _ORGANS | set(_SEASON):
        return dict(type="pulse",of=name[:-1])
    if name in {"男","女","男子","女子","丈夫"}:
        return dict(type="group",sex="female" if name in {"女","女子"} else "male")
    m = re.fullmatch("(小肠|大肠|三焦|膀胱|[心肺肝脾肾胆胃])(热病|病|痹|风|疟|咳|雍|虚|实|失守|有余|不足)",name)
    if m:
        return dict(type="organ_state",organ=m[1],state=m[2])
    m = re.fullmatch("(心|肺|肝|脾|肾|胃|膀胱)传(心|肺|肝|脾|肾|胃|膀胱)",name)
    if m:
        return dict(type="transfer",origin=m[1],destination=m[2])
    m = re.fullmatch("(心|肺|肝|脾|肾|形|神|血|气|志|阴|阳)(有余|不足|虚|实|盛|衰)",name)
    if m:
        return dict(type="state",of=m[1],level=m[2])
    return None


def _decompose(loc,i,out,params):
    s,r,obj = out.get("subject",i["subject"]),i["relation"],i["object"]
    if i["mode"] in {"语境","设问","待考","异文"} or i["layer"] in {"序跋","校语"}:
        return
    if loc["batch"] == "SW70A":
        name = obj if loc["line"] in (1530,1532,1534) else s
        if name in _EPOCH:
            phase,level = _EPOCH[name]
            params.update(motion=phase,level=level,epoch=name)
        if r=="结果" and i["quote"].startswith("其果"):
            out.update(predicate="epoch_fruit",basis="其果列所属果类，与病程结果分开。")
    if loc["batch"]=="SW02" and i["time"]=="三月":
        out["time"]=dict(op="duration",months=3,season=_SEASON[s])
    if loc["batch"]=="SW01" and s in {"丈夫","女子"} and i["time"].endswith("岁"):
        age=out.get("time",{}).get("years")
        interval = 7 if s=="女子" else 8
        if age and age%interval==0 and loc["line"] in (34,35):
            params.update(years_per_stage=interval,stage=age//interval)
    if loc["line"] in (1310,1311) and s=="逆时刺":
        params["target_site"] = i["conditions"][0].removeprefix("刺")
    for role,name in (("source",s),("target",obj)):
        value = _entity(name)
        if value:
            params[role+"_term"] = value
    conditions=out.get("conditions",i["conditions"])
    if r in _TREAT:
        if obj in {"左","右"}:
            params["treatment_side"] = obj
            for c in conditions:
                if c in {"左病","右病"}:
                    params["affected_side"] = c[0]
        if r in {"写法","写味","补味","收味","缓味","泄味"} and obj in _TASTES:
            params.update(action=r[0],taste=obj)
        if r in {"刺","灸"}:
            params["action"]=r
            if obj in _LOCATIONS or obj in _ORGANS:
                params["site"] = obj
        if re.fullmatch("(刺|取|灸|补|泻)[手足](太阳|少阳|阳明|少阴|厥阴|太阴)",obj):
            params.update(action=obj[0],limb=obj[1],channel=obj[2:])
        if r=="远避" and obj in {"温","热","寒","凉"}:
            params.update(quality=obj,avoid=True)
    if r in _SYMPTOMS:
        if "甚" in conditions:
            params["severity"]="severe"
        if s=="两感" and loc["line"]==674:
            params.update(double_affection=True)
    if r in {"传为","传变","传于","传入","藏传","移于"}:
        params.update(direction="forward",origin=s,destination=obj)
    if r in {"所因","受伤原因","共因"} and obj and s:
        params.update(direction="effect_to_attribution",cause=obj.split("&") if "&" in obj else [obj],effect=s)
    if r=="归属" and obj in {"阳中之阳","阳中之阴","阴中之阳","阴中之阴","阴中之至阴"}:
        params.update(outer=obj[0],inner=obj[3:])
    if re.fullmatch("[风寒暑湿燥火热](淫所胜|司天淫胜|在泉内淫|在泉反胜)",s):
        params.update(influence=s[0],position=s[1:])


def binding_checks(rows, studies):
    """按原表重新生成结构，核对使用的并需项、并列或项和跨条数值。并不计作全局送验。"""
    forms = {i["id"]:math_binding(loc,i) for loc in rows.values() for i in loc["items"]}
    original = {i["id"]:i for loc in rows.values() for i in loc["items"]}
    by_batch = Counter()
    def holds(g, obs):
        if isinstance(g,str):
            return g in obs
        return (all if g[0]=="and" else any)(holds(q,obs) for q in g[1:])
    def branches(g):
        if isinstance(g,str):
            return [{g}]
        choices = [branches(q) for q in g[1:]]
        if g[0]=="or":
            return [c for options in choices for c in options]
        return [set().union(*p) for p in product(*choices)]
    conjunctive, excluded, corrected = [],[],[]
    tested = omitted = 0
    for key,b in forms.items():
        old = original[key]
        by_batch[key.split(".")[0]] += bool(b)
        if b.get("joint"):
            require(key in b["joint"] and b["role"] and all(forms[k]["joint"] == b["joint"] for k in b["joint"]), key)
        if "subject" in b and old["subject"]!=b["subject"] and b["subject"] in {"西风","北风"}:
            corrected.append(key)
        if "conditions" in b or "subject" in b or "exceptions" in b:
            require(b["basis"], key)
        if not old["exceptions"]:
            continue
        if b.get("exceptions",old["exceptions"]):
            excluded.append(key)
            continue
        terms = b["conditions"]
        require(terms and b["exceptions"] == [], key)
        conjunctive.append(key)
        g = b.get("guard",["and",*terms])
        for obs in branches(g):
            require(holds(g,obs) and not holds(g,set(old["conditions"])), key)
            tested += 1
            for x in obs:
                require(not holds(g,obs-{x}), key)
                omitted += 1
    require((len(conjunctive),len(excluded),len(corrected))==(81,39,6), "并需与例外")
    for j in range(1,13,3):
        group = [forms[f"SW03.19@{k}"] for k in range(j,j+3)]
        wind = ["东风","南风","西风","北风"][(j-1)//3]
        require(all(v.get("subject",original[f"SW03.19@{j+d}"]["subject"])==wind for d,v in enumerate(group)), wind)
        values = [original[f"SW03.19@{k}"]["object"] for k in range(j,j+3)]
        matches = [q["判断"]["显示名"] for q in studies["SW03.positions"]["data"]["条件表"]
                   if q["前提"]==[{"角色":"方向","显示名":wind}]]
        require(matches==[values[0],values[1],"俞在"+values[2]],wind)
    require(forms["SW63.8@6"]["conditions"]==["不已","左病"] and
            forms["SW63.8@7"]["conditions"]==["不已","右病"] and
            forms["SW71C.75@1"]["conditions"]==["主气不足","客气胜"] and
            forms["SW74C.16@42"]["conditions"]==["清复内余","咳不止","白血出"] and
            forms["SW74C.16@37"]["conditions"]==["主胜","甚"],"误置回查")
    for key in ("SW73.19@5","SW73.19@6","SW73.19@39"):
        t = [r for r in studies["SW73.conditions"]["data"]["条件表"]
             if r["判断"]["显示名"] == original[key]["object"]]
        require(any(forms[key]["conditions"]==[p["显示名"] for p in q["前提"]] for q in t),key)
    for n,course in enumerate(studies["SW65.transfer"]["data"],1320):
        v = [forms[i["id"]]["time"] for i in rows[n]["items"]]
        require([v0["days"] for v0 in {q["step"]:q for q in v}.values()] == [0]+course["日间隔"] and
                v[-1]["elapsed"]==course["合计"] and v[-1]["persists"]["days"]==course["日间隔"][-1],n)
    require(_EPOCH=={r["纪"]:(r["运"],r["状态"]) for r in studies["SW70A.epochs"]["data"]},"五运三纪")
    for n in (1530,1532,1534):
        for i in rows[n]["items"]:
            b = forms[i["id"]]["bind"]
            require(b["motion"]+"运"==i["subject"] and [b["level"]]==i["conditions"], i["id"])
    for n in (34,35):
        for i in rows[n]["items"]:
            b = forms[i["id"]]
            if "stage" in b.get("bind",{}):
                require(b["bind"]["years_per_stage"]*b["bind"]["stage"]==b["time"]["years"],i["id"])
    calendar_checks(rows,studies,forms)
    return dict(layers=_check_layers(rows,forms), specialized=dict(by_batch), correct_subject=corrected, conjunction=conjunctive,
                still_excluded=excluded, branches=tested, omissions=omitted,
                scope="只计分书附加的实参和局部条件重放。设例和设问保持原用途。联合约束另验。",
                old=["SW03.positions","SW63.side","SW65.transfer","SW70A.epochs","SW71C.exception","SW73.conditions"],
                proofs=[LEAN+n for n in ("west_north","guard_change","guard_unknown","corrected_guards")])


def _arguments(loc,i,out,args):
    """显式区分归因与后果、病候与诊断、取法与药味。未知量词保持未定。"""
    s,r,v = out.get("subject",i["subject"]),i["relation"],i["object"]
    if out.get("exceptions",i["exceptions"]):
        args["require_negative_evidence"] = True
        args["exclude"] = [["and",*e.split("且")] if "且" in e else e for e in i["exceptions"]]
    if i["mode"] in {"语境","待考","异文","设问"}:
        return
    if i["layer"]=="序跋":
        if r in {"动作","编订","搜采","目的","校作","引述","作序时间","传承","叙事"}:
            args.update(agent=s,act=r,content=v)
        return
    if i["layer"]=="方文":
        if r=="用量":
            args["ingredient"]=s
        elif r in {"制法","火量","丸大","不用"}:
            args.update(material=s,process=v,process_role=r)
        elif r in {"服法","服数"}:
            args.update(formula=s,administration=v)
        return
    if r in _SYMPTOMS:
        args.update(context=s,sign=v,sign_role=r,direction="context_to_sign")
        if r=="民病":
            args["population"]="民"
    elif r in {"诊断","诊候","预后","判","判定","诊处","先兆","征象","察知","推知","预测"}:
        args.update(observation=s,assessment=v,direction="observation_to_judgment")
        if r=="预后" and i["mode"]=="陈述":
            out["strength"]="expected"
    elif r in {"病机","所述病机","归因"}:
        args.update(effect=s,cause_or_mechanism=v,direction="effect_to_attribution")
    elif r in _DEFINES:
        args.update(applies_to=s,defined_name=v,direction="subject_to_name")
    elif r in {"例举","列举","列次","所包","组数","各有"}:
        args.update(collection=s,member=v,role=r)
    elif r in {"比拟","比喻","比作","似","相类"}:
        args.update(tenor=s,vehicle=v,relation="analogy")
    elif r in {"解释","所指","引述","评价","所述","自述","说明"}:
        args.update(topic=s,content=v,relation=r)
    elif r in {"原因","所伤","来源","失于","受于"}:
        args.update(effect=s,cause_or_mechanism=v,direction="effect_to_attribution")
    elif r in {"生","化","伤","胜","转为","合","受阻于","发象","生于"}:
        args.update(source=s,target=v,relation=r)
    elif r in {"察","知","观察","已知","依据","候","察法","判","条件","要求","所据","诊法","所见","方法","差别","差异"}:
        args.update(context=s,relation=r,criterion=v)
    elif r in {"具有","有","分"}:
        args.update(bearer=s,member=v,relation=r)
    elif r in {"归属","对应","上应","在天","在地","在体","在藏","在窍","归向","属","分类","主于","开窍于"}:
        args.update(source=s,target=v,relation=r,direction="forward")
    elif r in {"病位","俞位","部位","位于","内舍","所居","舍于","行于","附于","居于","注于","起于","止于","输于","循行","上络","入通于"}:
        args.update(bearer=s,site=v,spatial_relation=r)
    elif r in _TREAT or r in {"处理","处置","调节","补法","食味","另法","诊法","方式","入针"}:
        args.update(context=s,action=r,target=v)
    elif r in {"物候","纪候","气候","时令变化","初候","气变","气化","变化","变疫","变候"}:
        args.update(context=s,manifestation=v,kind=r,direction="forward")
    elif r in {"结果","预期","后果","所述后果","目的","转归","所述转归","后应","受抑结果","致"}:
        if loc["batch"]=="SW70A" and i["quote"].startswith("其果"):
            args.update(epoch=s,fruit=v)
        else:
            args.update(antecedent=s,consequent=v,direction="forward")
    elif r in {"动作","官职","职责","功能","作用","所出","作用于","所主"}:
        args.update(bearer=s,role=r,content=v)
    elif r in {"属性","特点","性质","气味","气","性","用","味","德","政","畜","虫","谷","色","声","臭","音","状态"}:
        args.update(bearer=s,attribute=r,value=v)
    elif r in {"顺序","次序","先后","时点","应时","发时","死时","病时"}:
        args.update(context=s,phase_role=r,marker=v)
        if r in {"顺序","次序","先后"} and v.startswith("先") and v.count("后")==1:
            a,b = v[1:].split("后")
            if a and b:
                args["action_sequence"]=dict(op="before",first=a,second=b)
    if out.get("predicate")=="seasonal_prediction":
        args["antecedent"]="冬伤寒"
    if r=="条件" and v.startswith("须"):
        args.update(goal=s,requirement=v[1:],direction="necessary_condition")


def calendar_checks(rows,studies,forms):
    readings = studies["X17.branches"]["data"]
    for n in (1351,1357,1675):
        parts = [forms[t["id"]]["bind"] for t in rows[n]["items"]
                 if "adopted_years" in forms[t["id"]].get("bind",{})]
        mapped = {k for b in parts for k in b["adopted_years"]}
        require(len(parts)==2 and mapped=={_YEAR[y] for y in readings["岁支读"]},n)
        if n==1351:
            require(not parts[0]["base_decodable"] and not parts[0]["base_years"],n)
        else:
            require({k for b in parts for k in b["base_years"]} == {_YEAR[y] for y in readings["单年读"]},n)
    require(forms["SW71A.54@59"]["time"]["index"]==6 and
            forms["SW71A.54@59"]["bind"]["channel"]=="厥阴","厥阴终气")
    clocks = [b["bind"]["quantity"] for b in forms.values()
              if b.get("bind",{}).get("quantity",{}).get("endpoint")=="end"]
    require([q["whole"]*2+q["fraction"][0] for q in clocks] ==
            studies["SW68.clock"]["data"]["终点（半刻）"],"四岁终点")
    pairs = studies["SW66.faces"]["data"]
    turn = studies["SW68.face"]["data"]
    for n in (1362,1364,1408):
        for item in rows[n]["items"]:
            if item["relation"] not in ("左","右"):
                continue
            p = forms[item["id"]]["bind"]
            ref = next(v for v in (turn if n==1408 else pairs)
                       if v[{1362:"上",1364:"下",1408:"气"}[n]]==p["center"])
            require(ref[("面北" if p["facing"]=="north" else "面南")+item["relation"]] ==
                    p["neighbor"], item["id"])
    for t in rows[1694]["items"]:
        if t["relation"] in ("上临","下加"):
            b = forms[t["id"]]["bind"]
            kind = "天符" if b["position"]=="sky" else ("同天符" if b["level"]=="太" else "同岁会")
            require(t["subject"][:2] in studies["SW71B.same"]["data"][kind], t["id"])


# 只列原稿与采用释义确有差异的分项。异本提到的另一种解释不据此升为底本事实。
# 同一处同一条校记只替换受影响的量、词或条件；疾候列表中其余各项照旧。
_RAW_TERMS = {
    "SW42.35@7":("SWA.914","逢寒則蟲","虫行感","底本蟲，王注取如虫行。急字另据太素、甲乙。"),
    "SW56.27@6":("SWA.1120","浮白二穴","二穴","按本地合列的二穴，不计两侧倍数。"),
    "SW63.9@7":("SWB.1283.a","手中指、次指","手中指及次指爪甲上去端如韭叶各一痏","原稿并列两指，不以所校第四指回改。"),
    "SW69.12@17":("SWB.1491.a","藏氣伏化，氣獨治之","藏气伏化","按底本句读，化字留在伏后。"),
    "SW69.12@18":("SWB.1491.a","藏氣伏化，氣獨治之","气独治之","按底本下句不补化字。"),
    "SW69.13@19":("SWB.1492.a","草木斂蒼，乾凋隕病","草木敛苍","依本地句读，苍字不移入后项。"),
    "SW69.13@20":("SWB.1492.a","草木斂蒼，乾凋隕病","干凋陨病","底本病字在本句之末，不据此诊断。"),
    "SW69.33@6":("SWB.1512.a","其化甚大","其化甚大","原句大字属上。"),
    "SW70B.14@12":("SWB.1598.a","曰瘍","疡","底本作曰，不据口字限定疡的部位。"),
    "SW70B.16@37":("SWB.1600.a","止水，增味","止水","增字在下句。"),
    "SW70B.16@38":("SWB.1600.a","增味迺鹹","增味乃咸","增字在味前。"),
    "SW71A.23@57":("SWB.1649.a","汙之","污之","照底本汙字，未用类经汗字替换。"),
    "SW71A.26@11":("SWB.1652.a","上熱、鬱血","上热","底本四项分列。"),
    "SW71A.26@12":("SWB.1652.a","上熱、鬱血","郁血","底本郁字在血前。"),
    "SW71A.26@13":("SWB.1652.a","溢血、泄心痛","溢血","底本血字在溢后。"),
    "SW71A.26@14":("SWB.1652.a","溢血、泄心痛","泄心痛","底本泄字在心痛前，不将之接作血泄。"),
    "SW71A.31@14":("SWB.1657.a","頭痛、血、","血","底本未见崩字，未据此判定出血种类。"),
    "SW71A.31@87":("SWB.1657.b","觀氣寒用","观气寒用以调其过","保留底本用字，不按温字释之。"),
    "SW71A.47@22":("SWB.1673.a","淋目、瞑目、赤氣","淋目","依底本句读。"),
    "SW71A.47@23":("SWB.1673.a","淋目、瞑目、赤氣","瞑目","依底本句读。"),
    "SW71A.47@24":("SWB.1673.a","赤氣鬱於上而熱","赤气郁于上而热","末两项共用底本一项，赤字不属目。"),
    "SW71A.47@25":("SWB.1673.a","赤氣鬱於上而熱","赤气郁于上而热","末两项共用底本一项，赤字不属目。"),
    "SW74B.4@11":("SWB.1859.a","陰病血見少腹","阴病血见少腹","本地标点将少腹系于血见。"),
    "SW74B.4@12":("SWB.1859.a","少腹，痛腫","痛肿","少腹已系于前项。"),
    "SW74B.18@21":("SWB.1873.a","平以苦濕","苦湿","不据类经、直解改湿为温。"),
    "SW74B.29@12":("SWB.1884.a","血泄皮膚，否腫","或血泄皮肤","皮肤属血泄所指。"),
    "SW74B.29@13":("SWB.1884.a","血泄皮膚，否腫","痞肿","皮肤在上句，保留否作痞的释义。"),
    "SW71C.10@11":("SWB.1743.b","為時始生始長","始生始长","底本时后无雨，保留明说的生长，不增时雨。"),
    "SW75.34@7":("SWB.2017.a","五藏菀熟","五藏菀熟","本段也作熟，未改作热。"),
    "SW75.23@5":("SWB.2017.a","八風菀熟","八风菀熟","按底本用字保留，仅作所论原词。"),
    "SW72.4@2":("SWB.2093.a","須窮法刺","穷法刺","正文未调换法刺二字，括内另有疑误说明。"),
    "SW72.6@14":("SWB.2095.a","天內窒抑之","天内窒抑","天内、天芮分列，不推定同指。"),
    "SW72.8@3":("SWB.2097.a","地皛窒抑之","地皛窒抑","地皛、地晶分别存字。"),
    "SW72.18@11":("SWB.2107.a","微即微，三年至","三年至","原例微、甚两句均写三年至，无首、后二字。"),
    "SW72.18@12":("SWB.2107.a","甚即甚，三年至","三年至","原例微、甚两句均写三年至，无首、后二字。"),
    "SW72.20@18":("SWB.2109.a","以濕法刺","明失守以湿法刺","照湿字断读，不补穷字。"),
    "SW72.22@30":("SWB.2111.a","外固，了地一尺","外固","底本了字属下句。"),
    "SW72.22@31":("SWB.2111.a","外固，了地一尺","了地一尺筑实","底本了字在地字之前。"),
    "SW73.7@45":("SWB.2124.c","即少陰未升天也","少阴未升天","只改本句所阻，前述少阳欲升的上下文仍在。"),
    "SW73.9@73":("SWB.2126.c","天（一作「大」）清朝暮","天清朝暮","底本取天，括注大字为异读。"),
    "SW73.11@26":("SWB.2128.a","䐜（一作「填」）臆不食","䐜臆不食","填是括注所列另一字，仍保留不食。"),
    "SW73.11@61":("SWB.2128.b","喉閉，溢乾","喉闭溢干","溢干所指存疑，不作嗌干症候。"),
    "SW73.17@13":("SWB.2134.b","癸巳相會","癸巳","按原句保留巳，不作天干己。"),
    "SW73.17@33":("SWB.2134.c","土勝而羽化","土胜羽化","羽不换雨。"),
    "SW73.17@34":("SWB.2134.c","水復即風","水复即风","保留水复，未改木复。"),
    "SW73.17@48":("SWB.2134.d","地下奉天","天阳明地太阴地下奉天","下不改作不。"),
    "SW73.17@49":("SWB.2134.e","乙巳相會","乙巳","巳不改作天干己。"),
    "SW73.19@38":("SWB.2136.b","諜慮出焉","谍虑","按本句所出，不用异本谋字。"),
}


def original_binding(loc,item):
    """底本相对采用读法的差量。重算受影响的实参，避免旧的校读值藏在复合项中。"""
    k=item["id"]
    changes={}
    if k in _RAW_TERMS:
        case,raw,v,reason=_RAW_TERMS[k]
        require(case in loc["readings"] and raw in loc["text"],k)
        changes.update(object=v,basis=case+" "+reason)
    if k in ("SW68.34@1","SW71C.21@1"):
        case="SWB.1437.a" if k=="SW68.34@1" else "SWB.1754.a"
        changes.update(basis=case+" 底本只言有奇，余刻见校注，不带入原读。")
    if k in ("SW21.26@9","SW21.27@8","SW31.24@13"):
        changes.update(time=dict(op="day_stem",stems=["戊"],unknown=["已"]),
                       basis="SWA.490a 原稿作戊已。已不能直接解为天干己。")
    if k=="SW21.27@9":
        changes.update(conditions=["甲乙不愈","戊已不死"],basis="SWA.490a 依原稿戊已承前不死，未用己字补全。")
    if k=="SW46.6@2":
        changes.update(subject="精有所寄",object="安",predicate="result",relation="结果",
                       basis="SW.960.rest 依底本寄则安及王注，隔离后来倚字和不安的释读。")
    if k in ("SW50.36@5","SW50.36@6"):
        changes.update(subject="阴刺",basis="SWA.1083b 仅太素等另读阳刺，底本主名仍称阴刺。")
    if k=="SW62.22@3":
        changes.update(conditions=["血气未并","五藏安定","孙络水溢"],exceptions=[],
                       basis="SWB.1222.a 底本孙络水溢，仍与血气未并、五藏安定同需。")
    if k=="SW69.33@7":
        changes.update(conditions=["常之二"],basis="SWB.1512.a 大字在底本上句，下一项条件为常之二。")
    if k=="SW70A.57@8":
        changes.update(conditions=["上羽而长"],object="气不化",basis="SWB.1584.a 按底本长字在逗号前，主语为气。")
    if k=="SW71A.13@1":
        changes.update(subject="太司天",
                       basis="SWB.1639.a 底本太字后无阳字，未给足司天名。")
    if k=="SW74B.42@9":
        changes.update(subject="病半",basis="SWB.1897.a 底本文病半，不换身半。")
    if k=="SW74D.2@1":
        changes.update(conditions=["风掉胘"],basis="SWB.1959.a 保留胘字，与 SW74D.classify 的原词一致。")
    if k=="SW74D.31@9":
        changes.update(subject="汗者",object="下",predicate="treatment",conditions=["已辨阴阳","已定中外"],
                       basis="SWB.1988.a 底本文汗者下之，原字面以汗者为适用对象，非汗、下两项选择。")
    if k=="SW79.36@12":
        changes.update(subject="天水之精",basis="SWB.2083.a 底本天字不改夫。")
    if k in {"SW79.37@1","SW79.37@2"}:
        changes.update(object="神气传于心精" if k.endswith("@1") else "上不传于志",
                       basis="SWB.2084.a 底本精字在心后，不作下句主语。")
    if loc["line"]==2097 and item["conditions"]==["地皛窒抑"]:
        changes.update(conditions=["地皛窒抑"],basis="SWB.2097.a 原稿木欲降段所承的地皛窒抑。")
    if k=="SW73.9@4":
        changes.update(conditions=["地皛窒抑而胜"],basis="SWB.2097.a 原稿厥阴降地段为地皛，不作地晶。")
    if k in ("SW72.6@15","SW72.6@16"):
        changes.update(conditions=["天内窒抑"],basis="SWB.2095.a 同段水欲升承原句天内窒抑。")
    if loc["line"] in (2124,2126) and item["time"]=="巳亥年":
        changes.update(time=dict(op="calendar",year=_YEAR["己亥"],scope="year"),time_role="guard",
                       basis=changes.get("basis","")+"SWB.2124.a 升降两段分别同承己亥年，单年读不扩至巳亥两支。")
        if k=="SW73.7@18":
            changes.update(conditions=["厥阴木迁正"],basis=changes["basis"]+" SWB.2124.b 原句无未字。")
    if k=="SW73.9@64":
        changes.update(conditions=["太阴未退位"],object="少阳未得降",
                       basis=changes["basis"]+" SWB.2126.b 同句按底本太阴、少阳配对，前文阳明降地保留。")
    if loc["line"]==2134 and "已交壬午" in item["conditions"]:
        changes.update(conditions=["辛巳天数有余","已交壬未"],
                       basis="SWB.2134.f 原例先称壬午而后称壬未。壬未不在六十干支中，保留不可解的交年参数。")
    if not changes:
        return {}
    original=dict(item,**{a:v for a,v in changes.items() if a in ("subject","object","conditions")})
    if k=="SW46.6@2":
        original["relation"]="结果"
    if k=="SW74D.2@1":
        original["subject"]="诸风掉胘"
    args=math_binding(loc,original).get("bind",{}).copy()
    if k=="SW74D.2@1":
        args["all_of"]=["风掉胘"]
    if k=="SW73.11@61":
        changes.update(object="喉闭",predicate="disease_sign",gap="原句溢干的医学所指未定，仍保留喉闭。")
        args.update(sign="喉闭",unresolved="溢干")
    _raw_slots(item,changes,args)
    if changes.get("predicate")=="textual_reading":
        args.update(term=original["object"],decodable=False)
    if k=="SW63.9@7":
        args.update(sites=["手中指","次指"],count_each=1,unit="痏")
    if k=="SW73.9@64":
        args.update(channel="阳明",position="descent",blocked="少阳")
    if k=="SW72.8@3":
        args.update(source="木欲降",target="地皛窒抑",relation="受阻于")
    if k in ("SW21.26@9","SW21.27@8","SW31.24@13"):
        args["literal_day_stems"]=["戊","已"]
    if k in ("SW68.34@1","SW71C.21@1"):
        args.pop("remainder")
    changes["bind"]=args
    return changes


# 针解篇先列九数，另列人体对应和各针所主。这三组的次序不等于观察目标相同。
_NINE = ("天","地","人","时","音","律","星","风","野")
# 《太素》杨注候读在原分片中的医学参数。点位是候读中的分位，非针号。
_CANDIDATES = (
    ("野",None,"correspondence",dict(orifices=9,count=365,counted=None)),
    ("人",1,"observe",dict(axis="movement",alternatives=["动","静"])),
    ("天",2,"observe",dict(axis="colour",cardinality=5)),
    ("星",None,"observe",dict(site="发",feature="光泽",present=False)),
    ("音",1,"observe",dict(axis="human_voice",members=["宫","商","角","徵","羽"])),
    ("律",None,"observe",dict(axis="degree",alternatives=["虚","实"],motion=["升","降"])),
    ("地",1,"observe",dict(axis="height",alternatives=["高","下"],degree="有余")),
    ("野",1,"observe",dict(site="节气输穴",count=365,closed=True,leaking=False)),
    ("人",1,"observe",dict(site="齿",additional=[["泄","多"],["血","少"]])),
    (None,10,"change",dict(axis="tone",member="角",ordinal=None)),
    (None,5,"observe",dict(axis="缓急",alternatives=["缓","急"],bearer=None)),
    (None,6,"observe",dict(axis="degree",level="不足")),
    (None,3,"observe",dict(site="关节",feature="寒")),
    ("人",9,"observe",dict(periods=4,qualities=["寒","温","燥","湿"])),
    ("时",1,"observe",dict(relation="opposite",terms=None)),
    ("时",1,"interpret",dict(domain="direction",cardinality=4,distributive=True)),
)
_RAW_QI = {"太陽":"太阳","少陽":"少阳","陽明":"阳明","太陰":"太阴","少陰":"少阴","厥陰":"厥阴"}


def _correspondence(loc,i,out,args):
    n=loc["line"]
    pos=int(i["id"].split("@")[1])
    r,s,v=i["relation"],i["subject"],i["object"]
    if n==1408 and r=="中见":
        pair=re.search(r"(.{2})之上，(.)氣治之，中見(.{2})。$",loc["text"][:i["end"]])
        require(pair and _RAW_QI[pair[1]]==s,i["id"])
        middle=_RAW_QI[pair[3]]
        if middle!=v:
            out.update(object=middle,basis="据六微旨大论本句中见后的经名纠正旧分项错接，原读和采用读法相同。")
        out["predicate"]="qi_middle"
        args.update(channel=s,middle=middle,position="middle")
    elif n==1408 and r=="治于":
        out["predicate"]="qi_governor"
        args.update(channel=s[:2],governor=v,position="above")
    if n==1078 and r=="对应":
        group=_NINE.index(v)+1
        args.update(group_index=group,group=v,kind="ordinal" if pos<=9 else "body")
        if pos==19:
            args.update(orifices=9,collaterals=365)
    if n!=1079:
        return
    if pos<=9:
        args.update(needle=pos,focus=v,action="site" if pos<=5 else v[0])
    elif pos==10:
        args.update(needle=9,action="除",count=365,counted="节气")
    elif pos>=17:
        group,division,op,target=_CANDIDATES[pos-17]
        out.update(predicate="candidate_correspondence",role="candidate",
                   basis="《太素》卷十九知针石杨注的候选。试以针解前段九数定上位，分位、所候与针号分别绑定。")
        args.update(operator=op,group=group,group_index=_NINE.index(group)+1 if group else None,
                    division=division,clinical_candidate=target,accepted=False)
        out["gap"]="原句分组和分位功能未决，候选不作正文断言。"


def _temporal_role(loc,i,out):
    if not (i["time"] or out.get("time")):
        return
    n=loc["line"]
    op=out.get("time",{}).get("op")
    if i["layer"]=="序跋" or i["mode"]=="语境":
        role="history"
    elif n in (72,81,82,106) and i["time"] in _SEASON:
        role="result"
    elif 1320<=n<=1326:
        role="guard" if i["relation"]=="死时" else "result"
    elif op in {"before","after","age","month","lunar_day","year_branch","qi_phase","qi_range",
                "day_stem","season","one_of","day_period","elapsed","course_day","respiration","dose_number"}:
        role="guard"
    elif i["mode"] in ("宜","禁","可") and op in ("stage","duration","immediate"):
        role="result"
    elif i["relation"] in {"预期","结果","后果","转归","预后","顺序","至期"} or op=="immediate":
        role="result"
    else:
        role="guard"
    out["time_role"]=role


def _specialized(loc,i,b,a):
    """从本书语境取模板的具体参数。古单位不换算，案例、引用和问答不升格。"""
    k,s,r,v,m=(i[t] for t in ("id","subject","relation","object","mode"))
    n=loc["line"]
    if m=="设问":
        field={"含义":"meaning","何谓":"meaning","病名":"diagnosis","原因":"cause","何因":"cause",
               "何治":"treatment","补泻方法":"treatment","候法":"examination","各有何病":"disease",
               "病脏":"organ","机制":"mechanism","有余不足的表现":"sign"}.get(v)
        if field:
            a.update(topic=s,unknown=field,asserted=False)
        return
    if m in ("异文","推测"):
        a.update(about=s,alternative=v,parameter=r,accepted=False)
        return
    if m in ("待考","语境"):
        return
    if i["layer"]=="序跋":
        if r=="经过":
            b["predicate"]="historical_event"
        a.setdefault("reported_by",i["speaker"])
        a.update(historical_subject=s,field=r,content=v)
        return
    if n in (48,49,50,51,1042) and i["time"] in _SEASON and r in {"结果","预期","表现","病候"}:
        b["time_role"]="result"
    if k in ("SW50.5@7","SW50.5@8","SW50.5@9"):
        b.update(time=dict(op="recurring",period="season",month="last",duration_days=18,
                           repetitions=4,total_days=72),time_role="result")
    if r=="食物" and s.endswith("味") and s[0] in _TASTES:
        b.update(predicate="food_taste",quantifier="instance")
        a.update(food=v,taste=s[0],direction="food_to_taste")
    if r in ("君数","臣数","佐数"):
        group=[x for x in loc["items"] if x["subject"]==s and x["relation"] in ("君数","臣数","佐数")]
        role={"君数":"ruler","臣数":"minister","佐数":"assistant"}[r]
        b.update(predicate="cardinality",quantifier="count",joint=[x["id"] for x in group],role=role)
        a.update(size=s,count_role=role,cardinality=numeral(v))
    if r=="提问" and m=="陈述":
        if k=="SW46.49@6":
            b.update(predicate="assessment",basis="陈述此例的两类数目，没有向对方发问。")
            a.update(instance=s,excess=5,deficient=2)
        elif k=="SW39.66@2":
            b.update(predicate="frequency",basis="以月生死为痏数，明示随月变化，未指明此次数。")
            a.update(unit="痏",depends_on="lunar_phase",value=None)
        else:
            require(v=="三痏" and "三痏" in i["quote"],k)
            b.update(predicate="cardinality",quantifier="count",basis="经文直接列三痏，保留旧表提问字段供对照。")
            a.update(cardinality=3,unit="痏",context=s,action="刺")
    if r=="年限" and v.startswith("不过"):
        a.update(population=s,maximum=numeral(v[2:-1]),unit="岁",inclusive=True)
    if r=="行列" and "quantity" not in a:
        z=re.fullmatch("各([一二])行每?行([五六])",v)
        if z:
            a.update(rows_per_side=numeral(z[1]),sites_per_row=numeral(z[2]),site=s)
    if r in {"行度","长度"} and "度" in v:
        z=re.search(f"({_NUM})度",v)
        if z:
            a.update(degrees=numeral(z[1]),remainder_positive="有奇" in v)
            if k=="SW68.34@1":
                a.update(remainder=dict(unit="刻",numerator=175,denominator=2))
                b["basis"]="SWB.1437.a 按王注另列余刻，不将六分的起刻换算成半刻。"
    if k=="SW71C.21@1":
        a.update(remainder=dict(unit="刻",numerator=175,denominator=4))
        b["basis"]="SWB.1754.a 余数按新校正四十三刻又四十分之三十。"
    if r=="起刻":
        a.update(begin=numeral(v.replace("复始","")[:-1]),unit="刻")
        if i["time"].startswith("日行"):
            a["solar_cycles"]={"一":1,"再":2,"三":3,"四":4,"五":5}[i["time"][2]]
        elif s=="戊辰初气":
            a.update(year=_YEAR["戊辰"],phase=1)
    if r=="气会":
        a.update(branches=[_BRANCHES.index(z) for z in s[:-1]],same_phase=True)
    if r=="周期":
        a.update(cyclic=True)
        if v in ("六期一备","五岁一周"):
            a.update(length=numeral(v[0]),unit=v[1],cycles=1)
    if r=="积盈":
        a.update(steps=24,total_ticks=100,total_days=1)
    if k=="SW73.9@2":
        b.update(time=dict(op="sequence",duration_years=3,then="next_year",scope="calendar"),time_role="result")
        a.update(phase="sky",direction="descent",next_phase="earth",side="left")
    if r=="条目" and s in _DIGIT:
        a.update(ordinal=numeral(s),member=v)
    if r=="根" and s in _SHAO:
        a.update(channel=s,root_site=v)
    if r=="间隔" and v=="间日一刺":
        a.update(interval_days=2,occurrences=1,action="刺")
    if k=="SW72.8@3":
        a.update(source="木欲降",target="地晶窒抑",relation="受阻于")
    if k=="SW73.9@64":
        a.update(channel="阳明",position="descent",blocked="阳明")
    if r in {"司天","在泉","司气","间气","居气","主治"} and s in _SHAO and loc["batch"]=="SW74A":
        role={"司天":"sky","在泉":"earth","司气":"governing","间气":"intervening",
              "居气":"residing","主治":"govern"}[r]
        b["predicate"]="qi_transformation"
        a.update(channel=s,role=role,transformation=v)
    if r=="反胜者" and s.endswith("司天反胜"):
        a.update(position="sky",influence=s[0],counteracting=v)
    if r=="不同之候":
        a.update(collection=s,member=v,distinct_role=True)
    if r in {"右寸","左寸","尺","寸口","寸"} and s in ("北政","南政"):
        a.update(regime=s,site=r[-1] if len(r)>1 and r[0] in "左右" else r,
                 side=r[0] if r[0] in "左右" else None,response=False)
    if r=="与同":
        a.update(tone=s,compared_with=v,scope="transformation")
        if k=="SW70A.25@4":
            a.update(fraction=[1,2],compared_with="商金")
    if r in {"动","其动"} and s.startswith("刺中"):
        a.update(event="刺中",site=s[2:],response=v,direction="forward")
    if r=="求" and s in ("在标","在本") and v in {"标","本"}:
        b.update(quantifier="exists",strength="possible")
        a.update(location=s[1:],sought=v,modal="possible")
    if r=="犯":
        a.update(climate=s[-1] if s!="寒热" else v[-1],used=v[-1],matched=True)
    if r=="服量":
        a.update(dose_size=v,context=s,parity_restricted=False)
    if r in {"目的","目标","意欲","期望","愿望","用意","所欲","不欲","用途"}:
        a.update(goal=v,agent_or_context=s,desired=r!="不欲")
        if m=="陈述":
            b["strength"]="purpose"
    if r=="必要条件":
        a.update(goal=s,requirement=v,direction="only_if")
    if r in {"可","可生","可知","可能作用","能生","能","足以治","有益"} and m=="陈述":
        b.update(strength="possible")
        a.update(subject=s,possible=v)
    if r=="过失" or r in ("所失","所漏","漏问"):
        a.update(agent=s,omission_or_error=v,omitted_question=r=="漏问")
    if r=="始位" or r=="行向" and i["subject"].endswith("气"):
        season = s.removeprefix("故")[0]
        if season in _SEASON:
            a.update(season=_SEASON[season],position=v.rstrip("行"),initial=r=="始位")
    if r=="经过":
        if s=="黄帝":
            b.update(predicate="historical_event")
            a.update(person=s,event=v,stage=v[0])
        else:
            b.update(predicate="trajectory")
            a.update(bearer=s,segment=v)
            if s=="食气入胃":
                a.update(branch="肝" if "肝" in i["quote"] else "心")
            z=re.fullmatch("(入|贯|络|出于|上输|上归|下输|注于|循|散于|熏于|系)(.+)",v)
            if z:
                a.update(path_action=z[1],complement=z[2])
    if r=="期":
        a.update(event=s,deadline=v)
        if v=="不过十日":
            a.update(maximum_days=10,inclusive=True)
    if r=="所从" and s=="六气":
        a.update(options=["本","标本","不从标本"],exclusive=None)
    if r in {"归","出","入","发于","络","通于","游于","会于","出于","内舍","始位","受气于","始于","极于","趋向","方向","行向","起点","起源","朝向","眚方","临","迁移","聚于","结于","施于","外在","先受"}:
        a.update(bearer=s,position_or_path=v,spatial_relation=r)
    if r in {"过在","致病条件","本于","源于","伤于","受伤于","受邪","不迁正原因","喘出于","受制"}:
        a.update(context=s,attributed_to=v,causal_role=r)
    if not a:
        _remaining_arguments(loc,i,b,a)


def _remaining_arguments(loc,i,b,a):
    s,r,v,m=(i[t] for t in ("subject","relation","object","mode"))
    if i["id"]=="SW03.28@1":
        a.update(bearer=b["subject"],attribute=r,value=v)
    elif r in {"为","在地为","化为","类","同候","共性","分合","同化","统属"}:
        a.update(described=s,classification=v,direction="forward")
    elif r in {"制","节","取数","度","数","常数","数量","合计","篇数"}:
        a.update(collection=s,magnitude=v,measure_role=r)
        if re.fullmatch(_NUM,v):
            a["cardinality"]=numeral(v)
    elif r in {"求","还刺","调","所用","宜用","原则","止限","限度","治保","限制","慎","趋避","发散","平疴","存想","优先","治于"} or m in {"宜","禁"}:
        a.update(context=s,act=r,argument=v)
    elif r in {"说","错认","识别","分辨","见于","所知","共知","所学","明察","先察","明","知","论","所闻","已闻","判断","闻","取决于","征兆","可见于","认识方法","测"}:
        a.update(observer_or_subject=s,criterion=v,epistemic_relation=r)
    elif r in {"病势","来复","先于","应位","始盛","变化","时序","病程","后继","发作","气至","转变","发郁","期","停止","起时","萌发","反应","所称结果","时差","时间","生死","寿夭","变","其动","发暴","运动","动","其气"}:
        a.update(antecedent=s,consequent=v,transition=r,direction="forward")
    elif r in {"比较","相同","差异","等同","相合","与同","关系","关联","差别","区分","共知","符合","对应","合","同化","似"}:
        a.update(left=s,right=v,relation=r,permits_substitution=False)
    elif m=="可":
        a.update(context=s,possibility=v,relation=r)
    elif m in {"陈述","否定"}:
        a.update(bearer=s,attribute=r,value=v)


def _check_layers(rows, bindings):
    # 只比对已明列的六组，语序不决定经名赋值。
    middle,legacy,corrected = {},{},[]
    for i in rows[1408]["items"]:
        if i["relation"]!="中见":
            continue
        s,k=i["subject"],i["id"]
        legacy[s]=i["object"]
        middle[s]=bindings[k].get("object",i["object"])
        if middle[s]!=legacy[s]:
            corrected.append(k)
    require(middle=={"少阳":"厥阴","阳明":"太阴","太阳":"少阴","厥阴":"少阳","少阴":"太阳","太阴":"阳明"}
            and all(d[d[q]]==q for d in (middle,legacy) for q in _SHAO)
            and corrected==[f"SW68.5@{j}" for j in (16,18,22,24)],"中见不以自反检验代替经文")
    # 前段九数、九项身体对应逐个回读；九针所主保留为另一列。
    groups=rows[1078]["items"]
    require([x["object"] for x in groups[:9]]==list(_NINE)==[x["object"] for x in groups[10:]],"针解九组")
    comparison=[]
    for j in range(9):
        a,b,c=groups[j],groups[10+j],rows[1079]["items"][j]
        require(bindings[a["id"]]["bind"]["group_index"]==j+1==
                bindings[b["id"]]["bind"]["group_index"]==bindings[c["id"]]["bind"]["needle"],a["id"])
        comparison.append(dict(group=a["object"],body=b["subject"],primary=c["object"],
                               sources=[a["id"],b["id"],c["id"]]))
    require(comparison[4]["body"]=="人声" and comparison[4]["primary"]=="骨","五音与第五针")
    candidates=[x for x in rows[1079]["items"] if x["mode"]=="待考"]
    require(len(candidates)==16,"候法十六片")
    cells={}
    for i in candidates:
        value=bindings[i["id"]]["bind"]
        require(value["accepted"] is False and value["clinical_candidate"],i["id"])
        if value["group_index"] and value["division"]:
            cells.setdefault((value["group_index"],value["division"]),[]).append(i["id"])
    require(cells[3,1]==["SW50.34@18","SW50.34@25"] and
            cells[4,1]==["SW50.34@31","SW50.34@32"],"同分多候")
    require(bindings["SW72.8@3"]["object"]=="地晶窒抑" and
            bindings["SW72.8@4"]["conditions"]==["地晶窒抑"],"地晶须及所承条件")
    require(bindings["SW39.66@2"]["bind"]["depends_on"]=="lunar_phase" and
            bindings["SW39.66@2"]["bind"]["value"] is None and
            all(bindings[k]["bind"]["cardinality"]==3 for k in ("SW39.55@6","SW39.57@4")),
            "随月痏数不能承邻项三痏")
    require(bindings["SW03.22@2"]["time_role"]=="result" and
            bindings["SW65.5@8"]["time_role"]=="guard" and
            bindings["SW71A.54@59"]["time_role"]=="guard","先决时间和结果时间")
    readings={}
    for l in rows.values():
        for i in l["items"]:
            k=i["id"]
            require(bindings[k] or i["mode"] in ("设问","语境"),k)
            other=original_binding(l,i)
            if other:
                references=re.findall(r"SW(?:A|B)?\.[0-9]+[ab]?(?:\.[a-z]+)?",other["basis"])
                require(references and all(ref in l["readings"] for ref in references),k)
                for ref in references:
                    readings.setdefault(ref,[]).append(k)
    require(len(readings["SWB.2124.a"])==32 and len(readings["SWB.2134.f"])==11 and
            len(readings["SWB.2097.a"])==7,"跨分项校读")
    roles=Counter(b["time_role"] for b in bindings.values() if "time_role" in b)
    return dict(middle=middle, corrected_middle=corrected, groups=comparison, reading_items=readings,
                time_roles=dict(roles),
                fragment=dict(reading="SWA.1079",scope="仅按太素杨注试读。分位可有多个观察目标。数目相等不能确定是同一名录。",
                             shared=[dict(group=g,division=d,items=keys) for (g,d),keys in cells.items() if len(keys)>1],
                             undetermined="SW50.34@27",references=["SW50.33@19","SW50.34@10","SW50.34@17"]),
                proofs=[LEAN+n for n in ("middle_sources","middle_agreement","probes_fit",
                                         "multiple_targets","rate_open","count_does_not_align")])


# 《遗编》举例。上下两种失守情况不因年名相同而合成一次事件。
_FAILURE = {"甲子":("土","己卯"),"丙寅":("水","辛巳"),"庚辰":("金","乙未"),
            "壬午":("木","丁酉"),"戊申":("火","癸亥")}
_EARTH_CASE = {"甲子":13,"丙寅":16,"庚辰":18,"壬午":22,"戊申":13}


def _slot(name, sort, raw, **constraints):
    return dict(parameter=name,type=sort,value=None,literal=raw,**constraints)


def _examples(loc,i,b,a):
    k=i["id"]
    if k=="SW19.51@1":
        a.update(exception_policy="exclude",exception_guard=["and","身汗","大便利"],exclude=[["and","身汗","大便利"]])
        b["basis"]="SWA.431 据下文实者活的两项并需条件，排除其合取才可援用五实死。"
    if k=="SW66.63@8":
        b["predicate"]="candidate_correspondence"
        a.update(direction="north",attribute="令",unresolved_slots=[
            _slot("command","climatic_term","（霜雪）",candidates=["霜雪","闭塞","严贞","霰雪"],
                  reading="SWB.1395.b",closed=False)])
    if k=="SW66.21@11":
        a["base_unknown"]=_slot("branch","earthly_branch","已",domain=list(_BRANCHES),
                                 reading="SWB.1351.a",valid_literal=False)
    if i["mode"]!="设例" or loc["line"] not in (2105,2106,2107,2108,2109,2134):
        return
    s,r,v=i["subject"],i["relation"],i["object"]
    year=s[:2]
    if year not in _FAILURE:
        return
    motion,lower=_FAILURE[year]
    on_earth=(int(k.split("@")[1])>=_EARTH_CASE[year] if loc["line"]!=2134 else s.endswith("地例"))
    a.update(nominal_year=_YEAR[year],motion=motion,example_scope="earth" if on_earth else "sky",
             excepted_regime=True)
    b.update(predicate="calendar_example",quantifier="instance")
    if on_earth:
        a.update(lower_seat=_YEAR[lower],stem_pair=[year[0],lower[0]])
    if loc["line"]==2134 and not on_earth and any(c.startswith("已交") for c in i["conditions"]):
        a.update(previous_year=(_YEAR[year]-1)%60,entered_year=_YEAR[year])
    if r in {"司天","司地","在泉","右间"}:
        channel,= [q for q in _SHAO if q in v]
        a.update(position={"司天":"sky","司地":"earth","在泉":"earth","右间":"right_interval"}[r],
                 channel=channel)
        if r in {"司地","在泉","司天"}:
            a["advanced"]="已迁正" in v
        if r=="右间":
            a["carried_from"]="previous"
            if v[2:4] in _YEAR:
                a["prior_seat"]=_YEAR[v[2:4]]
    elif r in {"早至","晚至","速至","徐至"}:
        a.update(arrival_year=_YEAR[v],pace="early" if r in ("早至","速至") else "late",
                 elapsed_years=(_YEAR[v]-_YEAR[year])%60)
    elif r=="至期":
        a.update(span=3,unit="年",part="first" if "首" in v else "later" if "后" in v else None)
    elif r=="迟速":
        a["conditional_pace"]=[["甚","速"],["微","徐"]]
    elif r=="相会":
        a.update(meeting=list(v),roles=["stem" if x in _STEMS else "branch" for x in v])
    elif r=="胜复":
        for t in re.finditer("([木火土金水])(胜|复)",v):
            a["winner" if t[2]=="胜" else "return_of"]=t[1]
        if len(v)>2 and v[1] in "胜复":
            a["quality"]=v[2:]
    elif r=="律候":
        a.update(pipes=[x for x in ("黄钟","太簇","姑洗","林钟","蕤宾") if x in v],
                 note=next((x for x in ("太羽","太商","太角","二角","商音") if x in v),None))
        if "不应" in v or "失和" in v:
            a["responsive"]=False
        elif "同" in v:
            a["unison"]=True
    elif r in {"大小善恶依据","轻重依据"}:
        a.update(assesses=["大小","善恶"] if r.startswith("大小") else ["轻","重"],
                 depends_on=v.split("及"))
    elif r in {"金运","木运","土运","水运","火运"}:
        if "非太过" in v:
            a["effective_excess"]=False
        if "虚" in v:
            a["deficiency"]="small" if "小虚" in v else "great" if "太虚" in v else "stated"
        m=re.search("受([木火土金水])胜",v)
        if m:
            a["overcome_by"]=m[1]
        if "或" in v:
            a["alternative"]=v.split("或",1)[1]
    elif r in {"设定","失守","失守机制"}:
        a.update(affected=[x for x in ("上","下","刚","柔","地","中运") if x in v],
                 circumstance=v,role="mechanism" if r=="失守机制" else "given")
        if "不合德" in v or "无合" in v or "不附" in v:
            a["joined"]=False
        if "不太过" in v:
            a["effective_excess"]=False
        if "未迁正" in v:
            a["advanced"]=False
    elif r=="形状":
        a.update(similar_to=v.removeprefix("如"),identical=None)
    elif r=="关系" and "不奉天" in v:
        a.update(sky=v[1:3],earth=v[4:6],earth_follows_sky=False)


def _raw_slots(item,changes,args):
    """只从存字读出确定的关系。未解词作为待填参数，不给它一个肯定的医学后件。"""
    k=item["id"]
    unknown=[]
    if k=="SW69.13@20":
        changes.update(predicate="seasonal_change",object="凋陨",
                       gap="凋陨二字明见，乾与病的句法所系未定，不能由本项断言草木病或人病。")
        args.update(manifestation="凋陨")
        unknown=[_slot("bearer","phenomenon_subject","乾凋隕病"),
                 _slot("attachment","clause_boundary","病")]
    elif k=="SW71A.13@1":
        changes.update(predicate="qi_timing",gap="先天关系明见，太字后所缺字不能仅由本句补齐。")
        args.update(position="sky",timing="early",reference="usual_arrival")
        unknown=[_slot("channel","six_qi","太",candidates=["太阴","太阳"],closed=False)]
    elif k=="SW71A.23@57":
        changes.update(predicate="textual_reading",gap="原列三法中的第一法作汙，不据此确定操作为汗。")
        args.update(position="sky",channel="阳明",ordinal=1,parallel_actions=["清","散"])
        unknown=[_slot("action","intervention","汙之")]
    elif k=="SW71A.26@14":
        changes.update(predicate="disease_sign",object="心痛",
                       gap="保留原列心痛，泄所附未定，不补出血泄或另立泄证。")
        args.update(sign="心痛",site="心",feature="痛")
        unknown=[_slot("attachment","clause_boundary","泄")]
    elif k=="SW71A.31@14":
        changes.update(predicate="textual_reading",gap="初气病候仅存血字，不断为血崩或血溢。")
        args.update(position="sky",channel="少阳",phase=1,topic="血")
        unknown=[_slot("sign","blood_sign","血")]
    elif k=="SW71A.31@87":
        changes.update(predicate="purpose",relation="目的",object="调其过",strength="purpose",
                       gap="以调其过为明示目的，寒用的断读与作用未定。")
        args.clear()
        args.update(position="sky",channel="少阳",observation="气",goal="调其过")
        unknown=[_slot("qualification","observation_modifier","寒用")]
    elif k=="SW75.34@7":
        changes.update(gap="五藏菀熟原词保留，未据此判定热证。")
        unknown=[_slot("qualification","condition","菀熟",reading="SWB.2017.a")]
    elif k=="SW75.23@5":
        changes.update(predicate="omission",object="八风菀熟",gap="雷公所漏的主题可定位，熟字的实义未定。")
        args.update(speaker="黄帝",reported_by="雷公",topic="八风",omitted=True)
        unknown=[_slot("qualification","condition","菀熟")]
    elif k=="SW72.20@18":
        changes.update(predicate="purpose",object="明失守",
                       gap="立地五年以明失守，湿法刺另存，未由湿字提出具体方法。")
        args.clear()
        args.update(goal="明失守",context="立地五年",years=5)
        unknown=[_slot("method","intervention","濕法刺")]
    elif item["subject"]=="壬午阳年太过" and "已交壬午" in item["conditions"]:
        changes.update(predicate="calendar_example",gap="壬未无对应干支年。只保留假设中的位置、胜复等关系。")
        args.update(entered_year=None,year_decodable=False)
        unknown=[_slot("entered_year","sexagenary_year","壬未",stem=8,branch=7,
                       valid_literal=False,reading="SWB.2134.f",shared=True)]
    if unknown:
        args["unresolved_slots"]=unknown
