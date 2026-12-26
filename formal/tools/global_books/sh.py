"""《伤寒论》分书迁移。两部传本采同一分项格式，方表、时序和校读各核原表。"""
from collections import Counter, defaultdict
import re
from itertools import product


LEAN = "MedicalHarness.Global.Books.SH."
HELD = {
    "设问": "只作所问目标，问中条件不充当答者事实",
    "设例": "限本例，保留设定作条件输入，不推广全体",
    "语境": "限定所指和后续文字，不另立医学结论",
    "异文": "对照分支，须按同一校读案整体选择",
    "推测": "保留说话者的可能判断，不能直接断定",
    "待考": "保留候选，不能据相邻文字补齐",
}
OPEN = {
    "SH17.4@3": "三十一证只有合数，汗后与吐下后合篇材料不能唯一分拆。",
    "SH17.6@3": "四证回指太阳篇，其他传本还列少阴，范围未定。",
    "SH22.3@3": "四十八证没有逐项对照，不能按方题计数。",
    "JG14B.24@3": "原方缺载，杏子汤组成不能从校者猜测确定。",
    "JG22.27@4": "胶姜汤缺方，校语不足以确定是否即胶艾汤。",
    "JG25.66@5": "括注黄字归属未明，相似物不能定为一种。",
}

# 只在相同论域比较关系；归到同一论域不产生同义替换。
DOMAINS = {
    "文献": "回指 题名 校勘 缺载 原载 署源 方文回指 方名对应 对应范围 所见书目 署名 另述 存佚 收录 编排 自述 原文异读 校读 异读 原读 编制",
    "数量": "证数 方数 卷数 原量 用量 各味用量 服量 每服 服次 频次 分服 列数 明列味数 列味数 取量 取水 煮取量 初取 煎取量 煎取 用水 用水量 用液 煎减量 规格 丸大 数量 名录项数 增量 减量 加量 合服量 再取量 给水量 剂量 人数 死亡比例 死者伤寒比例 服用限度 灸数",
    "药材": "列药 组成 取材 选材 加药 去药 加味 减味 另列药味 原记材料 另列材料 所食对象 取材部位 辅料",
    "制法": "炮制 修治 制法 先煮 加入 后入 纳入 另煎 另入 煮取 调和 煎时另入 丸形 煎煮标志 制法参照 加入次序 取材时点 附子炮制 杏仁炮制",
    "方剂": "方名 所用方 底方 方制 剂型 主治 兼主 兼治 亦治 用方 合方 变方名 试用 沿用 续服 复用条件 停服条件 加味条件 变更条件 后续条件 再与 另用",
    "治则": "治法 处置 服法 将息 食用限制 禁忌 调护 饮食 食 合食 食用 忌口 停服 用法 目的 治疗目的 补用 助用 益用 仅治 原则 刺 刺泻 治序 和法 下法 功效 功用 先刺 导法",
    "类属": "定义 归属 诊为 分型 分为 诊断 判为 命名 称为 名为 所得病名 病名 名称 提纲 包括 归类 病证所属 脉名",
    "器官部位": "部位 位于 病位 刺处 灸处 入 伤处 所用部位 施用部位 脉位 作用部位 所伤 原记部位",
    "病因": "病机 病因 归因 误因 原因 伤及 所致 所因 或因 成因 所举伤因 感受 禁因",
    "传变": "预见 转变 转属 受病 传入 转移 趋势 变化 转见 继见 转归 复发 先见 后见 变证 先病 现病 病程 病势 流向",
    "时间": "次第 先后 间隔 先行 后行 服程 服次间隔 时长 愈期 发病日 欲解时 病热 解时 持续 采期 时令 时机 时限 期限 周期 煎煮次数 服药间隔 加入时点 后续时点",
}
CATEGORY = {name: domain for domain, names in DOMAINS.items() for name in names.split()}
PARTS = set("列药 组成 取材 选材 炮制 修治 列味数 明列味数 列数 原量 方名 题名 方记部位 辅料".split())
NAMING = set("定义 称为 命名 名为 所得病名 病名 提纲 别名".split())
FORECAST = set("预见 预后 预期 预期反应 常规预期 法当 趋势 原述预期".split())


def domain_for(loc, item):
    rel = item["relation"]
    if rel in CATEGORY:
        return CATEGORY[rel]
    if item["layer"] == "序跋" or item["mode"] in ("待考", "设问"):
        return "文献"
    if item["layer"] == "方文" and rel in ("处理", "另取", "另加"):
        return "制法"
    if item["layer"] == "方文" and rel not in ("表现", "反应", "结果", "后果", "预期"):
        return "方剂"
    if rel.endswith(("所指","所示","所见")) or "脉" in rel:
        return "症候"
    if item["mode"] in ("宜","禁","可"):
        return "治则"
    if item["mode"] == "设例":
        return "实例"
    if rel in ("表现","兼症","结果","反应","转归","异状","形态","外候","后果","预期","面色",
               "预后","或见","必见","反见","判断","提示","变化","舌象","外证","兼候"):
        return "症候"
    return "其他"


def classify(loc, item):
    mode, rel, layer = item["mode"], item["relation"], item["layer"]
    dom = domain_for(loc, item)
    if mode in HELD:
        kind, scope = mode, HELD[mode]
        if item["id"] in NECESSARY:
            scope = "保留原表推测层和必然预期，实际兑现另给前提"
    elif layer == "序跋" or dom == "文献":
        kind, scope = "记载", "限于该处编排、归属或文献报告"
    elif layer in ("注文", "引文", "校语") or item["speaker"] in ("医者","病人","病家人","文中所驳者"):
        kind, scope = "观点", "只归于原发言者，接受其判断另需依据"
    elif rel.endswith("条件") and layer=="方文":
        kind, scope = "组成", "这是后续判断的条件，不据此认定条件已成立"
    elif rel in PARTS or layer == "方文" and dom in ("数量", "制法") and not item["conditions"] and mode == "陈述":
        kind, scope = "组成", "限本方及本次列药或制备步骤，保留原量、部位和加工限定"
    elif rel in NAMING or loc["line"] == 765 and rel == "所指":
        kind, scope = "定义", "按该篇的命名或提纲解释，双向替换另须证明"
    elif item["conditions"] or item["exceptions"] or mode in ("禁", "宜", "可") or rel in FORECAST:
        kind, scope = "规则", "仅在所述主体及阶段给齐条件时按原语气单向援用"
    elif dom in ("类属","传变","器官部位","病因","方剂","时间","治则") or rel in ("相似","所指","提示","判断","属性","特性"):
        kind, scope = "关系", "只按原主体到所述对象的方向解释"
    else:
        kind, scope = "事实", "只记原主体在相应语境中的明文判断"
    if layer == "方文" and item["speaker"] != "方文":
        scope += "，附方保留所署来源"
    if rel in FORECAST or rel in ("目的","治疗目的"):
        scope += "，预期或目的不保证实现"
    if item["exceptions"]:
        scope += "，须有排除例外或明示否定的证据"
    if mode in ("禁","可","宜"):
        scope += "，不据此判定实际行为"
    if item["time"].startswith("方后第"):
        scope += "，步骤序号不换算为日数"
    if loc["line"] == 2585:
        kind, scope = "规则", "先后条件见主体，按同一发作的指定两次事件比较，欲解仅为预期"
    if loc["line"] == 2308 and layer == "正文":
        scope = "先渴后呕须同一发作且指定渴呕两次，反序不推出无水停"
    return dict(kind=kind, domain=dom, scope=scope, limit=OPEN.get(item["id"], ""))


def require(ok, ref):
    if not ok:
        raise ValueError(f"伤寒、金匮分项核对失败，{ref}")


def expect(rows, n, pos, phrase, mode, obj, conditions=(), exceptions=(), time=""):
    it = rows[n]["items"][pos-1]
    require(phrase in it["quote"] and (it["mode"], it["object"], it["conditions"],
            it["exceptions"], it["time"]) == (mode, obj, list(conditions), list(exceptions), time), it["id"])
    return it["id"]


def tables(rows, studies, book):
    """位置只定位方文版本。主列以旧表为范围，方后先煮、加减和附列不拼到主列。"""
    forms, by_name = [], defaultdict(list)
    for fid, study in studies.items():
        if not fid.startswith(book) or not fid.endswith((".formulas", ".formulae")):
            continue
        data = study["data"]
        for f in data if book == "SH" else data["forms"]:
            h = f["line"]
            source, after = rows[f.get("listLine", h+1)], rows[f.get("postLine", h+2)]
            drugs = f.get("ingredients", f.get("items"))
            main = [it for it in source["items"] if it["relation"] in ("列药","组成") and it["mode"] == "陈述"]
            require(f.get("title", f.get("name")) in rows[h]["text"] and
                    f["observed"] == len(main) == len(drugs) and
                    all(d["display"] == i["object"] and d["wording"] in source["text"]
                        for d,i in zip(drugs, main)) and after["items"], (fid, h))
            if book == "SH":
                require(f["directions"] == after["text"], h)
            name = main[0]["subject"]
            by_name[name].append(rows[h]["key"])
            forms.append(dict(study=fid, heading=rows[h]["key"], members=[i["id"] for i in main],
                              after=after["key"], conditional=[i["id"] for i in after["items"]
                              if i["conditions"] or i["exceptions"] or i["time"] and not i["time"].startswith("方后第")]))
    require((len(forms), sum(len(f["members"]) for f in forms)) ==
            ((122,602) if book == "SH" else (215,943)), book)
    return dict(forms=forms, same_label={k:v for k,v in by_name.items() if len(v) > 1})


def verify_branches(rows, studies, book):
    """分支表按原组内析取、组间合取核对。序列表另保留中间状态，不从末项倒推。"""
    counts = Counter()
    for fid, study in studies.items():
        if not fid.startswith(book):
            continue
        data = study["data"]
        if book == "JG" and fid.endswith((".branches", ".formulae")):
            records = data["branches"]
        elif book == "SH" and fid.endswith((".conditions", ".afterword", ".sequence")):
            records = data
        else:
            continue
        for rec in records:
            line = rows[rec["line"]]
            require(line["items"] and line["batch"] == fid.split(".")[0], fid)
            if "initial" in rec:
                before, later = rec["initial"], rec["middle"] + rec["extra"]
                require(rec["full"] and not rec["without_link"] and rec["middle"] and rec["terminal"]
                        and rec["omit_initial"] == [False]*len(before) and
                        rec["omit_middle_or_extra"] == [False]*len(later), (fid, line["key"]))
            else:
                if "required_groups" in rec:
                    groups = rec["required_groups"]
                    hit, miss = rec["first_of_each"], rec["omit_each_group"]
                elif "requires" in rec:
                    groups = [[x] for x in rec["requires"]]
                    hit, miss = rec["full"] == [rec["result"]], [bool(x) for x in rec["drop_one"]]
                else:
                    groups = [[x] for x in rec["required"]]
                    hit, miss = rec["self"], [x["triggered"] for x in rec["withdraw"]]
                    require([x["omitted"] for x in rec["withdraw"]] == rec["required"], fid)
                sample = [g[0] for g in groups]
                matches = lambda facts: all(any(x in facts for x in g) for g in groups)
                cuts = [matches(sample[:j] + sample[j+1:]) for j in range(len(sample))]
                require(hit and matches(sample) and cuts == miss and not any(cuts), (fid,line["key"]))
            counts[fid] += 1
    return dict(counts)


def collect(research, book):
    rows = {l["line"]:l for l in research["locations"] if l["key"].startswith(book)}
    studies = {f["id"]:f for s in research["studies"] for f in s["findings"]
               if s["batch"].startswith((book, "X"))}
    batches, readings, pending = defaultdict(Counter), set(), []
    for loc in rows.values():
        readings.update(loc["readings"])
        for n,it in enumerate(loc["items"],1):
            k = it["id"]
            require(k == f"{loc['key']}@{n}" and 0 <= it["start"] < it["end"] <= len(loc["text"])
                    and loc["text"][it["start"]:it["end"]] == it["quote"], k)
            cat = classify(loc,it)
            active = it["mode"] not in HELD
            require(active == (it["test"]["full"] == "本项适用") and
                    not set(it["conditions"]).intersection(it["exceptions"]), k)
            batches[loc["batch"]][cat["kind"]] += 1
            if it["mode"] == "待考":
                require(cat["limit"] and loc["readings"], k)
                pending.append(k)
    cases = [c for c in research["readings"] if c["id"].startswith(book)]
    require(readings == {c["id"] for c in cases} and len(pending) == 3 and len(batches) == 31 and
            sum(sum(counts.values()) for counts in batches.values()) ==
            (5883 if book == "SH" else 6904), book)
    claims = [k for k in studies if k.startswith(book)]
    require(len(claims) == (160 if book == "SH" else 106) and
            all(studies[k]["proofs"] and studies[k]["evidence"] for k in claims), book)
    return rows, studies, dict(cross_line=cross_line(rows),batches={k:dict(v) for k,v in sorted(batches.items())},
        pending=pending, unresolved=[c["id"] for c in cases if c["decision"]=="未决"],
        branches=verify_branches(rows, studies, book), **tables(rows,studies,book))


def ten_dates(research, studies):
    """两书只共用一次观察。枚举两项三值证据，也逐个复原支持和阻断的补全。"""
    rows = {l["line"]:l for l in research["locations"] if l["key"].startswith(("SH","JG"))}
    sh = expect(rows,658,12,"若下後病不除者，明日更服加半錢","宜","更服加半钱",["下后病不除"],time="明日")
    jg = expect(rows,2220,13,"不下者，明日更加半錢","陈述","半钱",["不下"],time="明日")
    labels = studies["X20.measures"]["data"]["主列原词"]
    for n in (657,2219):
        drugs = [i["object"] for i in rows[n]["items"] if i["relation"] in ("列药","组成")]
        require(drugs == labels == ["芫花","甘遂","大戟"], n)
    require(studies["X20.repeat"]["data"] == {"伤寒条件":["下后","病不除"], "金匮条件":["不下"]}, sh)
    readings = [
        [expect(rows,2220,6,"取六合", "异文","六合"),
         expect(rows,2220,5,"取六合","陈述","八合"),
         expect(rows,658,6,"取八合","陈述","八合", time="方后第5步")],
        [expect(rows,2220,10,"一錢七分","异文","一钱七分",["强人"]),
         expect(rows,2220,9,"一錢七分","陈述","一钱匕",["强人"]),
         expect(rows,658,9,"一錢匕","陈述","一钱匕",["强人"])]]
    compare = studies["X20.measures"]["data"]["对照"]
    require(len(compare) == 4 and all(
        r["同伤寒两项"] == (r["校初取量"] and r["校强人量"]) ==
        (r["取量原词"] == "八合" and r["强人量原词"] == "一錢匕") for r in compare), "X20.measures")
    trials = []
    for e,p in product((None,False,True),repeat=2):
        possible = [(x,y) for x,y in product((False,True),repeat=2)
                    if (e is None or e == x) and (p is None or p == y)]
        yes = [item for item,ok in ((sh,e is True and p is True),(jg,e is False)) if ok]
        fits = [[i for i,ok in ((sh,x and y),(jg,not x)) if ok] for x,y in possible]
        require(possible and len(yes)<=1 and set(yes)==set.intersection(*map(set,fits)), (e,p))
        trials.append(dict(evacuated=e,persists=p,certain=yes,possible=sorted(set().union(*fits))))
    return dict(studies=["X20.repeat","X20.measures"], same_observation=[sh,jg],
                cases=["JG12.2220.1","JG12.2220.2"], original_adopted_parallel=readings,
                proofs=[LEAN+"next_day",LEAN+"next_day_exact",LEAN+"next_day_witnesses"],
                trials=trials)


def check(research):
    rows, studies, report = collect(research,"SH")
    permit = expect(rows,205,1,"其氣上衝者，可與桂枝湯","可","桂枝汤",["下后","气上冲"])
    forbid = expect(rows,205,3,"不上衝者，不得與之","禁","桂枝汤",["下后"],["气上冲"])
    allow = expect(rows,831,6,"轉矢氣者","可","攻",["少与小承气汤","转矢气"])
    block = expect(rows,831,9,"若不轉矢氣者","禁","攻",["少与小承气汤"],["转矢气"])
    first = expect(rows,196,14,"一服汗出病差，停後服","宜","停止",["汗出","病差"],time="一服后")
    more = expect(rows,196,16,"不汗，更服","宜","依前法更服",["不汗"],time="初服后")
    faster = expect(rows,196,17,"又不汗","宜","稍促",["初服不汗","又不汗"],time="后服")
    repeats = []
    for a,b,c in product((None,False,True),repeat=3):
        triggered = [k for k,ok in [(first,a and b),(more,a is False),
                      (faster,a is False and c is False)] if ok]
        require(not (first in triggered and more in triggered) and
                (faster not in triggered or more in triggered), triggered)
        repeats.append(dict(initial_sweat=a, improved=b, second_sweat=c, support=triggered))
    require(rows[451]["text"] == rows[1122]["text"] and rows[452]["text"] != rows[1123]["text"]
            and rows[1123]["text"].startswith(rows[452]["text"]), "真武汤")
    front = ["太阳过经十余日","欲吐","胸痛","便溏","腹微满","微烦"]
    tail = ["但欲呕","胸痛","微溏"]
    refusal = expect(rows,562,2,"若不爾者，不可與","禁","调胃承气汤",front,["先极吐下"])
    infer = expect(rows,562,4,"以嘔，故知極吐下也","陈述","以呕知先极吐下",tail)
    offer = expect(rows,562,5,"調胃承氣湯","宜","调胃承气汤",tail)
    report.update(disputed=disputed_counts(rows,studies),binding=audit_bindings(rows,report,math_binding,original_binding),sweating=sweating(research), must=must(rows), ten_dates=ten_dates(research, studies),
        first_dose=dict(study="SH05B.stopOnce", proofs=[LEAN+"repeated", LEAN+"repeat_runs"],
                        trials=repeats),
        separate_directions=dict(lists=[rows[n]["key"] for n in (451,1122)],
                                 post=[rows[n]["key"] for n in (452,1123)],
                                 additions=[i["id"] for i in rows[1123]["items"] if i["conditions"]]),
        permission=dict(studies=["SH05B.after","SH08C.test"], proof=LEAN+"permissions",
                        by_context=[dict(given=g,positive=p,negative=n,unknown=[])
                                    for g,p,n in [("太阳病下后",permit,forbid),("本条小承气汤试后",allow,block)]]),
        history=dict(proof=LEAN+"history_iff", negative=refusal, inference=infer,positive=offer,
                     requires=["同一病史","接受末段由呕推知先极吐下"],
                     models=[dict(front_negative=f, tail=t, prior=[p for p in (False,True)
                             if (not f or not p) and (not t or p)]) for f,t in product((False,True),repeat=2)]))
    return report


def sweating(research):
    """同一次发汗决定下比较两类依据，按 SH.sweating_iff 穷举最小输入。
    这里是证据标签的子集，未给一项不表示否定该症候。"""
    rows = {l["line"]:l for l in research["locations"] if l["key"].startswith(("SH","JG"))}
    inputs = ["脉浮","数","紧","下后","身重","心悸","尺中迟","咽喉干燥","淋家","疮家","衄家","亡血家"]
    rules = []
    for n,pos,phrase,mode,old,needs in [
        (335,2,"若下之，身重心悸者，不可發汗","禁",["浮数","下后","身重","心悸"],[0,1,3,4,5]),
        (337,3,"假令尺中遲者，不可發汗","禁",["浮紧","尺中迟"],[0,2,6]),
        (339,2,"脈浮者，病在表，可發汗","可",["脉浮"],[0]),
        (341,1,"脈浮而數者，可發汗","可",["浮","数"],[0,1]),
        (454,1,"咽喉乾燥者，不可發汗","禁",["咽喉干燥"],[7])]:
        key = expect(rows,n,pos,phrase,mode,"发汗",old)
        rules.append(dict(mode=mode,items=[key],needs=needs))
    require("脈浮數者" in rows[335]["text"] and "脈浮緊者" in rows[337]["text"],"49、50")
    for index,pair in enumerate([[(456,"淋家，不可發汗"),(2332,"淋家不可發汗")],
                                 [(458,"不可發汗"),(1552,"不可發汗")],
                                 [(460,"衄家，不可發汗"),(2538,"衄家不可汗")],
                                 [(462,"亡血家，不可發汗")]],8):
        keys = [expect(rows,n,1,phrase,"禁","发汗") for n,phrase in pair]
        require(all(rows[n]["items"][0]["subject"] == inputs[index] for n,_ in pair),keys)
        rules.append(dict(mode="禁",items=keys,needs=[index]))
    def assignment(given):
        # 直接从条文表取所有支持，不能在另一出处尚在时把同一规则整个删除。
        return [i for i,r in enumerate(rules) if set(r["needs"]) <= given]
    def strict(given):
        active = assignment(given)
        return len({rules[i]["mode"] for i in active}) < 2
    covered, bad, cores = set(), 0, []
    for bits in product((False,True),repeat=len(inputs)):
        given = {j for j,b in enumerate(bits) if b}
        active = assignment(given)
        covered.update(active)
        risk = bits[1] and all(bits[3:6]) or bits[2] and bits[6] or any(bits[7:])
        require(strict(given) == (not (bits[0] and risk)), given)
        if strict(given):
            continue
        bad += 1
        if all(strict(given-{x}) for x in given):
            cores.append(dict(inputs=sorted(given), support=active, released=[
                dict(drop=x,support=assignment(given-{x})) for x in sorted(given)]))
    require(len(covered)==len(rules) and len(cores)==7,"发汗")
    return dict(inputs=inputs, rules=rules,
                reading=["同一人同一次发汗决定","限所列条文，浮数拆为浮和数，浮紧拆为浮和紧",
                         "疮家、淋家、衄家只共用禁令，衄家不可汗在此释为不可发汗",
                         "只在强读要求许可与禁令互斥，不据此断定操作或后果"],
                proofs=[LEAN+"sweating_iff",LEAN+"sweating_counter"],
                independent=2**len(inputs), strict_compatible=2**len(inputs)-bad,
                strict_conflict=bad, minimal_inputs=cores)


NECESSARY = {"SH01.36@4","SH01.36@5","SH01.38@1","SH06A.7@1","SH08B.18@5",
             "SH11B.70@1","SH12A.10@1","SH12A.10@3","SH12A.11@2"}


def must(rows):
    """原文“必”的作用域单独核对，避免因旧模式为推测而丢失强读。"""
    targets = [(58,4,"必欲嘔"),(58,5,"必欲利"),(60,1,"必欲解"),(282,1,"必自下利"),
               (813,5,"不久必大便"),(1147,1,"必數更衣"),(1167,1,"下利必自止"),
               (1167,3,"利必自止"),(1169,2,"後必厥")]
    predictions = []
    for n,pos,quote in targets:
        i = rows[n]["items"][pos-1]
        require(i["mode"]=="推测" and quote in i["quote"],i["id"])
        predictions.append(i["id"])
    # 分项切片跨越两个判断，包括了另句的“必”。
    other = ["SH08B.6@4","SH08B.10@5","SH11A.8@1"]
    require(set(predictions)==NECESSARY and set(predictions+other)=={i["id"] for l in rows.values() for i in l["items"]
                                     if i["mode"]=="推测" and "必" in i["quote"]},"必")
    low = [expect(rows,1147,k,"反少者","宜",obj,["下利","微涩","呕","汗出","更衣反少"])
           for k,obj in [(2,"温其上"),(3,"灸")]]
    trials = []
    for req,real,exclusive in product((False,True),repeat=3):
        models = [[freq,few,few,few] for freq,few in product((False,True),repeat=2)
                  if (few or not req) and (freq or not real) and not (exclusive and freq and few)]
        require(bool(models)==(not (req and real and exclusive)),"325")
        trials.append(dict(require_low=req,actual=real,exclusive=exclusive,
                           model=models[0] if models else None))
    return dict(predictions=predictions, other_clause=other, studies=["SH06A.joint","SH12A.persist"],
                scope="保留必然预期，另查同一时段必然兑现。欲解不直接改为已解。",
                counter=dict(premise="少阴病，下利、脉微涩、呕而汗出",expected="SH11B.70@1",
                             alternative=low, order=["数更衣","反少","温其上","灸"], trials=trials,
                             proof=LEAN+"frequency_iff"))


# 保留古量的原单位。分、钱和钱匕均不跨表折算；方寸匕为器量。
DIGITS = {c:i for i,c in enumerate("零一二三四五六七八九")}
UNITS = {"mass":"斤 两 铢", "capacity":"斗 升 合", "length":"尺 寸",
         "count":"枚 个 茎 片 握 把 挺 具 丸 服 味", "vessel":"盏 钱匕 方寸匕",
         "unconverted":"分 钱"}
UNIT = {u:t for t,names in UNITS.items() for u in names.split()}


def number(s):
    if s.isascii() and s.isdigit():
        return int(s)
    if s in DIGITS:
        return DIGITS[s]
    for unit,mul in [("百",100),("十",10)]:
        if unit in s:
            a,b = s.split(unit,1)
            if a and a not in DIGITS:
                return None
            suffix = number(b) if b else 0
            if suffix is not None and suffix < mul and unit not in b:
                return DIGITS.get(a,1)*mul + suffix
    return None


def measure(text):
    """混合单位保留各分量。等分为同表的比例关系，不补绝对剂量。"""
    if text == "等分":
        return {"op":"equal_parts"}
    if text == "方寸匕":
        text = "一方寸匕"
    terms = []
    while text:
        hit = re.match(r"([零一二三四五六七八九十百半0-9]+)(方寸匕|钱匕|.)(半?)",text)
        if not hit:
            return None
        raw,unit,extra = hit.groups()
        if unit not in UNIT or (raw=="半" and extra):
            return None
        n = 0 if raw == "半" else number(raw)
        if n is None:
            return None
        half = raw=="半" or bool(extra)
        terms.append(dict(dimension=UNIT[unit], unit=unit, numerator=2*n+1 if half else n,
                          denominator=2 if half else 1))
        text = text[hit.end():]
    return dict(op="components",terms=terms) if terms else None


# 仅将同一次主列中本味的数量、修治与本味绑定。异量、异读另存。
MEMBER_ROLE = {"列药":"member","组成":"member","原量":"measure","用量":"measure","校读量":"measure",
               "修治":"preparation","处理":"preparation","炮制":"preparation",
               "规格":"size","选材":"selection","采期":"harvest","加入时点":"step"}


def ingredient(loc,item):
    if item["mode"]!="陈述" or item["relation"] not in MEMBER_ROLE or loc["line"] in (2996,3011,3015):
        return None
    items = loc["items"]
    main = [j for j,x in enumerate(items) if x["mode"]=="陈述" and x["relation"] in ("列药","组成")]
    for rank,start in enumerate(main):
        entry = items[start]
        drug,rx = entry["object"],entry["subject"]
        names = (drug, rx+"中"+drug, rx+"·"+drug)
        span = items[start+1:main[rank+1] if rank+1<len(main) else len(items)]
        group = [entry]+[x for x in span if x["subject"] in names and
                         x["mode"]=="陈述" and x["relation"] in MEMBER_ROLE]
        if item not in group:
            continue
        bind = dict(prescription=rx, material=drug, position=rank+1)
        role = MEMBER_ROLE[item["relation"]]
        out = dict(predicate="ingredient", joint=[x["id"] for x in group], role=role, bind=bind)
        if role == "measure":
            q = measure(item["object"])
            if q:
                bind["quantity"] = q
            else:
                bind["size_expression"] = item["object"]
                out["gap"] = "原量使用形比、范围或不定量，未指定唯一数值"
        elif role != "member":
            bind[role] = item["object"]
        return out
    return None


def temporal(text):
    m = re.fullmatch(r"方后第(\d+)步",text)
    if m:
        return dict(op="sequence", position=int(m[1]), scope="preparation")
    if text in ("初服后","一服后","温进一服后"):
        return dict(op="after",event="服",occurrence=1,scope="course")
    if text in ("初服","每服"):
        return dict(op="at",event="服",occurrence=1 if text=="初服" else "each",scope="course")
    if text == "明日":
        return dict(op="day_gap",days=1,scope="course")
    if text in ("春","夏","秋","冬","春夏","秋冬"):
        return dict(op="season_in",seasons=list(text))
    if text in ("服后","食后","汗后","下后","发汗后","饮后","沐后","洗后","快下利后","得快下后",
                "服小青龙汤后","再煮后","初煮后","上冲后","阳衰后","重吐后","产后"):
        return dict(op="after",event=text[:-1],scope="course")
    if text=="食前":
        return dict(op="before",first="服",second="食",scope="course")
    if text.endswith("日") and len(text)==3 and text[0] in DIGITS and text[1] in DIGITS:
        a,b = map(DIGITS.get,text[:2])
        if b == a+1:
            return dict(op="day_in",days=[a,b])
    if text.endswith(("日","月")):
        n = number(text[:-1])
        if n:
            return dict(op="day_number" if text.endswith("日") else "month_number",value=n)
    return None


OR_SEGMENTS = {
    "反以冷水潠或灌":["反以冷水潠","反以冷水灌"],
    "伤寒汗或吐或下":["伤寒汗","伤寒吐","伤寒下"],
    "吐或下后":["吐后","下后"],
    "血从口鼻或血从目出":["血从口鼻出","血从目出"],
    "疫死牛肉致洞下或坚积":["疫死牛肉致洞下","疫死牛肉致坚积"],
    "与雄鸡或雉或白犬肉和食":["与雄鸡和食","与雉和食","与白犬肉和食"],
}
FORM_OPS = {"题名":"prescription_heading","分服":"divide_doses","剂型":"dosage_form",
            "丸大":"pellet_size","丸形":"pellet_shape","调护":"aftercare","将息":"aftercare",
            "加量":"increase_dose","增量":"increase_dose","炮制":"processing",
            "用液":"liquid_input","另煎":"decoct_separately","煮取":"decoction_yield",
            "煎时另入":"add_during_decoction","另入":"add_material","日间":"daytime_dose",
            "夜间":"nighttime_dose","配比":"proportion","再取量":"second_yield",
            "服程":"dose_course","服用限度":"dose_limit","再煮":"decoct_again",
            "去药":"remove_material","减味":"remove_material","加药":"add_material",
            "加味":"add_material","先煮":"boil_first","后入":"add_later","纳入":"add_during_preparation",
            "加入":"add_during_preparation","底方":"base_prescription","服量":"dose","每服":"dose",
            "煎取量":"yield_volume","煎取":"yield_volume","煮取量":"yield_volume","用水":"water_input",
            "用水量":"water_input","列味数":"ingredient_count","明列味数":"ingredient_count",
            "列数":"ingredient_count","服次":"dose_frequency","频次":"dose_frequency","每日":"dose_frequency",
            "续服":"repeat_dose","停服":"stop_dosing","制法":"preparation","服法":"administration",
            "停服条件":"stop_condition","后续条件":"repeat_condition","加味条件":"addition_condition",
            "修治":"processing","方名":"prescription_name"}
CLINICAL = {"命名":"named_as","称为":"called","名为":"called","或见":"possible_sign",
            "兼候":"additional_sign","外证":"exterior_sign","外候":"external_sign",
            "反见":"contrary_finding","所示":"indicates","变化":"change",
            "转属":"transition_to","继见":"subsequent_sign","所致":"caused_by",
            "伤及":"injures","病位":"disease_site","位于":"located_at","输注":"flows_to",
            "原因":"reason","归因":"attributed_to","所因":"etiology","功效":"effect",
            "分型":"subtype","包括":"includes","列举":"listed_member","判为":"judged_as",
            "刺处":"needling_site","反应":"response","所伤":"injured_by","起于":"origin",
            "所列治法":"listed_treatment","作用":"action","评价":"appraisal","提纲":"definition",
            "发病日":"onset_day","欲解时":"resolution_window","食用限制":"eating_restriction",
            "合食":"eat_together","食":"eat","行为":"action","兼治":"also_indicated",
            "表现":"observed_sign","兼症":"concurrent_sign","脉象":"pulse","归属":"classification",
            "转归":"outcome","后果":"consequence","结果":"result","预期":"expectation",
            "预见":"forecast","病因":"cause","病机":"mechanism","主治":"indication","转变":"transition",
            "所用方":"prescribed","处置":"intervention","所指":"denotes","禁忌":"contraindication",
            "治法":"treatment","判断":"assessment","诊为":"diagnosis","预后":"prognosis",
            "提示":"suggests","必见":"required_sign","目的":"purpose","部位":"site"}


# 同一切片常含多句。只给“必”所及的对象加力度，不把同段处方、问语、理由一同升级。
# 数字仅定位到合编底本。直接命中的同词亦须含相应原字。
NECESSARY_OBJECTS = {
    42:"自愈",43:"能食 大汗出",50:"便硬",54:"身青 身赤",55:"水得寒气相搏 衄",56:"身痒",
    57:"内栗 发热 头痛 项强 颈挛 腰痛 胫酸",58:"欲呕 欲利",60:"欲解",66:"中必有奸",
    88:"股内汗出",95:"瘾疹",104:"肤疏",123:"暴疹",124:"飧泄 疟 咳嗽 温病",127:"死",132:"难治",
    133:"死",136:"果速",181:"鼻息鼾",196:"病不除",213:"吐脓血",230:"身痒",237:"解",
    282:"自下利",329:"衄",349:"衄",353:"自愈",355:"自愈",357:"振寒",420:"两耳聋无闻 喘",
    422:"吐下不止 反复颠倒",456:"便血",460:"额上陷",464:"恍惚 心乱",467:"吐蛔",477:"振栗 汗出而解",
    486:"痛下",488:"下重",497:"蒸蒸而振",525:"腹满",527:"谵语 足心热",531:"惊狂",536:"渴 谵语",
    538:"躁 清血",540:"咽燥",542:"腰以下重而痹 烦",544:"奔豚",554:"惊",576:"心下悸 里急",597:"发黄",
    613:"心下结 结胸",615:"结胸 咽痛 两胁拘急 欲呕 下血",624:"吐 利",630:"血结",632:"自愈",644:"有表",
    646:"蒸蒸而振",759:"难治",789:"初硬后溏",795:"哕",797:"小便难",801:"头痛",803:"咽痛",805:"发黄",
    807:"发黄",809:"潮热 盗汗",811:"衄",813:"便硬 大便不久出",819:"小便不利",823:"身重",
    831:"溏 胀满 不能食 便复硬而少",839:"便硬",843:"胃中燥屎五六枚",847:"语言乱",855:"怵惕",
    895:"发黄",900:"蓄血 色黑",902:"溏",917:"便硬",934:"溏",944:"下利",948:"协热便脓血",
    959:"身黄",990:"胸下结硬",1000:"下利自止",1020:"小便难",1026:"自愈",1038:"便血",1040:"动血",
    1139:"心下痛",1147:"数更衣",1161:"利自止",1163:"愈 发痈脓",1165:"死",
    1167:"下利自止 利自止 便脓血",1169:"发热 厥 口伤烂赤",1180:"便血",1184:"便脓血",
    1220:"下利",1240:"清脓血",1242:"胀满",1246:"郁冒汗出而解 微厥",1248:"清脓血",
    1289:"利 硬",1352:"咽干",1360:"亡阳",1397:"下如污泥而死",1398:"烦",1403:"清谷 腹满",
    1406:"呕 下重 便脓血 脉厥 便血",1420:"心下硬",
    1497:"能活人者必为仲景之书",1521:"短气而极",1536:"发热",1550:"拘急",1572:"牙紧甚",
    1873:"必遗尿 必眩",1952:"必发奔豚",2016:"便难 两胠疼痛",2030:"风冷 气必冲",2089:"心下坚",
    2162:"痔",2188:"伏饮",2190:"暴喘满",2279:"苦冒",2293:"呕",2298:"厥",2330:"大便必坚",
    2332:"必便血",2359:"必致痈脓",2437:"身必甲错 必生恶疮",2438:"身瞤 腰以上必汗出",2460:"必黄",
    2466:"小便必难",2468:"小便必不利",2484:"必呕",2491:"大便必黑",2518:"必哕",2520:"小柴胡汤",
    2538:"额上陷",2540:"必吐血",2544:"必致吐血",2683:"必圊脓血",2689:"必圊脓血",
    2691:"必胀满",2693:"必郁冒 必微热",2865:"必冒 必大汗出",2911:"血必结",2913:"必自愈",
    3034:"必可治",3094:"必作寸白虫",3220:"手足必肿",
}
# 并列中的后项可能承接前一“必”。未裁定的范围保留在原语气，不自行消掉强读。
SCOPE_OPEN = {
    50:"气噫而除",54:"腋下温 心下热",88:"阴下湿",357:"脉微细",422:"心中懊憹",
    460:"脉急紧 直视不能眴 不得眠",464:"小便后阴疼",497:"复发热 汗出而解",540:"吐血",
    644:"有里",646:"发热汗出而解",823:"短气 腹满 喘",855:"烦躁 不得眠",1352:"小便不利 心饥烦",
    1398:"利不止",1406:"声嘤 咽喉塞",1873:"小便数 多涎唾",2030:"谷气不行",
    2538:"脉紧急 直视不能眴 不得眠",
}


def clinical_guard(loc,item,out):
    leaves = []
    for term in item["conditions"]:
        if "或" in term[1:] and not term.startswith("或"):
            if term in ("心烦喜呕或所列变证","入人耳或六畜等"):
                out["gap"]="或支省略或回指，尚未确定完整分配范围"
                leaves.append(term)
            else:
                leaves.append(["or",*OR_SEGMENTS.get(term,term.split("或"))])
        elif term == "下后病不除" and loc["line"]==658:
            leaves.extend(["下后","病不除"])
        else:
            leaves.append(term)
    if leaves != item["conditions"]:
        out["guard"] = leaves[0] if len(leaves)==1 else ["and",*leaves]
        out["basis"] = "仅拆本条明列的或支或下后病不除的两项前提"


def adjust(item):
    """分别记录添加量与合前总量。倍加、条件下去味不改写主列。"""
    rel,obj = item["relation"],item["object"]
    bind = {}
    change = {"加药":"add","加味":"add","去药":"remove","减味":"remove",
              "增量":"increase","加量":"increase","加至":"increase","合方":"combine"}[rel]
    bind["operation"]=change
    if change=="increase":
        # 同写加字，“足前”和“合前”表示完成后总量。
        target = rel=="加至" or bool(re.search("足前|合前|至|滿",item["quote"]))
        bind["quantity_role"]="target" if target else "increment"
        obj = obj.replace("足前","").replace("合前","").replace("渐至","").replace("至","")
        if obj in ("少加","稍加","稍增"):
            bind["extent"]="slight"
            return bind
        if obj in ("三四丸","七八丸"):
            bind["quantity"]=dict(op="one_of",choices=[measure(k+"丸") for k in obj[:2]])
            return bind
        if measure(obj):
            bind["quantity"]=measure(obj)
            return bind
    if obj.startswith("倍"):
        bind.update(operation="multiply",factor=2,material=obj[1:])
        return bind
    if obj == "龙骨等":
        bind.update(material="龙骨",exhaustive=False)
        return bind
    if obj in ("荛花如一鸡子","大黄如博棋子大五六枚"):
        material,size = obj.split("如",1)
        bind.update(material=material,size_comparison=size.removesuffix("五六枚"))
        if size.endswith("五六枚"):
            bind["quantity"]=dict(op="one_of",choices=[measure(z+"枚") for z in "五六"])
        return bind
    matched = re.fullmatch(r"(.+?)([半一二三四五六七八九十百]+[斤两铢分升合枚个茎]半?)",obj)
    material = matched[1] if matched else obj
    if matched:
        bind["quantity"] = measure(matched[2])
    if material in ("炮附子","洗半夏","大半夏"):
        bind["size" if material=="大半夏" else "preparation"]=material[0]
        material=material[1:]
    if change=="combine":
        bind["component"]=material
    else:
        bind["material"]=material
    return bind


# 明示的设例、所引命题、分项或同句前提。保持询问语气，不以师答倒填问中内容。
QUESTION_CONTEXT={
    "SH01.3@1":dict(classes=["阴","阳"]),
    "SH01.4@1":dict(classes=["阳结","阴结"]),
    "SH01.5@1":dict(sequence=["洒淅恶寒","发热"]),
    "SH01.17@1":dict(sequence=["战","汗出","解"]),
    "SH01.19@1":dict(present=["汗出","解"],absent=["战"]),
    "SH01.20@1":dict(present=["解"],absent=["战","汗出"]),
    "SH01.21@1":dict(day=3,present=["伤寒","脉浮数而微","身凉和"]),
    "SH02.4@4":dict(rank_methods=[["上工","望"],["中工","问"],["下工","脉"]]),
    "SH02.12@1":dict(quoted_weights=[3,6],unit="菽"),
    "SH02.14@1":dict(classes=["纵","横","逆","顺"]),
    "SH02.20@1":dict(month=2,pulse="毛浮脉",prediction="死",season="秋"),
    "SH02.24@1":dict(feature="翕奄沉",proposed_name="滑"),
    "SH02.48@1":dict(classes=["乘府","乘藏"]),
    "SH03.20@5":dict(rhetorical=True,actions=[["神丹","误发"],["甘遂","妄攻"]]),
    "SH07A.3@1":dict(classes=["结胸","脏结"]),
    "SH08A.3@1":dict(classes=["太阳阳明","正阳阳明","少阳阳明"]),
    "SH08A.7@1":dict(day=1,present=["恶寒"],absent=["发热"]),
    "SH08A.8@1":dict(sequence=["恶寒","自罢"]),
    "SH13.4@1":dict(present=["发热","头痛","身疼","恶寒","吐利"]),
    "JG01A.2@1":dict(actor="上工",action="治未病"),
    "JG01B.15@1":dict(urgency=True,action="救里"),
    "JG01B.15@2":dict(urgency=True,action="救表"),
    "JG02A.20@1":dict(scope="本条",topic="痉"),
    "JG04.3@3":dict(start_day=1,expected_days=[15,"月尽"],absent=["月尽已解"]),
    "JG07.2@2":dict(present=["热在上焦","咳"],proposed_name="肺痿"),
    "JG07.3@1":dict(present=["寸口脉数","咳","口中浊唾涎沫"]),
    "JG07.5@1":dict(present=["咳逆"],proposed_name="肺痈"),
    "JG07.5@2":dict(present=["咳逆"],expected="有脓血",conditional=["吐之","死"]),
    "JG11.28@1":dict(present=["上焦竭","善噫"]),
    "JG11.30@1":dict(classes=["积","聚","䅽气"]),
    "JG12A.2@1":dict(class_count=4,topic="饮"),
    "JG12A.3@1":dict(class_count=4,operator="distinguish"),
    "JG14A.17@1":dict(after="下利",present=["渴饮水","小便不利","腹满因肿"]),
    "JG14B.3@1":dict(classes=["血分","水分"]),
    "JG14B.26@9":dict(present=["身体肿","发热","汗出","渴","状如风水","汗沾衣","色正黄如柏汁","脉沉"],
                        variant=["身体肿","身体重"]),
    "JG14B.35@11":dict(prior="趺阳脉微而迟",next="手足逆冷",topic="寒气不足"),
    "JG17A.5@3":dict(present=["脉数","反吐"],expected="消谷引食"),
    "JG18.12@2":dict(present=["寸口浮微而涩"],expected="亡血",absent=["汗出"]),
    "JG19.13@1":dict(present=["腹痛","有虫"]),
    "JG21.2@4":dict(after="新产",classes=["痉","郁冒","大便难"]),
    "JG22.18@8":dict(age_approx=50,duration="数十日",present=["下利不止","暮发热","少腹里急","腹满","手掌烦热","唇口干燥"]),
    "JG22.48@4":dict(present=["饮食如故","烦热","不得卧","倚息"]),
    "JG24.2@3":dict(rhetorical=True,exceptions=["服药炼液"],action="不饮食"),
    "JG24.2@4":dict(reported=["时人不闲调摄","疾疢竞起"],advice="须知切忌"),
    "JG24.53@2":dict(conditional=["啖蛇牛肉","杀人"],target="牛啖蛇"),
}
for _key in ("SH04.12@3","JG02B.5@5"):
    QUESTION_CONTEXT[_key]=dict(present=["风湿相搏"],after="发汗",absent=["病愈"])
for _n,_term in enumerate(("未至而至","至而不至","至而不去","至而太过"),1):
    QUESTION_CONTEXT[f"JG01B.8@{_n}"]=dict(topic="四时",case=_term)
for _n,_term in enumerate((["寸脉","沉大而滑"],["沉","实"],["滑","气"],["实","气","相搏"],
                             ["血气入脏","即死"],["血气入腑","即愈"]),1):
    QUESTION_CONTEXT[f"JG01B.11@{_n}"]=dict(topic="卒厥",quoted=_term)
for _n,_term in enumerate((["入脏","即死"],["入腑","即愈"]),1):
    QUESTION_CONTEXT[f"JG01B.12@{_n}"]=dict(topic="脉脱",quoted=_term)


def math_binding(loc,item):
    """临床变量限定在同人、同病程；方文的位次是列药顺序，不充当病程时标。"""
    member = ingredient(loc,item)
    if member:
        attribute(loc,item,member)
        return member
    n,rel,obj,sub = loc["line"],item["relation"],item["object"],item["subject"]
    out,bind = {},{}
    if item["time"]:
        t = temporal(item["time"])
        if t:
            out["time"] = t
    clinical_guard(loc,item,out)
    if item["layer"] == "方文" and rel in FORM_OPS:
        out["predicate"] = FORM_OPS[rel]
        bind["prescription"] = sub
        if rel in ("每日","频次","服次"):
            times = number(obj.removeprefix("日").removesuffix("服").replace("再","二"))
            if times and (rel=="每日" or obj.startswith("日")):
                bind["per_day"] = times
        if rel in ("停服条件","后续条件","加味条件"):
            out["role"] = "premise"
    if rel in ("加药","加味","去药","减味","增量","加量","加至","合方"):
        bind.update(adjust(item))
    if rel in ("原量","用量","服量","服次","每服","用水量","用水","煎取","取量","初取",
               "煎取量","煮取量","煎减量","加量","增量","减量","每剂","煮取","温服","每抄","煎减","用蜜","再取量","用液"):
        q = measure(obj)
        if q:
            bind["quantity"]=q
    if rel in ("列数","明列味数","列味数","卷数","方数","证数"):
        count = number(obj.rstrip("味物卷方证"))
        if count is not None:
            out["quantifier"]="count"
            bind["cardinality"]=count
    if rel=="分服" or rel=="服法" and "分" in obj:
        portions = re.fullmatch("分温?([一二三四五六七八九十再]+)服",obj)
        if portions:
            bind["portions"]=number(portions[1].replace("再","二"))
    if item["mode"]=="设问":
        bind.update(target_subject=sub,target=obj)
    if rel=="或见":
        out["strength"]="possible"
    if rel=="发病日" and temporal(obj):
        bind["onset"]=temporal(obj)
    if rel=="欲解时":
        cycle="子丑寅卯辰巳午未申酉戌亥"
        if len(obj)>=3 and obj[1]=="至" and obj[0] in cycle and obj[2] in cycle:
            bind.update(cycle=12,start=cycle.index(obj[0]),finish=cycle.index(obj[2]),
                        end_qualifier=obj[3:])
    if rel in ("合食","食用限制"):
        if rel=="合食":
            bind["foods"]=[sub,obj]
        else:
            bind["food"]=sub
    if rel.endswith(("所指","所示")) and rel[0] in "浮数紧微弱濡弦涩大滑芤伏沉动迟缓" and len(rel)==3:
        bind.update(context=sub,feature=rel[0],interpretation=obj)
        out["predicate"]="pulse_indication"
    if rel in ("底方","加药","去药","增量","合方","沿用","方文回指"):
        base = [x for x in loc["items"] if x["subject"]==sub and x["relation"]=="底方"
                and x["mode"] not in HELD]
        if len(base)==1:
            bind["base_prescription"]=base[0]["object"]
        if rel in ("沿用","方文回指"):
            bind["reference"]=obj
    if rel in CLINICAL and "predicate" not in out:
        out["predicate"] = CLINICAL[rel]
    if item["layer"]=="正文" and sub in ("本条病者","病者","病人","本证","本例"):
        bind["subject_variable"] = "episode" if sub=="本证" else "patient"
    if rel in FORECAST:
        out["strength"] = "forecast" if rel=="预见" else "expected"
    if rel in ("目的","治疗目的"):
        out["strength"]="purpose"
    if rel=="必见":
        out["strength"]="necessary"
    if item["mode"]=="设例":
        out["quantifier"]="instance"
    if n in (456,458,460,462,1552,2332,2538) and obj=="发汗" and item["mode"]=="禁":
        out.update(predicate="intervention",basis="限同一主体、同一处置的禁令。衄家不可汗在此读为不可发汗")
        bind.update(action="发汗",patient_class=sub)
    if "必" in item["quote"]:
        if obj in NECESSARY_OBJECTS.get(n,"").split():
            if item["id"] in NECESSARY or rel in FORECAST:
                bind["forecast_strength"]="necessary"
                out.update(strength="expected",basis="保留必字对预期的约束，是否必然兑现另立前提")
            else:
                out["strength"]="necessary"
        elif obj in SCOPE_OPEN.get(n,"").split():
            out["gap"]="并列后项是否同受前项必字统摄未定，保留同强度与各自表述两读"
        elif rel=="必要" and item["mode"]=="否定":
            bind["negated_modality"]="necessity"
        elif n==175:
            bind["required_sign"]="恶寒"
    if n == 196 and rel=="间隔":
        out.update(guard=["and","初服不汗","又不汗"],
                   time=dict(op="before",first="初服不汗",second="又不汗",scope="course"))
        bind["dose_observations"]=[1,2]
    if n in (205,831) and item["exceptions"]:
        bind["explicit_negative"] = item["exceptions"]
    if n == 658 and rel == "续服":
        bind.update(add=measure("半钱"),action="repeat",after="下")
    key=item["id"]
    if n==934 and key.endswith(("@1","@2","@3","@4")):
        days=[4,5] if key.endswith(("@1","@2")) else [6]
        out.update(time=dict(op="day_in",days=days,anchor="illness_onset",prior_days=[2,3]),
                   basis="第251条二三日见脉证，四五日微和与六日与一升分开。")
        bind["prescription"]="小承气汤"
    if n==934 and key.endswith(("@3","@4")):
        out.update(joint=["SH08E.25@3","SH08E.25@4"],role="result" if rel=="所用方" else "measure")
    if n==765 and key.endswith(("@4","@5","@6","@7")):
        out.update(joint=["SH08A.3@"+str(k) for k in range(4,8)],
                   role="history" if rel=="既往" else "observation",
                   basis="SH.765.1 少阳阳明释句中两个已行处置并取，未规定二者先后。")
        bind.update(prior_interventions=["发汗","利小便"],joint_observations=["胃中燥烦实","大便难"])
    if n==196 and key.endswith(("@14","@15","@16","@17","@18")):
        bind.update(prior_dose=2 if key.endswith(("@17","@18")) else 1)
    if n==196 and key.endswith(("@17","@18")):
        out.update(time=dict(op="before",first="初服不汗",second="又不汗",scope="course"),
                   time_role="guard",basis="第12条又不汗承初服不汗，而后缩短间隔、定服次。")
    if n==617 and key.endswith("@3"):
        out.update(time=dict(op="after",event="服文蛤散",scope="course"),time_role="guard")
    if n in (153,154,155) and obj.endswith("痓"):
        bind.update(source_name=obj,local_interpretation=obj.replace("痓","痉"))
        out["basis"]="SH.153.1 限此痉挛语境，原字痓保留。"
    if n==823 and key.endswith("@10"):
        bind.update(prescription="大承气汤",purpose="攻里")
    if n==1059:
        bind.update(excluded_domain="里证",examples=["吐","利","厥逆"])
    if n==1159:
        out["quantifier"]="forall"
    if rel=="必要" and item["mode"]=="否定":
        bind.update(negated_modality="necessary")
    if n in (1161,1167):
        need = {"SH12A.7@1":["利"], "SH12A.7@2":["利","复厥"],"SH12A.10@1":[],
                "SH12A.10@2":["反汗出","咽痛"],"SH12A.10@3":["无汗"],
                "SH12A.10@4":["无汗","利不止"],"SH12A.10@5":["便脓血"]}[key]
        out.update(conditions=["厥","发热",*need],subject="伤寒",
                   time=dict(op="before",first="厥",second="发热",scope="episode"),time_role="guard",
                   basis="第331、334条限本条先厥后发热。见厥复利还需复厥，便脓血后判断喉痹的否定另存。")
        if key=="SH12A.7@2":
            bind.update(relapse_event="厥",after="发热")
    if key=="SH12A.11@2":
        out.update(time=dict(op="after",event="先发热",scope="episode"),time_role="result",
                   basis="第335条前热后厥，后厥是所预期的结果。")
    if key=="SH01.23@5":
        out.update(time=dict(op="day_gap",days=1,scope="course"),time_role="result",
                   basis="若汗自出，明日是预期解时。")
    if key=="SH07A.33@7":
        out.update(time=dict(op="persists",event="谵语",duration=5,unit="day",scope="course"),
                   time_role="guard",basis="第142条五日谵语不止，须逐日未止，不以第五日单次观察替代。")
    if key=="JG14B.29@9":
        out.update(time=dict(op="day_in",days=[6,7],anchor="treatment_start"),time_role="result",
                   basis="限定服至六七日乃解的预期，不据原句改为得病日。")
    if key=="JG10.44@10":
        out.update(time=dict(op="day_gap",days=0,scope="course"),time_role="guard",
                   basis="不可一日再服只限制同日，另句不差明日更服不删。")
    if key=="JG10.31@10":
        out.update(time=dict(op="duration",unit="day",value=1,scope="course"),
                   time_role="result",basis="一日食糜限定所述将息的时长，不作服药日期。")
    if key in ("JG03.49@4","JG03.53@4"):
        out.update(strength="possible",basis="五日可治指可治性，七日不可治不作治疗的禁止令。")
    for prefix in ("得病","产后","伤寒","病"):
        if item["time"].startswith(prefix):
            value=temporal(item["time"][len(prefix):])
            if value and value["op"] in ("day_number","day_in"):
                value["anchor"]="delivery" if prefix=="产后" else "illness_onset"
                out["time"]=value
            break
    if key in ("SH06D.43@3","SH17.10@2"):
        event="下血" if key=="SH06D.43@3" else "吐法"
        evidence="下血" if event=="下血" else "已行吐法"
        out.update(conditions=[*item["conditions"],evidence],
                   time=dict(op="after",event=event,scope="episode"),time_role="history",
                   basis="下血乃愈须同次已见下血。" if event=="下血" else
                         "吐之利则止须已施吐法，不把可吐当作已吐，也不以自呕代替。")
    if key in ("SH08E.29@1","SH08E.29@2"):
        require(item["conditions"]==["腹满不减或减不足言"],key)
        out.update(guard=["and","腹满",["or","不减","减不足言"]],
                   basis="第255条两支都在说腹满的程度，与金匮第10.13条同文；减不足言不能脱离腹满。")
    if key=="SH12A.19@1":
        require(loc["items"][1]["conditions"]==["手足厥冷","自言不结胸","小腹满","按痛"],key)
        out.update(quantifier="instance",conditions=["手足厥冷","自言不结胸"])
        bind.update(speaker="病人",reported="自言不结胸",diagnostic_assertion=False)
    if key in ("SH12A.18@6","SH12A.18@7"):
        bind.update(observation_bearers={"色白":"小便"})
    if key=="SH08B.21@2":
        bind.update(observation_bearers={"色黄":"人身"})
        out["basis"]="面色赤与发热色黄相承。色黄指人身所见，原句未专指面或小便；是否攻后另存传本读法。"
    if key in ("SH05A.8@1","SH05A.8@2"):
        bind.update(assessment_stage="onset")
        out["basis"]="发于阳或阴辨所起。初病取证与据现症推原的两读另列，不从复诊日数倒推初诊事实。"
    if n==1405 and rel=="甚则":
        require(obj in ("翕翕汗出","喉中痛"),key)
        out.update(conditions=["恶寒甚"],relation="表现",predicate="observed_sign",
                   basis="玉函与成注均以甚者承恶寒。脉厥还须恶寒甚才及汗出、喉痛。")
        bind.update(severity="甚",feature=obj,qualified="恶寒")
    if n==42 and key.endswith(("@4","@5","@6")):
        # 复用问答前半的析取。此处汗出指得解时所见，不能用既往发汗代替。
        require(item["conditions"]==["脉自微","阴阳自和"],key)
        out.update(guard=["and","脉自微",["or","曾发汗","曾吐","曾下","曾亡血"],"内无津液","阴阳自和"],
                   basis="不战不汗而解的答句承前四种既往经历之一与内无津液。玉函及医宗金鉴俱有此文。")
        bind.update(history_sources=["SH01.20@2","SH01.20@3"],observation_window="resolution")
    if key=="SH08D.3@1":
        require(item["exceptions"]==["汗出多而渴"],key)
        bind.update(exception_policy="exclude",exception_guard=["and","汗出多","渴"])
        out["basis"]="SH.859.1 第223条沿用旧读与第224条对读。排除项为同次汗出多且渴，非二者分别为禁。"
    if n in (303,333,422,469) and rel=="评价" and obj=="逆":
        bind.update(appraisal_target={303:"误服大青龙汤",333:"表未解而下",422:"汗后水药不得入口",469:"汗下先后"}[n])
    if n==303 and key.endswith(("@3","@4","@5")):
        require("已服" in item["conditions"],key)
        out.update(conditions=["已服大青龙汤" if x=="已服" else x for x in item["conditions"]],
                   basis="第38条服之则厥逆、筋惕肉瞤及逆的评价承本方，不能代入其他已服药。")
    if n==704 and key.endswith("@2"):
        # “表未解也。不可攻痞”与“表解乃可攻痞”在同一次观察中取相反值。
        out.update(exceptions=["表解"],time=dict(op="phase",phase="表未解",scope="course",state="表解",positive=False),
                   time_role="guard",
                   basis="第164条初诊明言表未解，须有该项否定，不以未记代替。表解后的许可另属后续观察。")
        bind.update(stage="before_exterior_relief",state="表解",state_value=False)
    if n==704 and key.endswith(("@4","@6")):
        bind.update(stage="after_exterior_relief",state="表解",state_value=True)
    if n==831 and key.split("@")[1] in ("5","6","7","8","9","10","11","15"):
        bind.update(observation_window="after_trial",trial="小承气汤",sign="转矢气")
        out.update(time=dict(op="after",event="试小承气汤",scope="episode"),time_role="guard",
                   basis="第209条汤入腹中后观察。转矢气和明确不转矢气在同一次试服上判断。")
    if key=="SH08C.16@3":
        out.update(conditions=[*item["conditions"],"过经"],
                   basis="第217条须下者，过经乃可下之。过经也是许可条件，不只限于末句方治。")
    if n==841 and key.endswith(("@2","@3")):
        bind.update(prescription="承气汤",prior_amount=measure("一升"),action="repeat_dose")
        out.update(predicate="repeat_dose",relation="续服",object="承气汤",
                   time=dict(op="after",event="已服一升",scope="episode"),time_role="guard",
                   basis="第214条腹中转气可续服一升，不转气则勿更与。先前服量和复服动作分别表示。")
        if key.endswith("@2"):
            bind["next_amount"]=measure("一升")
        else:
            out.update(conditions=item["conditions"][:-1],exceptions=["转气"])
    if n==841 and key.endswith(("@4","@5","@6")):
        out.update(time=dict(op="day_gap",days=1,anchor="prior_dose"),time_role="guard",
                   basis="第214条明日另观察大便及脉象，禁再与不倒推首服禁止。")
    if key=="SH08E.25@8":
        out.update(conditions=[*item["conditions"],"已攻"],time=dict(op="after",event="攻",scope="episode"),
                   time_role="history",basis="第251条攻之必溏承未定成硬，后果还须攻之已行。")
    if n in (1261,2697):
        # 第372条与第17.36条原文完全同句。先后为所述次序，先行不自动等于已行。
        j=int(key.split("@")[1])
        later=j in (2,4)
        out.update(subject="本条病者",conditions=["下利","腹胀满","身体疼痛"]+(["已温里"] if later else []),
                   time=dict(op="after",event="温里",scope="course") if later else
                        dict(op="priority",action="温里"),
                   time_role="guard" if later else "result",
                   basis="下利腹胀满且身体疼痛。先温其里，乃攻其表，后段桂枝汤随攻表，不把利止里和补成明文。")
        if j>=3:
            out.update(predicate="prescribed",relation="所用方")
            bind.update(prescription=obj,indication="攻表" if later else "温里")
        else:
            out.update(predicate="treatment",relation="治法")
        bind.update(order=["温里","攻表"],stage=2 if later else 1)
    temporal_role(item,out)
    if bind:
        out["bind"]=bind
    extra_roles(loc,item,out)
    if item["id"] in QUESTION_CONTEXT:
        require(item["mode"] in ("设问","语境"),item["id"])
        out.setdefault("bind",{}).update(substantive_context=True,asserted=False,
            attributed_to=item["speaker"],context=QUESTION_CONTEXT[item["id"]])
    if item["id"].startswith("SH"):
        special_arguments(loc,item,out)
    attribute(loc,item,out)
    from .sh_scope import bind as bind_scope
    out=bind_scope(loc,item,out)
    if key=="SH12A.19@1":
        out["basis"]="病人自言不结胸为本例已有证据，不能从手足厥冷单独推出患者说过这句话，也不作诊者明否。"
    if key in ("SH12A.18@6","SH12A.18@7"):
        out["basis"]+=" 色白承数日小便利，指小便颜色。"
    if key=="SH11B.56@11":
        # 病例前件由 bind_scope 归并完毕后再展开，利止在前段下利之后。
        common=out["conditions"][:-1]
        require(out["conditions"][-1]=="腹痛或干呕或咽痛或利止脉不出" and "下利清谷" in common,key)
        out.update(guard=["and",*common,["or","腹痛","干呕","咽痛",["and","利止","脉不出"]]],
                   basis="沿旧表前段及面赤，末支据方后利止、脉不出并取。利止回看前段下利清谷，非同刻又利又止。")
        out.setdefault("bind",{})["conditional_order"]=dict(if_present="利止",first="下利清谷",second="利止")
    return out


def audit_bindings(rows, report, binder, raw):
    """独立按分书旧表检查合成参数，不把一项参数当一条规则。"""
    info, changes, times = {},{},Counter()
    for loc in rows.values():
        for item in loc["items"]:
            binding = binder(loc,item)
            k = item["id"]
            require(k not in info, k)
            info[k] = binding
            if item["time"] or binding.get("time"):
                require(binding.get("time_role") in ("result","history","guard"),k)
                times[binding["time_role"]]+=1
            delta=raw(loc,item)
            if delta:
                require(delta.get("basis") and loc["readings"],k)
                if delta.get("predicate")=="textual_reading":
                    args=delta["bind"]
                    require(args["unresolved_slots"] and all(name in args and args[name] is None
                            for name in args["unresolved_slots"]),k)
                changes[k]=[field for field in delta if field!="basis"]
            if "conditions" in binding or "guard" in binding:
                require("basis" in binding or binding.get("guard")==["and",*item["conditions"]],k)
            if "joint" in binding:
                require(k in binding["joint"] and binding.get("role"),k)
    for k,v in info.items():
        if "joint" in v:
            require(all(info[j].get("joint")==v["joint"] for j in v["joint"]),k)
    members = set()
    for form in report["forms"]:
        for rank,k in enumerate(form["members"],1):
            bind = info[k]["bind"]
            require(info[k]["role"]=="member" and bind["position"]==rank and k not in members,k)
            for j in info[k]["joint"]:
                child = info[j]["bind"]
                require(all(child[t]==bind[t] for t in ("material","position","prescription")),j)
            members.add(k)
    require(members == {k for k,v in info.items() if v.get("role")=="member"},"列药")
    for n,row in rows.items():
        explicit = set(NECESSARY_OBJECTS.get(n,"").split())
        for it in row["items"]:
            if "必" in it["quote"] and it["object"] in explicit:
                v = info[it["id"]]
                require(v.get("strength")=="necessary" or
                        v.get("bind",{}).get("forecast_strength")=="necessary",it["id"])
                explicit.discard(it["object"])
        require(not explicit,n)
    if 617 in rows:
        require("（用前第六方）" in rows[617]["text"] and
                raw(rows[617],rows[617]["items"][5])["bind"]["ordinal"]==6,"前第六方")
        require(info["SH05B.43@12"]["bind"]["prior"]==["越婢汤","桂枝汤"] and
                info["SH05B.43@12"]["bind"]["current"]==["桂枝二分","越婢汤一分"],"合方分层")
        require([info[f"SH00.12@{n}"]["bind"]["ratio"] for n in (2,3)]==
                [dict(numerator=2,denominator=3),dict(numerator=7,denominator=10)],"原序分母")
        proofs=[LEAN+"exact_family",LEAN+"sixth_partial"]
    else:
        require("師曰：咳、上氣、喘、噦、咽、腸鳴、脹滿、心痛、拘急。" in rows[1529]["text"] and
                raw(rows[1529],rows[1529]["items"][12])["bind"]["position"]==5,"咽的列序")
        proofs=["MedicalHarness.Global.Books.JG."+name for name in
                ("yin_fifth","yin_not_identified","missing_object")]
    return dict(proofs=proofs,original_changes=changes,time_roles=dict(times),parameters=sum("bind" in v for v in info.values()),
                roles=dict(Counter(v["role"] for v in info.values() if "role" in v)),
                typed_amounts=sum("quantity" in v.get("bind",{}) for v in info.values()),
                gaps=[k for k,v in info.items() if v.get("gap")])


def cross_line(rows):
    """同主体用词、层次、发言者、关系、对象、时间词的跨行相反判断。
    同词不足以判定同一患者、同一观察或同一决定，仅列检验入口。"""
    groups=defaultdict(lambda: ([],[]))
    for loc in rows.values():
        for item in loc["items"]:
            mode=item["mode"]
            if mode in HELD:
                continue
            key=tuple(item[k] for k in ("layer","speaker","subject","relation","object","time"))
            groups[key+(mode in ("可","宜","禁"),)][mode in ("禁","否定")].append((loc["line"],item))
    pairs=[]
    for pos,neg in groups.values():
        for (a,x),(b,y) in product(pos,neg):
            if a==b:
                continue
            overlap = set(x["conditions"]+y["conditions"]) & set(x["exceptions"]+y["exceptions"])
            pairs.append(dict(positive=x["id"],negative=y["id"],literal_exclusions=sorted(overlap)))
    return dict(pairs=pairs,scope="两行表面主语相同也不自动对齐人和时点。方药许可与禁令还须对应同一次处置。")


# 底本照字与采用解释的差异。附注列“一作”而本轮沿用正文的，不把另一候选充作底本。
def original_binding(loc,item):
    if not loc["readings"]:
        return {}
    k=item["id"]
    if k in ("SH12B.15@9","SH12B.15@11"):
        bind=dict(ingredient(loc,item)["bind"])
        bind["quantity"]={"op":"components","terms":[dict(unit="株",dimension="unconverted",
                                                           numerator=18,denominator=1)]}
        return dict(object="十八株",bind=bind,basis="SH.1224.1 底本两味作株，不按铢折算。")
    if loc["line"]==1390:
        return dict(subject="咽中闭寒",basis="SH.1390.1 原作闭寒，禁下和下后诸候同属这个前件。")
    if k in ("SH11B.5@1","SH11B.5@2"):
        return dict(conditions=["无证"],bind={},basis="SH.1059.1 底本称无证，未明言专指里证。")
    if k in ("SH08E.1@1","SH08E.1@2"):
        return dict(conditions=["发热","汗出"],basis="SH.895.1 前句未加身字，亦未说仅头汗已足。")
    table={
        "SH05B.40@2":("SH.247.1 原句不可发汗，未明列大发汗的程度。",
                     dict(object="发汗",bind={"action":"发汗"})),
        "SH05B.61@6":("SH.271.1 底本只言证象阳旦，方名对应来自成注。",
                     dict(predicate="comparison",relation="相似",subject="本证",object="阳旦",
                          bind=dict(comparand="阳旦",relation="resembles",referent=None,
                                    unresolved_slots=["comparand_prescription"]))),
        "SH07A.25@4":("SH.617.1 第141条正文三物小陷胸汤，保留原有寒实、无热两件。",
                     dict(object="三物小陷胸汤",bind={"prescription":"三物小陷胸汤"})),
        "SH07A.25@6":("SH.617.2 本地注文只记前第六方。",
                     dict(predicate="reference",relation="回指",subject="寒实结胸无热证方",object="前第六方",
                          bind=dict(ordinal=6,direction="earlier",sequence=None,prescription=None,
                                    unresolved_slots=["numbering_system","prescription"]))),
        "SH07C.26@2":("SH.749.1 底本作里有寒，未将寒释为传里的邪热。",dict(object="里有寒")),
        "SH08C.1@10":("SH.823.1 禁用句未明写大小。",dict(object="承气汤",bind={"prescription":"承气汤"})),
        "SH08E.25@3":("SH.934.1 第六日只写承气汤，不改四五日首项。",dict(object="承气汤",bind={"prescription":"承气汤"})),
        "SH08E.25@4":("SH.934.1 一升系于六日所与之承气汤。",
                     dict(bind={"prescription":"承气汤","quantity":measure("一升")})),
        "SH12A.6@1":("SH.1159.1 四逆厥者未明写虚寒限定。",dict(conditions=[])),
        "SH12A.11@5":("SH.1159.1 后条只说厥应下而反发汗。",
                      dict(conditions=["厥应下","反发汗"])),
        "SH15.8@2":("SH.1349.1 依本地标点断在吐后。",dict(object="吐")),
        "SH15.8@3":("SH.1349.1 血气为欲绝的主语。",dict(object="血气欲绝")),
    }
    if k in table:
        why,delta=table[k]
        return dict(delta,basis=why)
    return {}


def temporal_role(item,b):
    """行动发生的先决证据、既往史和预期时点不相互代替。"""
    t=b.get("time")
    if not t and not item["time"]:
        return
    k=item["id"]
    if k=="SH01.23@4":
        role="guard"
        b["basis"]="明日限定身不疼不重的观察，否定的是须发汗，不表示禁令。"
    elif k in ("SH01.34@3","SH03.16@17","SH03.28@1","SH03.28@3","SH03.28@5",
               "SH05A.8@3","SH05A.8@4","SH05A.11@1","SH12A.12@1","JG04.3@1","JG04.3@2",
               "JG10.31@10","JG14B.29@9","JG15.14@2","JG20.2@9"):
        role="result"
        b.setdefault("basis","日数限定所述结果或所要求的时段，沿用原语气，不要求预后已经发生。")
    elif k in ("SH07B.6@12","JG12B.5@13") or (t and t["op"]=="day_gap"):
        role="result"
    elif item["relation"] in ("既往","病史","既往用药","曾用","前置服方"):
        role="history"
    elif t and t["op"] in ("sequence","priority"):
        role="result"
    elif item["relation"] in ("预期","转归","预后","结果","后果","愈期","发病日","欲解时","预期反应") and (
        item["time"] in ("即","继而","须臾","久久","后","再","明日","夜半","自后","晬时","继见","将来") or
        item["time"].endswith(("日愈","日死","当愈"))):
        role="result"
    else:
        role="guard"
    b.setdefault("time_role",role)


def disputed_counts(rows,studies):
    # 候选域是篇名、原条号和前文范围的交集。只检验“按条升序、一条一证”这个更强的试设。
    domains=[]
    for line,count in [(1370,31),(1373,4),(1425,48)]:
        row=rows[line]
        require(number(row["items"][0]["object"])==count,line)
        keys=[r["key"] for n,r in sorted(rows.items()) if n<line and r["clause"] and
              "〔"+r["clause"]+"〕" in r["text"] and (line==1370 or
              line==1373 and "太阳" in r["chapter"] or line==1425 and
              any(t in r["chapter"] for t in ("太阳","阳明","少阳","太阴","少阴","厥阴")))]
        require(len(keys)>count and len(keys)==len(set(keys)),line)
        domains.append(dict(source=row["items"][0]["id"],entries=len(keys),slots=count,
                            embeddings=[keys[:count],keys[1:count+1]]))
    readings=studies["SH17.references"]["data"]["readings"]
    four=[r for r in readings if len(r["units"])==4]
    common=set.intersection(*({i for i,_ in r["units"]} for r in four))
    require(len(readings)==16 and common=={23,120,121} and
            all((166 in dict(r["units"])) == (not r["split_days"]) for r in four),"不可吐")
    return dict(domains=domains,trial="SH17.references",common=sorted(common),
                proofs=[LEAN+"ordered_slots",LEAN+"four_invariants"],
                scope="前两种保序嵌入只验证总数不足以定对象。共同条号只限原四个候选的试算。")


# 参数位置和方向依原关系保留；同一组只复用参数类型，不推导关系等价。
ARGUMENTS = {
    ("record","source","report"): "事例 原文异读 叙述 岐伯所举 续文 署奏 请求 省文 见于 记载 论题 引自 载 论题 原读 校读 起句 读法 述",
    ("reference","expression","referent"): "回指 引方 方属 方名 方名对应 所承 承前 承接 异名 异名录",
    ("comparison","first","second"): "比较 区别 相似 另述相似物 对应 关系",
    ("power","holder","capacity"): "能 能力 识用精微 才能 能及者 成就 缺陷 用途",
    ("given_feature","bearer","state"): "形态 性 属性 状态 特征 特性 特点 所禀 所布 所有 肺病 见 并见 所下 禀受 色候 行态",
    ("diagnostic","subject","basis"): "辨别 所述辨识依据 辨识 诊断 推断 解释 诊法 察 辨为 知 当责",
    ("class","member","kind"): "分为 定义 病证所属 所属 类推 各随",
    ("limit","subject","scope"): "适用 对应范围 程度 范围 限度 所主 限于 主体 原述范围 局限",
    ("time","anchor","interval"): "十日不更衣 发作 解时 甚则 止则 久则 至春 至夏 中人时段 动于 始生 次序 二分 二至",
    ("evaluation","judge","statement"): "期望 意愿 吉凶 所尚 批评 紧急程度 用量评价 顾虑 难度 多尚 措辞",
    ("operation","actor","action"): "今用 使用 取法 增加 方法 用药 服法 发汗方 合食禁忌 治疗 制法 动作 另加 用方 取用 刺 原记强施 原载取温方式 原记起始 原记分工",
    ("movement","origin","route"): "流向 入 运行 气行 方向 牵引 移动 所述路径",
    ("reported_cause","subject","reason"): "成因 风所致 虚所致",
    ("result","subject","dependent"): "三部不同 医不依次第 四五日后果 延误 汗吐下相反 脉变 使虚者 使实者 风险",
    ("plan","means","purpose"): "用意 增桂目的 原载目的 原述目的 目标",
    ("composition","whole","part"): "组成 另列药味 所列 涉及",
    ("number","domain","amount"): "长度 次数 总数 用量 异量",
    ("conditional_alternative","context","variation"): "或有 原述变例",
    ("relation","subject","attribute"): "推广 发汗程度 背景 前置关系",
    ("definition","definiendum","definiens"): "是 是非 本段所指 名称 所指 所称",
    ("variation","category","variant"): "分型 一作 传入 转属 另属 仍属 原文归类",
    ("clinical_time","condition","time"): "时限 时长 处方时点 后四五日 后续时点 止于",
    ("norm","bearer","action"): "禁忌 食 饮 须治 攻法 证治 另用方 亦用方 防止 避免 须 补 损 所列治法 试用",
    ("combination","first","second"): "共食 和食 同食 作羹 共作羹",
    ("regularity","subject","usual"): "法当 脉当 多见 每时 四时 规律 预期反应",
    ("reason","effect","factor"): "所因 判断依据 加减依据 依据 禁因 病本 所受 所感 所中 根据 称毒原因 命名依据",
    ("observation","bearer","finding"): "必见 判为 下血情形 汗量 有 欲 感 多见病因 久病表现 病势 异常 按之 外 阴气 阳气 营气 营卫",
    ("history","patient","event"): "既往 得病 复发 病程 误诊 失治情形",
    ("frequency","process","count"): "煮沸次数 煎煮次数 原记人数 人数",
    ("cardinality","collection","count"): "名录项数 每脏病数 每腑病数 涉及字数 篇数 卷数 数量 去重方数 证外法数 灸有害 刺有灾 概数 合计",
    ("clinical_site","bearer","region"): "病位 脉位 起于 上冲 受气 得入 居 中 内藏 外舍 停留 流于 行于 进入路径 上入 结于 生处 转至 脉源",
    ("material_detail","material","attribute"): "味 形状 原述属性 所食对象 作用 附子作用 功能 修治范围 大小",
    ("comparison","subject","compared"): "同于 同方 剂型比较 丸汤比较 比喻 营比喻 卫比喻 差别 可比 关联 与前说 伴生 符合 与甘草泻心汤关系 类似",
    ("procedure","target","step"): "原载变例 原载续段 本应加入 方载变例 原记外法 方载洗剂 原记用液 原载用液 分贴 方制 用酒 方记范围 另取 用汤 续服 再与 替代 取量 和散 原记安置 旋覆花汤方 加入次序 变例 余法 变例用量 剂量 减量 校读量 酌量",
    ("constraint","entity","restriction"): "适用于 定位 原记情境 适用语境 限定 节制 终止条件 识别条件 所欲避免 原文要求 适用于 轻者 加重者 先行 后行",
    ("event_change","origin","outcome"): "服后反应 先病 后续 又见 所述后果 风所致 虚所致 伤 结于 另有 阳实相搏 寒气相搏 风虚相搏",
    ("designation","subject","term"): "主 风所指 虚所指 沉潜所指 数所应 浮所见 数所见 所应 所舍 名 字 反切",
    ("documentation","actor","content"): "所著 书名 署名 述 署名说 辨说 校勘 校题 来源 所出 分卷 编排 立传 附于 采集 诏令 或载 收载原因 收录 收录范围 整理 扩充 撰用 编成 撰次 沿用书名 著书缘由 检索困难 重列原因 内容 出示 曾读 见到 后列 所见书目 处境 官职 籍贯 举荐 初师 工作 优点 入选",
    ("reported_position","speaker","claim"): "认为 例中判断 理论 态度 请 语气 赞颂 提醒 诊察缺漏 优点 使用评价 归咎 所务 原则 提议 问诊 问病",
    ("site","bearer","region"): "方记部位 原记部位 伤处 作用部位 施用部位 取材部位 原记灸处 刺处 灸处 出血部位 在尺 在寸 部位 位于 入里 辨脓方法",
    ("account","judge","judgment"): "评价 态度 归咎 提醒 文中评价 例中判断 所务 通晓 理解 智者 医者自称 作者态度 作者批评 认为 审 审查 审慎 考察 核实 参照",
    ("expectation","bearer","predicted"): "预期 预后 预期反应 后见 易见 推期 效验 转归 恢复",
    ("event_effect","antecedent","consequence"): "后果 原述后果 原述变化 变化 反应 转变 继见 所致 导致 另述证候 加重 相搏结果 误施 变证 伤及 发病",
    ("causal","affected","factor"): "归因 或因 所举伤因 所伤来源 所伤 误因 呕因 不愈原因 生长所因 禁因 原因 多见病因",
    ("sign","bearer","feature"): "或见 反见 兼症 外证 外候 另见 先见 现病 先病 在上 在中 在下 原述征象 尿状 尿色 面色 面目颜色 兼候 形状 热度 先后 发作时表现 另有 愈证 常见 所吐 自诉 自述",
    ("indication","remedy","target"): "兼主 亦主 亦治 能治 又治 能疗 通治 并治 兼用于 兼治 原列病候 原述功用 功用",
    ("name","defined","designation"): "命名 称为 名为 痒之名 别名 变方名 所得病名 脉名 释义 指为 释为 山东称谓",
    ("list","collection","entry"): "列举 包括 三种 三病 各有 五行 三部 分配 另列 所括",
    ("method","actor","operation"): "治序 先刺 施用 施治 试用 先用 先与 再与 吐法 汗法 下法 和法 泻法 刺泻 治法 仅治 预防 防护 取效 处理 饮食 另用 另禁 忌口 用法 服尽 服至 调和 观察 行为 用 另法",
    ("quantity","bearer","expression"): "取量 剂量 合量 合服量 一剂 饮量 溲量 再取 煮减 取水 加水 更煮取量 再煎取量 再煮取量 方载服量 方载用液 方载再服量 方记服量 取土量 原记取土深度 成丸数 煎用量 刺入原量 灸数 部数 刺穴数",
    ("process","material","operation"): "附子炮制 杏仁炮制 修治范围 贮藏 原记制法 处理荛花 处理附子 处理杏仁 火候 煎煮标志 成方标志 剂型 温覆 冷后状态",
    ("material","formula","material"): "原记材料 取材 另列材料 用具 辅料 方载材料 调和物 或用 古载取材 原记用具 用物 原记取材 选材",
    ("reference","source","target"): "署源 本段所指 制法参照 原载 仅载 存佚 所见书目 附记 本云 原述 载字 附于 本载 异读 另述 缺载",
    ("limit","action","bound"): "服限 持续 疗程 时机 间隔 频次 愈期 取用时机 得病时长 服药间隔 服次间隔 服程 时令 治法时限 周期 期限 初起 制作时点 加入时点",
}
ARGUMENT_ROLE={name:entry for entry,names in ARGUMENTS.items() for name in names.split()}
AFTER_EVENT={"下后":"下","再下后":"再下","汗后":"汗","食后":"食","饮后":"饮","服后":"服",
             "发汗后":"发汗","再发汗后":"再发汗","血下后":"血下","解外后":"解外","烧针后":"烧针","衄后":"衄","利后":"利"}


def extra_roles(loc,it,out):
    key,r,s,v=it["id"],it["relation"],it["subject"],it["object"]
    bind=out.get("bind",{})
    if not bind and r in ARGUMENT_ROLE:
        kind,left,right=ARGUMENT_ROLE[r]
        if r=="取材" and (it["layer"]=="序跋" or loc["line"]==125):
            kind,left,right="reference","compiler","source"
        bind["parameters"]={"type":kind,left:s,right:v}
        if kind=="quantity" and (q:=measure(v)):
            bind["quantity"]=q
        if r=="或因":
            out["strength"]="possible"
        if kind in ("frequency","cardinality","number"):
            count = number(v.rstrip("气味卷人方病个穴部次"))
            if count is not None:
                bind.update(cardinality=count)
        if kind=="combination":
            bind.update(foods=[s,v])
    if r.endswith("则") and r in ("咳则","血寒则","气微则","饥而虚满则","卫气疏则","胃气实则",
                                       "无阳则","便硬则","血虚则"):
        out.update(conditions=list(dict.fromkeys([*it["conditions"],r[:-1]])),
                   basis="分项关系保留则字前件，在本主体下作为另需条件。")
        bind.update(consequence=v)
    if r in ("至春","至夏"):
        out.update(time=dict(op="season_in",seasons=[r[1]]),time_role="result")
    if r=="十日不更衣":
        out.update(time=dict(op="persists",event="不更衣",duration=10,unit="day",scope="course"),
                   time_role="guard")
    if r=="止则" and loc["line"]==1398:
        out.update(conditions=["脉止"],time=dict(op="after",event="久数不止",scope="course"),
                   time_role="history",basis="止则承前脉久数不止，脉止为后件的新条件。")
    if r in ("上工","中工","下工"):
        bind.update(rank={"上工":1,"中工":2,"下工":3}[r],ability=v)
    if r.startswith(("肥人","瘦人")):
        bind.update(build=r[:2],pulse=v,role=r[2:])
    if r in ("春暖","秋忿"):
        bind.update(initial_season=r[0],next_season=v[1])
    if r in ("汗出后","卧时","目合时","脉紧时"):
        out.update(time=dict(op="after" if r.endswith("后") else "at",event=r[:-1],scope="episode"),
                   time_role="guard")
    if r in AFTER_EVENT:
        bind.update(event=AFTER_EVENT[r],consequence=v)
        out.update(time=dict(op="after",event=AFTER_EVENT[r],scope="course"),time_role="history",
                   basis="关系中的既往事件是援用后果的前提，未从后果反推已经处置。")
    if r in ("先行","后行"):
        pair=[i for i in loc["items"] if i["subject"]==s and i["conditions"]==it["conditions"]
              and i["relation"] in ("先行","后行")]
        if [i["relation"] for i in pair]==["先行","后行"]:
            bind.update(order=dict(op="before",first=pair[0]["object"],second=pair[1]["object"]))
            out.update(joint=[i["id"] for i in pair],role="first" if r=="先行" else "second",
                       time_role="result",basis="先后是原处置要求，未作已经实施的病史。")
    if r in ("脉序","次第"):
        seq=[x for x in loc["items"] if x["subject"]==s and x["relation"]==r]
        if len(seq)>1:
            out.update(joint=[i["id"] for i in seq],role="step")
            bind.update(order=[x["object"] for x in seq],index=seq.index(it)+1)
    if r in ("弱位","微位","濡位","浮位","数位","弦位","涩位"):
        bind.update(quality=r[0],site=v,context=s)
    if r in ("春脉","夏脉","秋脉","冬脉","心脉","肺脉","肝脉","肾脉","寒脉","风脉","支饮脉"):
        bind.update(context=r[:-1],pulse_feature=v)
    if r in ("东","西","南","北","春","夏","秋","冬","春夏","秋冬"):
        bind.update(context=r,feature=v)
    if key.startswith("SH11B.") and r=="毒性":
        bind.update(material=s,property=v)
    if bind:
        out["bind"]=bind


# 附方题首所署来源仅及同一方的主列与方后，不越过下一方题。
EXTENDED_SOURCE = {n+i:book for n,book in ((2526,"千金"),(2748,"外台"),(2902,"千金"),(2905,"千金"))
                   for i in range(3)}


def attribute(loc,it,out):
    speaker=it["speaker"]
    if it["layer"]=="引文" and speaker=="文中所驳者":
        out.update(attribution="quoted",attributed_to=speaker,
                   basis="合饮之说出自文中所驳者，解表除里是提议目的。经文明说其理实违。")
        out.setdefault("bind",{}).update(parameters=dict(type="reported_position",speaker=speaker,
            subject=it["subject"],claim=it["object"],stance="rejected",aspect=it["relation"]))
    elif it["layer"]=="正文" and speaker=="病人":
        out.update(attribution="reported_observation",attributed_to=speaker,
                   basis="此处记录病人自述，不能据此改写诊者所见。")
    elif it["layer"]=="正文" and speaker in ("问者","医者") and it["mode"] not in HELD:
        out.update(attribution="quoted",attributed_to=speaker,
                   basis="问中所举或医者所云另存，师答中的判断按各自前提处理。")
    elif it["layer"]=="方文" and (speaker!="方文" or loc["line"] in EXTENDED_SOURCE):
        out.update(attribution="cited_recipe",attributed_to=EXTENDED_SOURCE.get(loc["line"],speaker))


def special_arguments(loc,item,out):
    """对仅靠条件或时间定位的关系补齐论元。既有关系的力度、方向独立保留。"""
    key,r,s,v = (item[f] for f in ("id","relation","subject","object"))
    bind=out.get("bind",{})
    if key=="SH03.7@1":
        out.update(quantifier="forall",time=dict(op="calendar",cycle="year",unit="solar_term",
            after="春分",before="秋分",scope="same_year"),time_role="guard",
            basis="凡此期间天有暴寒皆归时行寒疫，量化暴寒事件，不指全体受病者。")
        bind.update(domain="weather",event=s,classification=v,distribution="each")
    elif key=="SH01.11@6":
        out.update(quantifier="forall",basis="此皆病脉分指前列结与促，不要求两脉同时出现。")
        bind.update(members=["结","促"],distribution="each",classification=v)
    elif key in ("SH02.22@3","SH02.22@4"):
        out.update(quantifier="forall",basis="此皆不治决死分承阳绝、阴绝二支；余命之期另论。")
        bind.update(members=["阳绝","阴绝"],distribution="each",consequence=v)
    elif key=="SH03.8@4":
        bind.update(members=["应至不至","未应至而至","至而太过"],distribution="each",consequence=s)
        out.update(quantifier="forall",basis="三种失时各可成病气，未说病气只由这三种原因造成。")
    elif key in ("SH03.16@18","SH03.16@19","SH03.16@20"):
        bind.update(groups=["三阴","三阳","五藏","六府"],distribution="all",event="受病",
                    same_episode=True,consequence=v)
        out.update(basis="皆是受病的共同前提，不是各取一经一脏便推出本段后果。")
    elif key in ("SH03.22@1","SH03.22@2"):
        bind.update(domain=s,actions=["发表","攻里"],simultaneous=False if key.endswith("@1") else None)
        out.update(quantifier="forall",basis="凡两感病俱作论治疗有先后，未在此句给定哪一法在先。")
    elif key in ("SH03.26@1","SH03.26@2","SH03.26@3"):
        bind.update(initial=["脉动数","脉浮大","躁"][int(key[-1])-1],
                    later=["更迟","减小","静"][int(key[-1])-1],
                    classification="愈证",domain=s)
        if key.endswith("@1"):bind.update(intervening_event="服汤药")
        out.update(basis="此皆愈证分指三种变化；只列判断所据变化，未断言凡得病厥者三候俱有。")
    elif key=="SH20.28@1":
        bind.update(domain="下药",preferred="汤",compared_with="丸",criterion="服下药")
        out.update(quantifier="forall",basis="凡服下药限剂型比较，不能扩到其他药类。")
    elif r=="能学者":
        bind.update(field=s,learner=v.removeprefix("唯"),only_in_period=v.startswith("唯"))
    elif r=="收藏":
        bind.update(work=s,repository=v)
    elif r in ("死亡比例","死者伤寒比例"):
        denominator,numerator=map(number,v.split("分之"))
        bind.update(population=s,ratio=dict(numerator=numerator,denominator=denominator),
                    subset="死亡" if r=="死亡比例" else "死于伤寒",
                    denominator_class="宗族" if r=="死亡比例" else "宗族死亡者",years_less_than=10)
        out["basis"]="序文两项依次以宗族、宗族死亡者为分母，未按人口整数反推人数。"
    elif r=="听闻":
        bind.update(observer=s,heard_of=v)
    elif r=="欲求":
        bind.update(bearer=s,desired=v,fulfilled=None)
    elif r in ("循环","出入升降"):
        bind.update(path=s,period=dict(unit="刻",value=2),cycles=1)
        if r=="出入升降":
            bind["returns_to"]="寸口"
    elif r=="告知":
        bind.update(addressee=s,reported=v)
    elif r in ("反见毛浮","毛浮"):
        bind.update(month=2,pulse="毛浮",context=s)
        if r=="反见毛浮":
            bind.update(expected_pulse="濡弱",outcome="死",outcome_season="秋")
        else:
            bind.update(organ="肺",phase="金")
    elif r=="常患":
        bind.update(group=s,condition=v)
        out["strength"]="typical"
    elif r=="正月雨水节后":
        bind.update(from_month=9,from_term="霜降",to_month=1,to_term="雨水",change="解")
    elif r=="病热":
        first,last=map(number,item["time"][:2])
        bind.update(months=[first,last],manifestation="病热",degree=v,cause=s)
        out["time"]=dict(op="month_in",months=[first,last])
    elif r in ("俱病","受病"):
        bind.update(affected=v.split("与"),same_episode=True,simultaneous=(r=="俱病"))
    elif r=="衔接":
        bind.update(antecedent=s,transition="温病",reference_scope=["脉","证","方治"])
    elif r=="重者":
        bind.update(severity="重",outcome=v)
        out.update(conditions=[*item["conditions"],"重"],basis="重者必死与轻者困笃分支分开。")
    elif r=="愚者":
        bind.update(actor="愚者",manner=v)
    elif r=="给水量":
        bind.update(capacity=measure("一斗"),quantity=measure(v),liquid="水")
    elif r=="编制":
        parts=[i for i in loc["items"] if i["relation"]=="合方" and i["subject"]==s]
        bind.update(prescription=s,recipe_count=1,
                    prior=[i["object"] for i in parts if i["quote"].startswith("本云")],
                    current=[i["object"] for i in parts if i["quote"].startswith("今")])
    elif r=="合方":
        bind["version"]="prior" if item["quote"].startswith("本云") else "current"
    elif r=="复与后":
        bind.update(previous_treatment="柴胡汤",repeated=True,subsequent=v)
    elif r=="各味用量":
        bind.update(prescription=s,distribution="each",quantity=measure(v.removeprefix("各")))
    elif r=="等候":
        bind.update(prescription=s,duration=dict(scale="qualitative",term=v))
    elif r=="便次":
        bind.update(sequence=["初硬","后溏"],ordered=True)
    elif r=="导法":
        bind.update(method="导",agent=v,choice="individual",concurrent_use_required=False)
    elif r in ("汗出后","和后","目合时","转入阴后","卧时"):
        bind.update(event=r[:-1],outcome=v,ordering="after" if r.endswith("后") else "during")
    elif r=="反用":
        bind.update(intervention="黄芩汤",objective="彻热",contrary=True)
    elif r=="清酒量":
        bind.update(liquid="清酒",quantity=measure(v))
    elif r=="六七日后":
        bind.update(after_days=[6,7],event=v)
        out.update(time=dict(op="day_in",days=[6,7],anchor="发汗后"),time_role="result",
                   basis="六七日后必便血为发汗后的结果时限，不先行假定便血。")
    if bind:
        out["bind"]=bind
