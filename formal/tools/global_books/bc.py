"""本草的原判读、校读分项、按原称回查的方药以及两个独立的强统一试验。"""
from collections import Counter, defaultdict
from itertools import product

LEAN = "MedicalHarness.Global.Books.BC."


def require(test, key):
    if not test:
        raise ValueError(f"本草对读不符，{key}")


def classify(loc, item):
    rel, mode = item["relation"], item["mode"]
    if item["id"] == "BC216.2@15":
        return dict(kind="记载",domain="文献",scope="东海为第216条末附记，谷中另按校读归本条。",limit="")
    conditioned = bool(item["conditions"] or item["exceptions"] or item["time"])
    if mode in ("待考", "推测", "语境", "异文"):
        limit = {"待考": item["note"], "推测": "未确定预后程度或时间，不作必然结局。",
                 "异文": "", "语境": ""}[mode]
        return dict(kind=mode, domain="治则" if mode == "推测" else "文献",
                    scope="据本处原句回查，不作无条件断语。", limit=limit)
    if item["layer"] == "目录":
        return dict(kind="记载", domain="文献", scope="限本处目录或题头，附名不自动成为主药别名。", limit="")
    limit = ""
    if loc["batch"] == "BC000":
        domain = "药材"
        kind = "规则" if conditioned or mode in ("可", "宜", "禁") else "关系"
        if rel in ("种数", "合计", "取法", "对应", "合成", "君数", "臣数", "佐数", "使数", "佐使合计数"):
            domain = "数量"
        if loc["line"] in (13, 15, 17):
            domain = "症候" if rel == "病候" else "治则"
        if loc["line"] in (12, 14, 16) or rel == "有法可循的方面":
            domain = "制法"
        if rel == "部位":
            domain = "器官部位"
        if rel in ("病候", "五味所列", "四气所列", "列有", "毒性类别", "有法可循的方面"):
            kind = "组成"
        scope = {
            5: "上品总称，目标与效果分开，职分不指定具体方次。",
            6: "中品有毒、无毒各有其例，职分不指定具体方次。",
            7: "下品多毒按多数，禁久服与条件功效分开。",
            8: "三品合数与所取法的数分开。",
            9: "两式分立，第二式只定佐使合数。",
            10: "限合和时的指定关系，不尔须明否，许可不等于实施。",
            11: "只列类别和采治方面，不向任一主药补值。",
            12: "制法举例按存在量词，兼宜、禁例各有对象。",
            13: "限同一病者相同病势阶段，必活须五项齐备。",
            14: "限同一次程序，病去即止，未记不作不去。",
            15: "各按原列病候取药类，保留各随其宜。",
            16: "依病位限定先后、服时及饮食状态。",
            17: "大病所举大略，非穷尽分类。",
        }[loc["line"]]
        if rel == "限定" or rel == "取用":
            limit = "原句未给逐例判定所宜的充分条件。"
        if rel == "分支" and item["object"] == "十之":
            limit = "保留原量词及先后，不定前量还是起始量为基准。"
    else:
        domain, kind = "药材", "规则" if conditioned or mode == "可" else "关系"
        scope = "限本条明示主体、原语气及全部条件，不推广到同名药。"
        if rel in ("原称", "别名"):
            kind, scope = "定义", "只在本条及所列限定内指称该主体。"
        elif rel in ("部位或所取物", "附载对象", "状态限定", "合称"):
            domain = "器官部位" if rel == "部位或所取物" else "药材"
            scope = "另起主体或限定，后续断语依逐项校读归属。"
        elif rel in ("主治", "功效"):
            scope = ("限所治病证，不能反推功效。" if rel == "主治"
                     else "限原主体、动作、对象及条件，功效不产生服用许可。")
        elif rel == "制法与用法":
            domain, scope = "制法", "限原主体、制法与用法，不推广到同名方。"
        elif rel == "条件":
            kind, scope = "组成", "作为后续断语的条件，不断言实际实施。"
        elif rel == "毒性":
            kind, scope = "事实", "只记原主体毒性肯否及程度，未记不补否定。"
        elif rel == "功用对读":
            limit = "亦等未逐项指明可替换的功用范围。"
    return dict(kind=kind, domain=domain, scope=scope, limit=limit)


def pairing(items, studies):
    rules = [items[f"BC000.8@{i}"] for i in range(28, 34)]
    for rule, (target, condition) in zip(rules, [
            ("相畏", None), ("相杀", None), ("相畏", "有毒"), ("相畏", "宜制"),
            ("相杀", "有毒"), ("相杀", "宜制")]):
        require(rule["subject"] == "配合" and rule["relation"] == "使用"
                and rule["object"] == target and rule["time"] == "合和时"
                and rule["mode"] == ("禁" if condition else "可")
                and rule["conditions"] == ([] if condition else ["有毒", "宜制"])
                and rule["exceptions"] == ([condition] if condition else []), rule["id"])
    grid = []
    for a, b in product((None, False, True), repeat=2):
        inputs = {"有毒": a, "宜制": b}
        active = [i for i in rules if all(inputs[c] is True for c in i["conditions"])
                  and all(inputs[c] is False for c in i["exceptions"])]
        outcomes = {a1 and b1 for a1, b1 in product((False, True), repeat=2)
                    if (a is None or a == a1) and (b is None or b == b1)}
        verdict = {True: "可", False: "禁"}[next(iter(outcomes))] if len(outcomes) == 1 else None
        for name in ("相畏", "相杀"):
            require({i["mode"] for i in active if i["object"] == name} ==
                    ({verdict} if verdict else set()), (name, inputs))
        grid.append({**inputs, "可": verdict == "可", "禁": verdict == "禁"})
    require(grid == studies["BC000.otherwise"], "BC000.otherwise")
    return dict(rules=[i["id"] for i in rules], grid=grid)


def alias_check(names, marks, ids):
    links = []
    for word, references in names.items():
        if len({n for n, *_ in references}) <= 1:
            continue
        (a, x, ax, _), (b, y, by, _) = references
        require(a < b and ax == by == "主药", word)
        links.append(dict(word=word, numbers=[a,b], names=[x,y], marks=[ids.get(a),ids.get(b)]))
    witness = {n: value is True for n, value in marks.items()}
    require(all(v is None or witness[n] == v for n, v in marks.items()), "毒性见证")
    bad = []
    for link in links:
        i, j = link["numbers"]
        if witness[i] != witness[j]:
            require(None not in (marks[i], marks[j]), link)
            bad.append(link["word"])
    require(len(links) == 11 and bad == ["地葵","徐長卿","鬼目","立制石"], "跨号同称")
    # 逐组合核验同一个完整见证或至少一对明载相反的主药，包含删去单一对应的情形。
    passed = 0
    for mask in range(1 << len(links)):
        active = [p for k, p in enumerate(links) if mask & (1 << k)]
        fits = all(witness[i] == witness[j] for i,j in (p["numbers"] for p in active))
        clashes = any({marks[i],marks[j]} == {False,True} for i,j in (p["numbers"] for p in active))
        require(fits != clashes, mask)
        passed += fits
    require(passed == 128, "同值范围")
    return dict(links=links, minimal=[[s] for s in bad], total=1 << len(links), compatible=passed,
                witnessTrue=[n for n in witness if witness[n]], unknown=[n for n in marks if marks[n] is None],
                scope="固定主药肯否记录，只试设同名肯否同值。删除任一单项最小集的唯一假设后，共用见证中其余编号取假，未记处仅为模型补值。")


def formula_index(locations, studies, names):
    """按方表的实际位置接入。原称相同只作有据回查，别名不得参与跨书替换。"""
    refs, counts, special = defaultdict(list), {}, {}
    for prefix, suffix, field, expected in (
            ("SH", ".formulas", "ingredients", (122, 602)),
            ("JG", ".formulae", "items", (215, 943)),
            ("WB", ".recipes", "entries", (187, 1206))):
        byline = {l["line"]: l for l in locations if l["batch"].startswith(prefix)}
        formulas = [f for k,v in studies.items() if k.startswith(prefix) and k.endswith(suffix)
                    for f in (v["forms"] if isinstance(v, dict) else v)]
        seen = set()
        for formula in formulas:
            head = formula.get("heading_line", formula.get("line"))
            column = []
            for drug in formula[field]:
                line = drug.get("line", formula.get("listLine", head + 1))
                row = byline[line]
                word = drug.get("raw", drug.get("name"))
                text = drug["wording"]
                roles = ("减味",) if drug.get("removed") else ("组成", "入方", "列药", "丸衣")
                options = [i for i in row["items"] if i["relation"] in roles
                           and (text in i["quote"] or i["quote"] in text)]
                if len(options) > 1:
                    options = [i for i in options if i["object"] == drug["display"]]
                require(len(options) == 1 and word in text and text in row["text"], (prefix, line, text))
                item = options[0]
                key = item["id"]
                require(key not in seen and row["text"][item["start"]:item["end"]] == item["quote"], key)
                seen.add(key)
                if item["relation"] in ("减味", "丸衣"):
                    special[key] = item["relation"]
                else:
                    refs[word].append(key)
                column.append(word)
            if prefix in ("SH","JG") and head in (656,2218):
                require(column == ["芫花","甘遂","大戟"] and formula[field][0]["wording"] == "芫花（熬）",
                        (prefix,head))
        require((len(formulas),len(seen)) == expected, prefix)
        counts[prefix] = dict(forms=len(formulas), entries=len(seen))
    main = {word: [(n,i) for n,i,scope,role in group if scope == "主药" and role == "原称"]
            for word,group in names.items()}
    require([ [n for n,_ in main[word]] for word in ("芫花","甘遂","大戟")] == [[269],[257],[262]], "X20")
    require(Counter(special.values()) == {"减味":1, "丸衣":1}, special)
    return dict(counts=counts, special=special,
                columns={w: dict(items=items, main=[i for _,i in main.get(w,[])],
                                 other=[i for _,i,_,role in names.get(w,[]) if role == "别名"])
                         for w,items in refs.items()},
                scope="方表原词与本草正文原称逐字对读。其他别名仅列检索候选，按原分项回查条件与炮制，减味及丸衣单列。")


def readings(research, items):
    cases = {r["id"]:r for r in research["readings"] if r["id"].startswith("BC.")}
    site, blood = "BC.115.site1", "BC.215.word1"
    require(len(cases) == 99 and {k for k,r in cases.items() if r["decision"] == "未决"} ==
            {site,blood}, "未决校读")
    keys = ["BC111.10@44","BC201.30@8","BC201.30@9"]
    require([items[k]["quote"] for k in keys] == ["生平澤。","下血，","寒氣。"] and
            all(items[k]["mode"] == "待考" for k in keys), keys)
    variants = []
    for last, action, extend in product((False,True),repeat=3):
        if extend and not action:
            continue
        variants.append(dict(last=last, action=action, extend=extend,
                             habitat="鸡白蠹" if last else "全条诸鸡",
                             roles=["功效" if action else "主治","功效" if extend else "主治"]))
    return dict(cases=[site,blood], items=keys, variants=variants,
                scope="平泽归属与麻蕡句读独立。下血、寒气共用同一分支，不移给麻子。各支仅供试算。")


def check(research):
    locations = research["locations"]
    source = {l["line"]:l for l in locations if l["book"] == "神农本草经"}
    items, batches = {}, {}
    for l in source.values():
        batch = batches.setdefault(l["batch"], dict(total=0, pending=[], changed=[], guards=0))
        for pos, i in enumerate(l["items"],1):
            key = i["id"]
            require(key == f"{l['key']}@{pos}" and key not in items and
                    0 <= i["start"] < i["end"] <= len(l["text"]) and
                    i["quote"] == l["text"][i["start"]:i["end"]], key)
            items[key] = i
            classification = classify(l, i)
            batch["total"] += 1
            if classification["limit"] or i["test"]["full"] == "仅供回查":
                batch["pending"].append(key)
            batch["guards"] += bool(i["conditions"] or i["exceptions"])
    require(len(items) == 6220 and len(batches) == 23, "分项总数")
    studies = {f["id"]:f["data"] for s in research["studies"] for f in s["findings"]}
    grid = pairing(items, studies)
    rows = sorted([d for k,v in studies.items() if k.startswith("BC") and k.endswith(".table")
                   for d in v], key=lambda d:d["number"])
    directory = [i for i in items.values() if i["relation"] == "目录所属"]
    require(len(directory) == len(rows) == 365, "主条与目录")
    names, marks, ids = defaultdict(list), {}, {}
    prolonged, cells, mapped = [], 0, set()
    secondary, guards = [], {}
    for n, d in enumerate(rows,1):
        head = source[d["line"]]
        body = source[d["line"]+1]
        require(n == d["number"] == int(head["clause"]) == int(body["clause"])
                and head["items"][0]["object"] == str(n)
                and directory[n-1]["quote"] in d["directory"], n)
        marks[n] = d["main"]["toxicity"]
        batch = batches[body["batch"]]
        offset = 0
        for subject in [d["main"], *d["others"], *d["unassigned"]]:
            scope = subject["scope"]
            for c in subject["claims"]:
                cells += 1
                end = offset + len(c["source"])
                hits = [i for i in body["items"] if i["start"] < end and i["end"] > offset]
                require(hits and body["text"][offset:end] == c["source"], (n,offset))
                mapped.update(i["id"] for i in hits)
                for i in hits:
                    before = c["display_condition"].split("，") if c["condition"] else []
                    if before != i["conditions"]:
                        require(not before and body["readings"], i["id"])
                        guards[i["id"]] = i["conditions"]
                if (len(hits) > 1 or hits[0]["quote"] != c["source"] or
                    c["role"] not in ("原称",hits[0]["relation"]) or scope == "条内未细分归属"):
                    batch["changed"].append([body["key"],offset,end,[i["id"] for i in hits]])
                offset = end
                if c["role"] == "别名" or (c["role"] == "原称" and scope == "主药"):
                    first, = hits
                    require(first["relation"] == c["role"] and c["term"] in first["quote"], first["id"])
                    names[c["term"]].append((n,first["id"],scope,c["role"]))
                if c["role"] == "毒性":
                    first, = hits
                    positive = c["term"] != "無毒"
                    require(first["relation"] == "毒性" and first["mode"] == ("陈述" if positive else "否定")
                            and subject["toxicity"] is positive and
                            first["object"] == (c["term"] if positive else "有毒"), first["id"])
                    if scope == "主药":
                        ids[n] = first["id"]
                    else:
                        require(not positive and marks[n] is not None, first["id"])
                        secondary.append(dict(number=n, scope=scope, main=ids[n], other=first["id"]))
                if n > 240 and c["role"] == "功效" and "久服" in (c["condition"] or ""):
                    first, = hits
                    require(scope == "主药" and first["relation"] == "功效"
                            and first["time"] in ("久服","久服之")
                            and first["conditions"] == c["display_condition"].split("，"), first["id"])
                    prolonged.append(first["id"])
        require(offset == len(body["text"]) and all(i["id"] in mapped for i in body["items"])
                and (marks[n] is not None) == (n in ids), n)
    require(cells == 5146 and len(mapped) == 5290 and len(prolonged) == 12
            and items["BC000.5@6"]["mode"] == "禁" and items["BC000.5@6"]["object"] == "久服", "原判读")
    require(guards == {"BC161.28@14":["久服"],"BC161.28@15":["久服"],"BC161.28@16":["久服"],
                       "BC224.30@9":["石淋"],"BC327.32@10":["阴肿痛引腰背"]}, "校读增补条件")
    require([s["number"] for s in secondary] == [89,116,209,213,214,215,226,230,237,321], "条内主体")
    conflicts = [s["number"] for s in secondary if marks[s["number"]]]
    require(conflicts == [215,230], "条内同值")
    grades = [[sum(marks[n] is v for n in range(start,end)) for v in (True,False,None)]
              for start,end in ((1,121),(121,241),(241,366))]
    require(grades == [[0,119,1],[14,106,0],[68,52,5]], "主药毒性分品计数")
    cases = [(53,"旋花的根","功效","利小便","旋花"),
             (61,"石龙蒭","主治","小便不利","石龙蒭"),
             (193,"猪苓","功效","利水道","猪苓"),
             (213,"陈粟","功效","利小便","粟米")]
    counterexamples = []
    for n,subject,role,target,whole in cases:
        row = source[rows[n-1]["line"]+1]
        strict = {(i["subject"],i["relation"],i["object"]):i["id"] for i in row["items"]
                  if i["mode"] == "陈述" and not any((i["conditions"],i["exceptions"],i["time"]))}
        query = (whole,"功效","利小便")
        require((subject,role,target) in strict and query not in strict, n)
        counterexamples.append(dict(source=strict[subject,role,target], unsupported=list(query)))
    return dict(original=original_check(source),guadi=guadi_check(source[675]),quantifiers=quantifier_check(items), binding=binding_check(rows,source),
                batches=batches, cells=cells, mapped=len(mapped), pairing=grid,
                readings=readings(research,items), addedConditions=guards,
                grades=dict(order=["有毒","无毒","未记"],rows=grades),
                secondary=dict(pairs=secondary, minimal=[[n] for n in conflicts],
                               scope="固定主药及其余主体肯否，试设同条同值。相容分支共用主药见证，十项其他主体均取明载无毒。"),
                counterexamples=counterexamples, aliases=alias_check(names,marks,ids),
                prolonged=dict(ban="BC000.5@6", effects=prolonged,
                               scope="下品主药通禁与条件功效共存。强制任一项条件功效推出同条件久服许可即冲突。"),
                formulas=formula_index(locations, studies, names),
                sources=["BC000.otherwise","BC046.root","BC046.role","BC216.sharedNames","X20.measures","X20.repeat"],
                proofs=[LEAN+t for t in ("pairing_iff","pairing_counts","role_models","column_bridge",
                                        "column_limit","anchored","four","alias_iff","minimal","long_numbers",
                                        "long_iff","combined","secondary_marks","same_entry_iff","joint_iff",
                                        "accepts_iff","cited","six_readings","choice_iff","middle_witnesses",
                                        "preparation_source","preparation_model","preparation_open","multiple_required",
                                        "guarded_contrast","guard_not_transferable","grades_realized","grade_joint_iff")])


# 复用动作、对象。对古义未裁的整词不拆内部分句。“耐老”与“不老”保持不同。
_EFFECT = {
    "轻身": ("轻","身"), "耐老": ("耐","老"), "耐饥": ("耐","饥"),
    "耐痛": ("耐","痛"), "耐寒暑": ("耐","寒暑"), "耐风寒": ("耐","风寒"),
    "忍风寒": ("忍","风寒"), "除痹": ("除","痹"), "生子": ("生","子"),
    "生齿": ("生","齿"), "下血": ("下","血"), "止舌干": ("止","舌干"),
    "强志": ("强","志"), "益力": ("益","力"), "通神": ("通","神"),
    "下热气": ("下","热气"), "安志": ("安","志"), "益肝": ("益","肝"),
    "明目": ("明","目"), "荡练五脏六腑": ("荡练","五脏六腑"),
    "除邪": ("除","邪"), "吐下蛊毒": ("吐下","蛊毒"), "通腠理": ("通","腠理"),
    "败漆": ("败","漆"), "致鼠": ("致","鼠"), "得所欲": ("得","所欲"),
    "能益气": ("益","气"), "能肥猪": ("肥","猪"),
    "面生光": ("生","光"), "面生光华": ("生","光华"), "能行水上": ("行","水上"),
}
_COMPOUND = {
    "补中益气": (("补","中"),("益","气")), "益气补中": (("益","气"),("补","中")),
    "推陈致新": (("推","陈"),("致","新")), "开心益智": (("开","心"),("益","智")),
    "消水养五脏": (("消","水"),("养","五脏")), "安中养脾": (("安","中"),("养","脾")),
    "补虚益气": (("补","虚"),("益","气")), "益精生子": (("益","精"),("生","子")),
    "调中化食": (("调","中"),("化","食")), "发表出汗": (("发","表"),("出","汗")),
}
# “不”在所述结果内部，不能对整条功效作逻辑否定。
_NEGATED = {"不老":"老","不饥":"饥","不忘":"忘","不迷惑":"迷惑",
            "不梦寤魇寐":"梦寤魇寐","不夭":"夭","不饥渴":"饥渴","不死":"死",
            "不患热病":"患热病","头不白":"头白","常不魇寐":"魇寐"}
_DEPENDENT = {"部位或所取物":"part","状态限定":"state","附载对象":"associated","合称":"collective"}
_METHODS = ["丸","散","水煮","酒渍","膏煎"]
_MIDDLE = {"无毒者":(121,"干姜","BC121.3@4"), "有毒者":(215,"麻蕡","BC201.30@5")}
_ORIGINAL_GUARD = ("BC161.28@14","BC161.28@15","BC161.28@16")


def _subject(loc, it):
    """以校读后明示主体回指本条内的部位、附名或状态，不按最近一次换主语一路继承。"""
    name = loc["items"][0]["subject"]
    s, rel = it["subject"], it["relation"]
    args = dict(material=name, bearer=s)
    if s == name:
        args.update(scope="main")
    if rel in _DEPENDENT:
        args.update(parent=name, dependent=it["object"], dependent_scope=_DEPENDENT[rel])
        if rel == "合称":
            args.update(members=it["object"].split("、"), distributive="unspecified")
    elif s != name:
        for other in loc["items"]:
            if other["start"] >= it["start"] and loc["key"]!="BC141.14":
                continue
            field, value = other["relation"], other["object"]
            if field in _DEPENDENT and s in (value, name+"的"+value):
                scope = _DEPENDENT[field]
                args.update(scope=scope,parent=name,dependent=value)
                if scope == "part":
                    args["part"] = value
                elif scope in ("state","collective"):
                    args.update(part=None)
                    if scope == "collective":
                        args.update(members=value.split("、"),distributive="unspecified")
                break
        else:
            if rel in ("产地与环境","形态") and it["mode"] != "待考":
                args.update(scope="source_unspecified" if s.endswith("条来源") else "source")
    if it["id"] in ("BC216.2@12","BC216.2@13","BC216.2@14"):
        args.update(scope="associated",parent=name,dependent="石流青")
    return args


def _overview(it):
    s, r, v = (it[k] for k in ("subject","relation","object"))
    if s=="药" and r=="配伍角色":
        return dict(bind=dict(role=v,assignment_scope="formula",assigned_by_grade=False),
                    basis="君臣佐使是合和时的职分，未在此分配给某一味药。")
    if s=="药" and r=="取材":
        return dict(bind=dict(source_material=v,collection="药物取材",exhaustive=False),
                    basis="草石骨肉依取材分列，不与前面的根叶花实逐一配对。")
    if r=="所断预后" and it["mode"]=="推测":
        return dict(bind=dict(outcome=v,stage=it["conditions"][0],same_patient=True,
                    probability="unspecified"),strength="possible",
                    basis="病已成与病势已过分支各有阶段限定。半愈不作精确概率，难全不作必死。")
    if r=="据本":
        return dict(predicate="reference",bind=dict(work=v,grade={"上经":1,"中经":2,"下经":3}[v],
                    desired=it["conditions"][0].split("、"),selection="collective_goal"),
                    basis="欲字领起取药目标，各目标同组保留，不读为每一项均能单独选经或得效。")
    if r=="所应":
        return dict(predicate="correspondence",bind=dict(counterpart=v,kind="grade_analogy"),
                    basis="三品分别取象天、人、地，不把所应对象与品级等同。")
    if r=="影响":
        return dict(predicate="consequence",bind=dict(event="服",outcome=v,
                    dimension="amount" if it["conditions"]==["多服"] else "duration"),
                    basis="多服与久服在此分列，同受不伤人的否定，不作现代安全判断。")
    if r in ("取法","合成","对应") and s!="所列病候":
        parameters={"取法":dict(count=365,unit="度",analog="三品合数"),
                    "对应":dict(count=1,unit="度",corresponding_days=1),
                    "合成":dict(count=1,unit="岁",days=365)}
        return dict(predicate="correspondence",bind=parameters[r],
                    basis="三品合数比附度数，依一度应一日读序录成岁之数，限本句取法。")
    if r=="目的":
        return dict(predicate="purpose",bind=dict(roles=list(s),coordination=v,reciprocal=True),
                    basis="君臣佐使合和的目的，不逐药指定职分。")
    if r in ("配合","亲属譬喻","部位","列有"):
        categories={"配合":"阴阳配合","亲属譬喻":"亲属譬喻","部位":"药材部位","列有":"药物七情"}
        return dict(predicate="member",bind=dict(collection=categories[r],member=v,
                    figurative=r=="亲属譬喻"),basis="按所列组别分开取值。列有某类不表示具体两药已经配合。")
    if r=="察看":
        return dict(predicate="assessment",bind=dict(event="合和",action="察看",target="药物七情"),
                    basis="视之回指七情，限同次合和。")
    if r=="有法可循的方面":
        axis={"阴干":"干燥方式","曝干":"干燥方式","采治时月":"时月","生熟":"加工状态",
              "产地":"来源地","真伪":"真伪","陈新":"陈新"}[v]
        return dict(predicate="member",bind=dict(collection="药物采治辨别",axis=axis,member=v,
                    values=list(v) if v in ("真伪","陈新","生熟") else [v]),
                    basis="各有法只规定辨别或处理的方面，不给具体药物预填值。")
    if r=="违越":
        return dict(predicate="intervention",bind=dict(action="违越",standard=v,domain="制法"),
                    basis="不得违越承前随药性，禁止的是违背所宜。")
    if r in ("察","候"):
        return dict(predicate="assessment",time_role="result",bind=dict(action=r,target=v,before="治病",agent=s),
                    basis="先察其源、候其病机是欲治病者应作的判断，不预定病源和病机的值。")
    if r=="限定":
        return dict(predicate="principle",bind=dict(domain="序录治则",distributive=True,
                    criterion="各病所宜",decision="药类选择"),
                    basis="各随其所宜限定本句所举治则，未列逐药判准。")
    if r=="服法" and s=="序录服药":
        sites=it["conditions"][0].removeprefix("病在").split("或")
        args=dict(event="服药",sites=sites)
        if v.startswith("先"):
            x,y=("食","服药") if v.startswith("先食") else ("服药","食")
            time=dict(op="before",first=x,second=y,scope="episode")
            args.update(first=x,second=y)
        else:
            time=dict(op="phase",phase=it["time"],scope="episode")
            args.update(meal_state=v,phase=it["time"])
        return dict(predicate="administration",bind=args,time=time,time_role="result",
                    basis="病位为条件，先后、旦夜及饱空为建议内容。先服药而后食中而是连词。")
    if s=="所列病候" and r=="取法":
        return dict(predicate="principle",bind=dict(target="病候变化",action="取法",
                    basis="端绪",exhaustive=False),basis="承上大略宗兆，遇枝叶变化须依端绪。")
    if s=="中药" and r=="所含类别":
        _,drug,_ = _MIDDLE[v]
        return dict(quantifier="exists", bind=dict(grade=2,scope="main",positive=v=="有毒者",
                    witness=drug),basis="中品主药干姜与麻蕡的毒性原句各证一类，不向附载对象取值。")
    if it["id"].startswith("BC000.10@") and r in ("存在适宜的制法","可兼宜多法","制法"):
        args = dict(domain="material", named=False)
        if r=="存在适宜的制法":
            args.update(method=v)
        elif r=="可兼宜多法":
            args.update(methods=_METHODS.copy(),minimum=2,distinct=True,same_material=True)
        else:
            args.update(procedure=v,split=False)
        return dict(quantifier="exists",bind=args,
                    basis="有者按存在读。兼宜限同一物及至少两法，禁例保留入汤酒合语，均未指名。")
    if s=="药" and r in ("五味所列","四气所列","毒性类别"):
        return dict(predicate="member",bind=dict(collection=r,member=v,exhaustive=False),
                    basis="只列序录所举类别，不用四气一项排除正文的平或微温。")
    if it["id"].startswith("BC000.8@") and r=="使用":
        return dict(bind=dict(pairing=v,decision_scope="combination",event_asserted=False),
                    basis="合和时的宜、禁、可，均不表示已实施。")
    return {}


def math_binding(loc, item):
    """在 drug_claims / preface 上叠加，None 仅用于去除已被新结构取代的旧参数。"""
    if loc["batch"]=="BC000":
        return _overview(item)
    if item["relation"]=="本条异称":
        return dict(predicate="alias",bind=dict(material=item["subject"],name=item["object"],
                    scope="heading",cross_entry=False),
                    basis="限本处题头异称，不合并其他药条或方中同名药。")
    if item["layer"]!="正文":
        return {}
    k, r, v = item["id"], item["relation"], item["object"]
    a = _subject(loc,item)
    out = dict(bind=a,basis="依本条正文首称、分项主体及已采用校读，部位、附载与状态分别限定。")
    if r in ("功效","主治","所述作用","所述反应","制法与用法"):
        a["guard_status"]="specified" if item["conditions"] else "unmarked"
        if not item["conditions"] and item["mode"]=="陈述":
            out["quantifier"]="instance"
        if item["time"] in ("久服","久服之","久食"):
            a.update(administration=item["time"][1],duration="long")
        if "外服" in item["conditions"]:
            a.update(route="external")
        if "多食" in item["conditions"]:
            a.update(administration="食",amount="large")
    if r=="功效":
        if v in _EFFECT:
            action,target = _EFFECT[v]
            a.update(action=action,target=target,state=None)
            if v.startswith("能"):
                a["ability"]=True
            if v.startswith("面生"):
                a["site"]="面"
        elif v in _COMPOUND:
            a.update(components=[dict(action=x,target=y) for x,y in _COMPOUND[v]],
                     independent=False)
        elif v in _NEGATED:
            a.update(result_state=_NEGATED[v],result_positive=False)
            if v=="常不魇寐":
                a.update(frequency="常")
        elif v=="肥大三倍":
            a.update(recipient="猪",factor=3,reference="unspecified")
        elif v in ("死三年色不变","飞行千里"):
            if v=="死三年色不变":
                a.update(after="死",duration=dict(unit="年",value=3),result_state="色变",result_positive=False)
            else:
                a.update(distance=dict(unit="里",value=1000))
        elif v=="耳目聪明":
            a.update(sites=["耳","目"],result_state="聪明",distributive="unspecified")
        elif v=="走及奔马":
            a.update(event="走",comparison="及",reference="奔马")
        elif v=="媚好常如童子":
            a.update(result_state="媚好",frequency="常",comparison="如",reference="童子")
        elif v=="立产":
            a.update(event="产",onset="立")
        elif v=="长阴令坚":
            a.update(action="长",target="阴",result_state="坚",state=None)
        elif v=="生子大良":
            a.update(event="生子",evaluation="大良")
        elif v=="夜视有精光":
            a.update(event="视",phase="夜",result_state="有精光")
        if k=="BC046.10@10":
            out["basis"]="第50条下血与止血并列，依本条校读下作动作，宾语仍是血，积字不补入。"
        if k=="BC079.4@20":
            a.update(process="覆",paired_material="麻黄",result="出汗")
    elif r=="别名" and item["conditions"] and item["conditions"][0] in (
            "齐","楚","秦","越","吴","秦、楚","郑、越","齐、赵"):
        regions=item["conditions"][0].split("、")
        a.update(regions=regions)
        if len(regions)>1:
            out.update(guard=["or",*regions],basis="同一别名分列地域称呼，任一所列地域即可援用。")
    elif r=="功用对读":
        a.update(compared_to="蔓荆实",transfer_scope="功用",identity_inferred=False,
                 shared_effects=[dict(effect="轻身",conditions=["久服"]),dict(effect="耐老",conditions=["久服"])])
        out["basis"]="第73条亦等依校读仅比功用，连同前句久服限定，不合并性味或药名。"
    elif r=="配伍" and v=="覆麻黄":
        a.update(action="覆",target="麻黄")
    elif r=="制法与用法":
        a["procedure"]=v
        if v=="人临死服五斤":
            a.update(action="服",phase="临死",amount=dict(dimension="mass",unit="斤",numerator=5,denominator=1))
    elif r in ("味","性","色"):
        a["quality"]=v
    if loc["key"]=="BC201.22":
        _guadi_binding(item,out)
    if loc["key"] in ("BC181.10","BC216.6"):
        # “黑者”“有铁处”都不是另有一条病例或产地事实。
        start,end=(17,23) if loc["key"]=="BC181.10" else (15,16)
        group=loc["items"][start-1:end]
        if item in group:
            out.update(joint=[x["id"] for x in group],role="premise" if item==group[0] else "result",
                       basis="桑耳黑者只限定同段六项主治，不回填平或延至五木耳。" if start==17
                       else "磁石有铁处限定则生其阳，不回填上文川谷和山阴。")
    if k=="BC346.24@10":
        uses=loc["items"][5:9]
        require([x["object"] for x in uses]==["妇人疝瘕","小便不利","小儿中风","项强"],k)
        out.update(strength="advised",quantifier="forall",guard=["or",*[x["object"] for x in uses]],
                   basis="衣鱼皆宜摩之，皆依本地逗点逐一承接前列四项，宜表建议。小儿中风项强连读及别本背起另试，不补动作部位。")
        a.update(procedure="摩",guard_status="specified",distribution="each_in_scope",
                 referent="unspecified",target_scope=[x["object"] for x in uses])
    if r in ("功效","性状及其他") and v.startswith(("能","可作")):
        a.update(ability=True,realization="unspecified")
        out.update(strength="possible",basis="能或可作在本项表能力或可能，不能推出已经发生。")
    if k=="BC281.36@10":
        a.update(recipient="女子",beneficial=False)
        out["basis"]="与利丈夫分列。不利女子限定受益对象，不读成禁令或断言女子必受损。"
    if k=="BC111.10@44":
        a.update(scope="unresolved",subjects=["诸鸡","鸡白蠹"],choice="BC.115.site1",selected=False)
        out.update(quantifier="unspecified",basis="第115条生平泽归属未决，保留两个候选，不能同时赋给二者。")
    if k in ("BC201.30@8","BC201.30@9"):
        first=k.endswith("@8")
        roles=["indication","effect","effect"] if first else ["indication","indication","effect"]
        a.update(choice="BC.215.word1",selected=False,action=None,target=None,roles=roles,
                 branches=[dict(role=z,action="下" if z=="effect" else None,
                                target=("血" if z=="effect" else "下血") if first else "寒气")
                           for z in roles])
        out.update(quantifier="unspecified",joint=["BC201.30@8","BC201.30@9"],
                   role="member",basis="第215条共用一个断句变量，下字作动词才可兼领寒气，所指均为麻蕡。")
    if k=="BC216.2@15":
        out.update(predicate="textual_reading",basis="东海只见本地条末附记，不能由此确定石流青的地望。")
        a.update(scope="source_unspecified",attribution="local_appendix")
    return out


def quantifier_check(items):
    middle = []
    for index, (category,(n,name,key)) in enumerate(_MIDDLE.items(),5):
        source = f"BC000.4@{index}"
        claim = items[key]
        positive = category=="有毒者"
        require(items[source]["object"] == category and claim["subject"] == name and
                claim["relation"] == "毒性" and claim["object"] == "有毒" and
                claim["mode"] == ("陈述" if positive else "否定") and
                not (claim["conditions"] or claim["exceptions"] or claim["time"]),key)
        middle.append(dict(source=source,witness=key,number=n,material=name,positive=positive))
    methods = []
    for j, method in enumerate(_METHODS,1):
        source=f"BC000.10@{j}"
        require(items[source]["object"]==method and items[source]["relation"]=="存在适宜的制法",source)
        methods.append(dict(source=source,method=method))
    multiple="BC000.10@6"
    forbidden="BC000.10@7"
    require(items[multiple]["relation"]=="可兼宜多法" and items[forbidden]["mode"]=="禁"
            and items[forbidden]["object"]=="入汤酒","兼宜与入汤酒")
    models=[]
    for x,y,z in ((0,1,2),(1,2,0)):
        assignment=[x,x,y,y,y]
        require(assignment[0]==assignment[1] and z not in assignment and
                len(assignment)==len(methods),"匿名模型")
        models.append(dict(suitable=assignment,forbidden=z))
    nearby=["BC224.14@26","BC079.6@15","BC281.36@11","BC121.15@13"]
    require([items[k]["quote"] for k in nearby]==["可丸藥。","可作酒。","作膏摩，","煮飲之。"],"制法词界")
    return dict(middle=middle,methods=methods,multiple=multiple,forbidden=forbidden,
                models=models,nearby=nearby,
                scope="中品采用两条明文。五法按原次序列匿名见证号，兼宜由前两项共用同一对象实现。禁入汤酒另有例，编号不对应药条。可、作、煮不能据此改作宜。")


# 明文相连与校读拆分分开。两项共享一处连文，不能重复生成两条语义结论。
_UNDIVIDED = {
    **{f"BC000.15@{j}":term for start,term in (
        (8,"大腹水肿"),(10,"肠澼下利"),(24,"鬼疰喉痹"),(41,"血闭阴蚀"))
       for j in (start,start+1)},
    "BC000.32@20":"白垩冬灰","BC000.32@21":"白垩冬灰",
    "BC216.2@13":"主益肝明月","BC216.2@14":"主益肝明月",
}
# 原句字面无法独定的动作、所治、施用对象，不反选为另一项医学断语。
_TEXT = {
    "BC001.19@10":"伤热","BC001.19@11":"火烂","BC064.14@15":"舌干",
    "BC064.20@16":"亦等","BC090.34@9":"下脓血","BC111.10@30":"温",
    "BC161.38@5":"治下热气","BC181.30@8":"厌食","BC216.2@12":"青白色",
    "BC224.30@9":"下血","BC241.31@7":"发温疟","BC281.24@13":"荡蓧五脏六腑",
    "BC327.8@12":"气通腠理","BC327.32@10":"酒者杀之",
}

# 对同一处省称只记录可变的语义位置，不把候选的全集当成医学事实。
_OPEN_SLOTS = {
    "BC001.19@10":dict(role=["主治","接逐血气"],antecedent="血气"),
    "BC001.19@11":dict(role=["主治","解释前项"],antecedent="伤热"),
    "BC064.14@15":dict(role=["主治","功效"],inherited_action=["止",None],site="舌",quality="干"),
    "BC090.34@9":dict(role=["主治","功效"],verb="下",theme="脓血"),
    "BC111.10@30":dict(role=["性","主治"],theme="温"),
    "BC161.38@5":dict(role=["主治","功效"],verb="下",theme="热气"),
    "BC181.30@8":dict(role=["功效","主治"],sense=["饱足","不欲进食"]),
    "BC216.2@12":dict(bearer=["石硫黄","石流青"],quality="青白色"),
    "BC224.30@9":dict(role=["主治","功效"],verb="下",theme="血",condition=["石淋",None]),
    "BC241.31@7":dict(role=["主治","功效"],verb="发",theme="温疟"),
    "BC281.24@13":dict(verb="荡蓧",sense=None,theme="五脏六腑"),
    "BC327.32@10":dict(agent=None,verb="杀",referent=None,reading=["者","煮"]),
}


def _compound(loc, k):
    word=_UNDIVIDED[k]
    members=[i for i in loc["items"] if _UNDIVIDED.get(i["id"])==word]
    require(len(members)==2 and all(i["conditions"]==members[0]["conditions"] for i in members),k)
    if loc["key"]=="BC000.15":
        parts=[i["object"] for i in members]
        require("".join(parts)==word,k)
        return dict(predicate="listed_example",object=word,quantifier="instance",
                    bind=dict(listed=word,segmentation="joined",separate_reading=parts,
                              exhaustive=False,distributive=False),
                    basis="底本连文合记为一个病候词组，女子限定仍在。采用支按校读分列，不从合记推出各分项。")
    if loc["key"]=="BC000.32":
        parts=[i["subject"] for i in members]
        require("".join(parts)==word,k)
        return dict(predicate="catalogue_member",subject=word,object="下品石部",
                    bind=dict(entry=word,list_value="下品石部",segmentation="joined",
                              separate_reading=parts,drug_count=None),
                    basis="白垩冬灰在本地目录连写。只合记一个目录字串，不能据此减少正文药条。")
    return dict(predicate="textual_reading",subject="石硫黄条旁文",object=word,
                bind=dict(bearer="石硫黄条旁文",scope="unresolved",state=None,action=None,
                          target=None,dependent=None,parent=None,guard_status=None,
                          segmentation="joined",lexical_value=word,
                          unresolved_slots=dict(bearer=["石硫黄","石流青"],reading=["月","目"],
                            division=[["益肝明月"],["益肝","明目"]])),
                basis="主益肝明月在底本为一处连文，月与目及旁文所指不取定。采用读法另据校读拆分。")


def original_binding(loc,item):
    """仅覆盖有字面或句界差异者，不把校读案的另一候选自动视作底本。"""
    k = item["id"]
    if k in ("BC011.2@2","BC346.36@1"):
        raw="左⿰耳丐" if k=="BC011.2@2" else "⿸庶䖵蟲"
        require(raw in item["quote"],k)
        return dict(object=raw,bind=dict(name=raw),
                    basis="底本词值保留组字，左眄、䗪虫各依本条校读对照，不按字形扩大替换范围。")
    if k=="BC201.22@11":
        return dict(guard=["and","病在胸腹中"],bind=dict(target="之",referent="unresolved",
                    guadi=None,distribution=None),quantifier="unspecified",
                    basis="第211条按旧分项保留皆吐下之合语，病在胸腹中是明示条件。之所指及皆的范围未定，不展开为任一具名病候。")
    if k in _ORIGINAL_GUARD:
        return dict(conditions=[],time=None,quantifier="instance",
                    bind=dict(guard_status="unmarked",duration=None,administration=None),
                    basis="第174条本地在走及奔马后断句，后句未重标久服。采用读法据集注、唐本续接久服。")
    if k=="BC327.8@11":
        return dict(object="风头肿",bind=dict(indication="风头肿"),
                    basis="第330条本地逗点在肿之后，采用读法把气字接在上句。")
    if k in _UNDIVIDED:
        return _compound(loc,k)
    if k=="BC064.20@16":
        return dict(predicate="comparison",object="蔓荆实",relation="对读",
                    bind=dict(compared_to="蔓荆实",comparison="等",shared_effects=None,
                              transfer_scope=None,unresolved_slots=dict(dimension=None)),
                    basis="小荆实亦等只明示比较，不把所比范围预定为前文全部功用。")
    if k=="BC327.8@12":
        return dict(predicate="effect",object="气通腠理",
                    bind=dict(scope="clause",bearer="气",action="通",target="腠理",state=None),
                    basis="底本气字在逗号后，气作通的主语，不能脱离主语改作麋脂通腠理。")
    if k in _TEXT:
        word=_TEXT[k]
        args = dict(lexical_value=word,action=None,target=None,state=None,
                    quality=None,indication=None,procedure=None,guard_status=None,
                    unresolved_slots=_OPEN_SLOTS[k])
        result = dict(predicate="textual_reading",object=word,relation="原词待辨",bind=args,quantifier="unspecified",
                      basis="底本按本地字形与句界留存。功效、主治、部位或分词的进一步取舍见本处校读。")
        if k in ("BC224.30@9","BC327.32@10"):
            result["conditions"]=[]
        if loc["key"]=="BC216.2":
            result.update(subject="石硫黄条旁文")
            args.update(bearer="石硫黄条旁文",scope="unresolved",dependent=None,parent=None)
        return result
    if k in ("BC001.13@17","BC001.13@18","BC001.17@12","BC001.17@13","BC001.17@14"):
        base=loc["items"][0]["subject"]
        other="干地黄的生者" if base=="干地黄" else "菟丝子的汁"
        return dict(predicate="textual_reading",subject=base+"条久服句",bind=dict(
                    scope="unresolved",bearer=base+"条久服句",
                    unresolved_slots=dict(bearer=[base,other],shared_by="同一久服句"),
                    lexical_value=item["object"]),
                    basis="初表中干地黄、菟丝子的久服句未细分归属，采用读法才回接主药，底本不径接生者或汁。")
    if item["relation"] in ("产地与环境","形态") and item["mode"]!="待考" and any(
            ".site" in case for case in loc["readings"]) and item["note"]:
        if k=="BC216.2@15":
            return {}
        title=loc["items"][0]["subject"]+"条来源"
        if item["subject"]==title:
            return {}
        return dict(subject=title,bind=dict(scope="source_unspecified",bearer=title,
                    parent=None,dependent=None,part=None),
                    basis="初表归属未细分，保留条末地望或形态，不将采用分支对具体来源的解释回填。")
    if item["relation"]=="原称" and item["quote"].strip() in ("藍草","婢腐婢","青膚青","白鮮"):
        name={"藍草":"蓝草","婢腐婢":"婢腐婢","青膚青":"青肤青","白鮮":"白鲜"}[item["quote"].strip()]
        return dict(object=name,bind=dict(name=name),
                    basis="编号与主体不换，底本提取正文首称原词，题名和校读异名分列。")
    return {}


def binding_check(rows,source):
    """用初表切片重建动作与主体，再与采用和底本两种增量逐项核对。"""
    old_actions = {}
    for row in rows:
        line = source[row["line"]+1]
        start=0
        for part in [row["main"],*row["others"],*row["unassigned"]]:
            for c in part["claims"]:
                end=start+len(c["source"])
                verb=c["display_action"]
                if verb:
                    for it in line["items"]:
                        if (it["relation"]=="功效" and it["start"]<end and it["end"]>start
                                and it["object"].startswith(verb) and len(it["object"])>len(verb)):
                            old_actions[it["id"]]=verb
                start=end
    effects=Counter()
    scopes=Counter()
    scoped={}
    overrides=[]
    applied=Counter()
    cooccurs=defaultdict(list)
    for line in source.values():
        for it in line["items"]:
            k=it["id"]
            change=math_binding(line,it)
            old=original_binding(line,it)
            if old:
                require(old.get("basis") and (line["readings"] or k in _UNDIVIDED or change.get("bind",{}).get("guadi")),k)
                overrides.append(k)
            if not change:
                continue
            applied[line["batch"]]+=1
            require(change.get("basis"),k)
            a=change["bind"]
            scoped[k]=a
            if line["batch"]=="BC000" or it["layer"]!="正文":
                continue
            require(a["bearer"]==it["subject"] and a["material"]==line["items"][0]["subject"],k)
            scopes[a["scope"]]+=1
            if it["relation"]!="功效":
                continue
            cooccurs[line["key"],it["object"]].append(k)
            require(a["guard_status"]==("specified" if it["conditions"] else "unmarked"),k)
            if it["time"]:
                require(it["time"] in it["conditions"] and a["duration"]=="long"
                        and a["administration"]==it["time"][1],k)
            if k in old_actions:
                require(a.get("action",old_actions[k])==old_actions[k],k)
                effects["firstPass"]+=1
            elif "action" in a:
                require(a["action"] and a["target"] and not a["state"],k)
                effects["action"]+=1
            elif "components" in a:
                require("".join(x["action"]+x["target"] for x in a["components"])==it["object"],k)
                effects["compound"]+=1
            elif a.get("result_positive") is False:
                effects["negativeState"]+=1
            else:
                effects["state"]+=1
    require(sum(scopes.values())==5290 and sum(effects.values())==1335,"本草功效与主体")
    require(scopes["unresolved"]==1 and scoped["BC111.10@44"]["scope"]=="unresolved","平泽归属")
    left,right=(scoped[f"BC201.30@{j}"] for j in (8,9))
    require(left["choice"]==right["choice"]=="BC.215.word1" and
            list(zip(left["roles"],right["roles"]))==[("indication","indication"),
               ("effect","indication"),("effect","effect")] and
            not left["selected"] and not right["selected"],"麻蕡句界")
    # 正文同一条内功效复见检查，按原文对象，不借显示转换合并医学概念。
    duplicate=[v for v in cooccurs.values() if len(v)>1]
    require(duplicate==[["BC079.22@13","BC079.22@27"],["BC181.4@11","BC181.4@20"]],"功效复见")
    tests=[("BC181.4@11","根","作汤",""),("BC181.4@20","实","","作汤"),
           ("BC001.3@13","菖蒲","久服",""),("BC079.6@12","葡萄","久食","久服"),
           ("BC241.7@14","天雄","","久服")]
    all_items={x["id"]:x for l in source.values() for x in l["items"]}
    for k,s,guard,alternative in tests:
        i=all_items[k]
        require(i["subject"] in (s,"竹叶的"+s) and i["conditions"]==([guard] if guard else [])
                and not any(all_items[j]["subject"]==i["subject"] and
                            all_items[j]["conditions"]==([alternative] if alternative else [])
                            for j in cooccurs[k.split("@")[0],i["object"]]),k)
    return dict(scopes=dict(scopes),effects=dict(effects),overrides=overrides,augmented=dict(applied),
                repeated=duplicate,guardContrasts=[dict(source=k,replace=([alt] if alt else []))
                                                  for k,_,_,alt in tests])


_GUADI = ("大水身面四肢浮肿","蛊毒","欬逆上气","食诸果不消")
_ROUTES = (("近中以上","吐"),("近中以下","下"))


def _guadi_binding(item,out):
    """本条先列主治及作用。病在胸腹中限定末句，不覆盖前文的独立主张。"""
    j=int(item["id"].split("@")[1])
    a=out["bind"]
    if j in (5,7,8,9):
        a.update(referent_candidate=_GUADI[(5,7,8,9).index(j)])
        out["basis"]="保留本项主治或作用。杀蛊毒只取动作对象参与末句广读，未改写为一项主治。"
    elif j in (10,11):
        out.update(joint=["BC201.22@10","BC201.22@11"],role="premise" if j==10 else "result")
        if j==10:
            a.update(site="胸腹中")
            out["basis"]="仅为紧接皆吐下之的病位前件，不构成独立病例。"
        else:
            g=dict(choice="guadi.scope",site="病在胸腹中",common=_GUADI[3],
                   broader=list(_GUADI[:3]),routes=[list(pair) for pair in _ROUTES])
            a.update(action="吐下",target=g["common"],referent="same_condition",state=None,
                     distribution="each_in_scope",guadi=g)
            out.update(quantifier="forall",guard=["and",g["site"],g["common"]],
                       basis="第211条依两家读法共有的食诸果一支，保留本地不消。皆只遍历取域内同一发作的所指，吐下是原文合语。广读与上下分流另验。")


def guadi_check(loc):
    """两种取域与逐目标试算。条件不齐时只判此项不触发。"""
    source=loc["items"][4:11]
    require(loc["key"]=="BC201.22" and [i["quote"] for i in source]==[
        "治大水身面四肢浮腫，","下水，","殺蠱毒，","欬逆上氣，","及食諸果不消，","病在胸腹中，","皆吐下之。"]
        and [i["relation"] for i in source]==["主治","功效","功效","主治","主治","条件","功效"]
        and [i["object"] for i in source]==[_GUADI[0],"下水","杀蛊毒",*_GUADI[2:],"病在胸腹中","皆吐下之"]
        and all(i["subject"]=="瓜蒂" and i["mode"]=="陈述" and not i["exceptions"] and not i["time"]
                for i in source) and all(not i["conditions"] for i in source[:-1])
        and source[-1]["conditions"]==["病在胸腹中"],"瓜蒂原项")
    premise,claim=source[-2:]
    original=original_binding(loc,claim)
    shared=math_binding(loc,claim)
    g=shared["bind"]["guadi"]
    refs={word:source[j]["id"] for word,j in zip(_GUADI,(0,2,3,4))}
    require(original["guard"]==["and",premise["object"]] and original["bind"]["target"]=="之"
            and shared["guard"]==["and",premise["object"],source[4]["object"]],"瓜蒂原读与交集")
    candidates=[]
    for expanded,title in ((False,"本草崇原"),(True,"本草乘雅半偈")):
        domain=list(_GUADI if expanded else _GUADI[3:])
        rules=[]
        for target in domain:
            for direction,action in [("", "吐下"), *(_ROUTES if expanded else ())]:
                needs=[target,g["site"]]+([direction] if direction else [])
                rules.append(dict(sources=[refs[target],premise["id"],claim["id"]],
                                  needs=needs,target=target,action=action))
        def derive(facts):
            return [[r["target"],r["action"]] for r in rules if set(r["needs"])<=facts]
        for rule in rules:
            expected=[rule["target"],rule["action"]]
            full=set(rule["needs"])
            rule["full"]=derive(full)
            rule["without"]={x:derive(full-{x}) for x in rule["needs"]}
            require(expected in rule["full"] and all(expected not in answers for answers in
                    rule["without"].values()),rule)
        # 同一输入逐目标求值。删去病位或所指即不触发，未提上下只能得到合语。
        for target in (*_GUADI,"下水","其他病候"):
            for site,up,down in product((False,True),repeat=3):
                facts={target}
                if site:
                    facts.add(g["site"])
                if up:
                    facts.add("近中以上")
                if down:
                    facts.add("近中以下")
                expected=[]
                if site and target in domain:
                    expected=[[target,"吐下"]]
                    if expanded and up:
                        expected.append([target,"吐"])
                    if expanded and down:
                        expected.append([target,"下"])
                require(derive(facts)==expected,(title,target,site,up,down))
        candidates.append(dict(source=title,domain=domain,rules=rules,
                               allTargets=derive({g["site"],*_GUADI})))
    require(set(candidates[0]["domain"]) & set(candidates[1]["domain"])=={g["common"]},"瓜蒂共同域")
    return dict(original=dict(guard=original["guard"],target="之",action="吐下"),
                common=shared["guard"],candidates=candidates,
                scope="两家注文均未照录本地不消二字。试算把各家取域应用于本地条文，保留不消。上下只在广读另有相应方向证据时分流，不据胸腹二字自动判上下，不推出已实施、必然发生或临床有效。",
                proofs=[LEAN+"Guadi."+n for n in ("anchored","support_iff","common_iff","distinct",
                                                "branch_iff","site_required","target_required","direction_required","no_splicing","reachable")])


def original_check(source):
    """从底本位置验证六处合读，逐句试选未定承接，并比较建议顺序。"""
    pairs=defaultdict(list)
    slots={}
    grouped={}
    meals=[]
    raw=["大腹水腫","腸澼下利","鬼疰喉痹","血閉陰蝕","白堊冬灰","主益肝明月"]
    for loc in source.values():
        for i in loc["items"]:
            k=i["id"]
            if k in _UNDIVIDED:
                pairs[_UNDIVIDED[k]].append((loc,i))
            if k.startswith("BC000.14@"):
                a=math_binding(loc,i)
                require(a["time_role"]=="result",k)
                meals.append(dict(source=k,sites=a["bind"]["sites"],time=a["time"]))
            old=original_binding(loc,i)
            if old.get("predicate")!="textual_reading":
                continue
            args=old["bind"]
            require(args.get("unresolved_slots") and old["basis"],k)
            slots[k]=args["unresolved_slots"]
            if "shared_by" in slots[k]:
                require(i["conditions"]==["久服"] and i["time"]=="久服",k)
                group=grouped.setdefault(loc["key"],dict(sources=[],terms=[],owners=slots[k]["bearer"]))
                require(group["owners"]==slots[k]["bearer"],k)
                group["sources"].append(k)
                group["terms"].append(i["object"])
    spans=[]
    require(len(pairs)==6 and len(slots)==19,"底本合读及未定项")
    for word,entries in pairs.items():
        (l0,x),(l1,y)=entries
        require(l0==l1 and original_binding(l0,x)==original_binding(l1,y),word)
        text=l0["text"]
        start,end=min(x["start"],y["start"]),max(x["end"],y["end"])
        term=next(t for t in raw if t in text[start:end])
        raw.remove(term)
        separate=[i["subject"] if i["relation"]=="目录所属" else i["object"] for i in (x,y)]
        require(separate[0]!=separate[1] and word not in separate,word)
        require(x["conditions"]==y["conditions"]==(["女子"] if term=="血閉陰蝕" else []),word)
        p=text.index(term,start,end)
        spans.append(dict(sources=[x["id"],y["id"]],start=p,end=p+len(term),joined=term,
                          split=separate,conditions=x["conditions"]))
    require(len(grouped)==2 and [len(v["terms"]) for v in grouped.values()]==[2,3],"久服承接")
    for group in grouped.values():
        group["models"]=[[[s,t] for t in group["terms"]] for s in group["owners"]]
        require(len(group["models"])==2 and not any(x in group["models"][1]
                for x in group["models"][0]),"同一久服句不可换主语")
    require([m["sites"] for m in meals]==[["胸膈以上"],["心腹以下"],["四肢","血脉"],["骨髓"]]
            and [(m["time"]["first"],m["time"]["second"]) for m in meals[:2]]==
                [("食","服药"),("服药","食")]
            and [m["time"]["phase"] for m in meals[2:]]==["旦","夜"],"饮食服药先后")
    return dict(spans=spans,sharedSubjects=list(grouped.values()),unresolved=slots,meals=meals,
                proofs=[LEAN+"Original."+n for n in ("evidence","boundaries","paired_sources",
                        "shared_context","attribution","cannot_mix","time_source","order_iff")])
