"""从联合表重建三步路径，逐项核对受用语境、同文、兼候和部位。只在内存试换读法。"""
import argparse
import json
from collections import Counter, defaultdict
from itertools import combinations, product

from global_closure import accepted
from global_conflicts import legal, relevant
from global_document import load
from global_ledger import require
from global_math import BOOKS
from global_named import joined
from global_solver_trials import _audit, _solve
from global_witness import expand
from unified_inference import DATA, TOPIC, Examiner, minimal_sets, origins, routes


# 对应号、出自哪几条律、所交事实、底本锚点、适用条件。
# 每个接受端另查表。一个组内共用范围说明，不合并分项的其他含义。
SOURCES = {
    53293: ((26781,), 38031, "此名陽明也", "第181条内实等三项下的仲景阳明"),
    53294: ((26792,), 38031, "二日自止", "第184条始恶寒而二日自止的阳明"),
    53325: ((3618,), 9923, "則耳聾", "两感第三日耳聋，不强作无闻或以后仍聋"),
    53328: ((3637,), 5782, "手足躁", "肝热争当下手足躁"),
    53329: ((3650,), 23872, "頭痛", "心热争当下头痛，同时面赤无汗"),
    53330: ((3651,), 2445, "面赤", "心热争当下面赤，不外推素色和局部颧色"),
    53331: ((3652,), -721, "無汗", "心热争当下无汗，不外推丙丁或处置后"),
    53332: ((3663,), 6920, "腰痛不可用俛仰", "脾热争时只取腰痛，动作另按部位"),
    53333: ((3679,), 721, "汗出而寒", "肺热争同时见汗，按吴注另验恶寒"),
    53334: ((3789,), 721, "汗出，手熱", "肾风气至时的汗，另核口干苦渴、烦而不能食"),
    53337: ((4527,), 721, "食則汗出", "漏风这次进食时见汗，不限为全身或服药后"),
    53338: ((5763,), 9167, "故為胕腫", "积水上下溢于皮肤的胕肿，不含按之没指"),
    53340: ((22391,), 29632, "脈濇，尺之皮膚亦濇", "同次脉涩所推尺肤涩，尺肤与尺脉分开"),
    53361: ((28596,), 40073, "故知有宿食", "寸、尺、按三项得宿食，位置另给"),
    53364: ((29692,), 35513, "蝕於下部則咽乾", "狐𧌒蚀于下部所致咽干，部位取咽"),
    53375: ((39741,), 8524, "知其為寒多", "吴氏霍乱不饮水所断寒多，不能挪作别处寒多"),
    53376: ((39535,), 38743, "故自利", "湿渍脾且脾气下溜所致自利，非仅欲自利"),
    53419: ((22435,), 25157, "為適得病", "呼吸各三至合断适得病，只取现病"),
    53420: ((22498,22501), 25157, "春脈微弦曰平", "春脉两种判断病的前件分开，只取现病"),
    53421: ((22511,22514), 25157, "夏脈微鉤曰平", "夏脉两种判断病的前件分开，只取现病"),
    53422: ((22524,22527), 25157, "秋脈微毛曰平", "秋脉两种判断病的前件分开，只取现病"),
    53423: ((22537,22540), 25157, "冬脈微石曰平", "冬脉两种判断病的前件分开，只取现病"),
    53424: ((23912,), 25157, "脈之呻者，病也", "持脉时呻，只断该时有病"),
    53440: ((33071,), 45668, "是瘀血也", "第16.11条诊为瘀血，非所有产后瘀血实证"),
    53442: ((26849,), 33721, "其身必重", "第208条身重为必见，转当次实见须另立读法"),
    53443: ((26850,), 23592, "短氣", "第208条当次短气，不推脉气或少气"),
    53444: ((26851,), 1469, "腹滿而喘", "第208条当次腹满，不推少腹满、按痛或自言"),
    53445: ((26852,), 3515, "腹滿而喘", "第208条当次喘，不推程度、咳或既往"),
    53747: ((25667,27122), 38031, "屬陽明", "第97条服汤后渴或第243条食谷欲呕，保留各自例外"),
    53748: ((26798,), 38031, "至七八日", "第187条限七八日便硬的本次阳明"),
    53749: ((27112,), 38031, "日晡所發熱", "第240条烦热例所属阳明，不挪到发热前"),
    53766: ((3555,), 5556, "二日，陽明受之", "伤寒第二日阳明受病"),
    53767: ((3561,), 5565, "三日，少陽受之", "伤寒第三日少阳受病"),
    53768: ((3567,), 5574, "四日，太陰受之", "伤寒第四日太阴受病"),
    53769: ((3571,), 5580, "五日，少陰受之", "伤寒第五日少阴受病"),
    53770: ((3576,), 5587, "六日，厥陰受之", "伤寒第六日厥阴受病"),
}


def law_set(spec):
    out = set()
    for word in spec.split():
        a, _, b = word.partition("-")
        out.update(range(int(a), int(b or a) + 1))
    return out


# 对逐条核过的接收条件分组。只在列明范围内接受“同一事实即可”的弱读法。
# 这里的“当前”指病程中的相应观察节点，不将一个联合输入均摊在同一瞬间。
RECEIVERS = [
    ("现候", "只借本次这一项症候，余项仍按条文",
     """16468 16852-16853 16898-16899 16904-16908 16912 16914 17011-17012 17095-17096
        2234 23869 24379-24380 24436 24521 24569 24872 24959 24989-24990
        25183-25188 25403-25404 25581-25582 26560 26680-26681 26825 26830
        26849-26854 26964-26965 27295 27333-27336 27687-27689 28040 28073 28082
        28114-28115 28159 28294 29063-29064 29164-29165 29172 29205-29206
        29353 29439 29469 29490 29492 30150 30152 30406 30512 30738-30739
        30890 30918 30939-30940 31146 31213-31214 31322-31324 31440 31834
        31854 32087-32088 32441 32629 32999-33001 33212 33455 33585 33682 33940
        34063 35629 36254 37060-37061 37326 37328 37891 37955-37956 37958 37963
        38542 39081 39105-39106 39140-39141 39758 41427-41429 41667-41676
        43143 46102-46104 46407 46410"""),
    ("现病", "只需本次有病，不能据此增补任何特定病因、病名或预后",
     "18905 20915 22564-22574 35144-35145"),
    ("范围", "须证特定分类、主体或判法的同指，或核实本句承前条件",
     """16797-16799 17806 20172 23778 24211 24404-24405 26826 26827 29294-29295
        31342 32713-32715 32947 34003 34014 35555 36984 37933 40285 43477
        44704 46037-46042"""),
    ("病程", "须对齐原条病程节点、时段、先后或复发，不许从当前补造病史",
     """16974-16982 20298 20300 24466 25132-25138 25568-25569 25572-25574 26108
        26369 26966-26970 27690 27759-27760 27775-27776 27804-27805 28021
        28161 28465 29714-29717 31326-31327 31435-31436 31890-31891 32461 32481
        32548 33465 34061-34062 34273 34275 34277 34279 34281 39082 41737-41742 27405"""),
    ("处置", "须定位施术或用药前后及本次观察，结果不倒推实施",
     """14228 16821 16828 23320 23322 24693 24777-24778 24801-24802 24867 24941
        24991-24993 25236 26500 26800-26801 26991-26998 27072 27413-27418
        28363-28370 28538-28546 28557 30740 35593 35597 36401 38543 38548-38552
        38710 38736-38737 38746-38748 38764 38767 38774-38775"""),
    ("剂次", "方本、实际服次和观察窗均须与原条相合，方名不足",
     "24506-24507 24514 25026 25400 26273 28005 29204 29886 30263 32141 32819 33385"),
    ("方本", "只问所选方本的加减条件，不推选方、服用及疗效",
     "29374 30288 31366 31540 37924-37925 37929 37945-37946 39796-39797 39802-39803 40127 42118 42857"),
    ("汗法", "须辨主动发汗、禁后误施和自见汗出的关系，不能用所见补实施",
     "25547 25549-25552 28027 28361-28362 29171 32577 33038-33041 33054 33463"),
    ("部位", "须对齐本部位、方法、发作及程度，不能据普通所见补定",
     "16666 16913 16915 17085-17087 26855-26856 39107-39108"),
    ("异域", "另定寒多判准及所指，霍乱寒多不能单独充当此处的寒多", "5372 20228-20230"),
    ("文句", "方书主治或作者既往观察，缺项不能变成患者事实", "38200-38201 41743"),
    ("同文", "本书有平行原句，另核词义及本书接续", "20868 31641-31642"),
    ("对读", "同一受病的经脉所行，原段已有平行表述，不据此增证", "24217 24223 24228 24232 24237"),
    ("病类", "仲景两书同指的阳明病是额外条件，另核病期、人群和方后时点",
     "32864-32868 34192-34196"),
    ("诊断", "产后瘀血实证及拒按须另证，不从一般瘀血倒推", "45361-45362"),
    ("相反", "阳胜段已有汗不出而热，另核同次相反", "1003"),
    ("异读", "两本第五禁刺分开，保留原引汗大出与校读汗不出", "16909"),
]


def read_receivers():
    out = {}
    for group, note, spec in RECEIVERS:
        for dst in law_set(spec):
            require(dst not in out, ("接收律重分", dst))
            out[dst] = group, note
    return out


def inspect_routes(full, books):
    """检验原始输入上删律和目标书的两可，再用实际极小输入重算其余对照。"""
    laws = full.laws
    external = relevant(laws, full.active)[0]
    count = 0
    found = []
    for a, b, d in routes(laws, full.active):
        count += 1
        body, x = laws[a][:2]
        y = laws[b][1]
        need, q = laws[d][:2]
        seed = (set(body) | (set(need) - {y})) - {TOPIC}
        if not seed <= external or not legal(full.atoms, seed | {TOPIC}):
            continue
        require(not {abs(x), abs(y), abs(q)} & {abs(z) for z in seed} and
                len({abs(x), abs(y), abs(q)}) == 3, ("给证含答案或有环", a, b, d))
        if full.model(seed) is None:
            continue
        if any(books[k].status(seed,q) != "两可" for k in origins(laws[d])):
            continue
        if any(full.status(seed,q,j) != "两可" for j in (a,b)):
            continue
        def positive(xs):
            if q in full.forced(xs,None):
                return True
            require(full.model(xs | {-q}) is not None, ("缺反模型", a, b, d))
            return False
        cores = minimal_sets(seed, positive)
        require(len(cores) == 1, ("核验需要逐个给证处理", a, b, d))
        core, = cores
        left, right = set(body) & core, set(need) & core
        if (full.status(core,q,d) == "两可" and full.model(left) is not None and
            full.status(right,q) == "两可" and full.status(right | {y},q,b) == "必然"):
            require(full.status(core,q) == "必然" and
                    all(full.status(core-{v},q) == "两可" for v in core), ("非极小", a,b,d))
            found.append((a,b,d,core,q))
    require(count == 832 and len(found) == 759 == len({(k,q) for _,_,_,k,q in found}),
            ("全表范围改变",count,len(found)))
    return found


def refs(laws, i):
    return sorted(k for k,m in laws[i][3].items() if m & 4 and k[:2] in BOOKS)


# 受书自己已有的五段引文分项。记录引文和采纳引文两种解释分开。
QUOTES = {
    53329: ("WB00C.7@6","心热病","头痛"),
    53330: ("WB00C.7@7","心热病","面赤"),
    53331: ("WB00C.7@8","心热病","无汗"),
    53332: ("WB00C.9@7","脾热病","腰痛"),
    53333: ("WB00C.11@10","肺热病","汗出而寒"),
}


def verify_text(doc, g, found, receivers):
    laws = g["program"]["laws"]
    roots = {u["key"]:u for u in doc["research"]["locations"]}
    cited = {i for a,_,d,_,_ in found for i in (a,d)}
    items = {k for i in cited for k in refs(laws,i)}
    items.update(k for k,_,_ in QUOTES.values())
    items.update({"LS04.6@9", "JG10.65@2", "WB00C.12@24", "LS26.3@24",
                  "SW05.19@4", "SW31.48@5", "SW31.48@11", "WB00C.9@8", "JG14B.1@2",
                  "SW42.11@36","SW42.13@6","SW31.48@9","SW31.23@6","SW31.23@9","JG17B.6@1"})
    files = {"素问":"黄帝内经","灵枢":"黄帝内经","金匮要略":"伤寒杂病论","伤寒论":"伤寒杂病论",
             "难经":"难经","温病条辨":"温病条辨"}
    corpus = {v:(DATA.parents[1]/"corpus"/(v+".txt")).read_text(encoding="utf-8").splitlines()
              for v in set(files.values())}
    for k in items:
        key, n = k.split("@")
        r = roots[key]
        item = r["items"][int(n)-1]
        require(corpus[files[r["book"]]][r["line"]-1] == r["text"] and item["id"] == k and
                r["text"][item["start"]:item["end"]] == item["quote"], ("原文回指",k))
    for b,(k,subject,term) in QUOTES.items():
        link = g["citations"][k]
        f = g["formulae"][link["formula"]]
        require(link["use"] == "quotation" and f["when"] == ["and","热争"] and
                f["subject"] == ["episode",subject] and f["object"] == ["sign",term] and
                f["strength"] == "actual" and f["quantifier"] == "forall", ("转引改变",k))
    groups = defaultdict(set)
    for a,b,d,core,q in found:
        keys = refs(laws,a)
        require(len(keys)==1 and SOURCES[b][2] in roots[keys[0].split("@")[0]]["text"] and
                laws[b][:2]==[[laws[a][1]],SOURCES[b][1]], ("来源或对应变化",a,b,d))
        groups[b].add(a)
    require(groups == {b:set(row[0]) for b,row in SOURCES.items()} and
            set(receivers) == {d for _,_,d,_,_ in found}, "来源或接收律未遍历")
    dest_lines = {k.split("@")[0] for _,_,d,_,_ in found for k in refs(laws,d)}
    print("路径",len(found),"来源律",len({a for a,*_ in found}),"对应",len(groups),
          "接收律",len(receivers),"接收行",len(dest_lines),"含对读的核对分项",len(items))
    return roots


def trial(p,base,extra,book=None,exclude=()):
    """仅加入指明的试验律。保留原规则、析取、共用量和受诊者。"""
    n = len(base.laws)
    laws = base.laws + [[list(body),head,"bridge",{"trial/"+name:4}] for name,body,head in extra]
    active = [i for i in base.active if i not in exclude] + list(range(n,len(laws)))
    return Examiner(dict(p,laws=laws),active,base.fixed,base.shared,book)


def local_parallels(p,books,found):
    """不用来源书的规则。原有本书律只接通同一证据。引文仅在另采信假设下启用。"""
    tables = {"LS": [("尺部同法",[3471,31946],19449)],
              "JG": [("寸口",[40299],43774),("按之",[40300],43775),
                     ("尺中",[40301],43776),("本次宿食",[43773],40073)]}
    require(p["laws"][13768][:2] == [[19449],19448] and
            p["laws"][31632][:2] == [[2503,43774,43775,43776],43773],"平行原文前件改变")
    tables["WB"] = [(QUOTES[b][0],p["laws"][aa[0]][0],y)
                    for b,(aa,y,_,_) in SOURCES.items() if b in QUOTES]
    alt = {k:trial(p,books[k],table,k) for k,table in tables.items()}
    checked = {}
    for a,b,d,core,q in found:
        if b in (53340,53361):
            book = "LS" if b == 53340 else "JG"
            direct = 13768 if book == "LS" else 31632
            cuts = [direct, *range(len(p["laws"]),len(alt[book].laws))]
            if book == "LS":
                cuts.append(53339)
        elif b in QUOTES and "WB" in origins(p["laws"][d]):
            book = "WB"
            cuts = [len(p["laws"])+[r[0] for r in tables[book]].index(QUOTES[b][0])]
        else:
            continue
        t = alt[book]
        require(a not in t.active and b not in t.active and d in t.active and
                books[book].status(core,q) == "两可", ("本书背景改变",a,b,d))
        answer = t.status(core,q)
        require(answer in ("必然","两可"),("本书重放",a,b,d,answer))
        if answer == "必然":
            require(all(t.status(core,q,j) == "两可" for j in cuts), ("本书另有路径",a,b,d))
        checked[a,b,d] = book,answer
    print("原书已有判断或另采本书引文",dict(Counter(checked.values())))
    return checked


# 在同一观察窗口中试用。常微汗出、微盗汗须确实发生于本次，
# 不能从反复史或另一事件推得。每一项均是另立的投影或解释，分项可撤。
EXTRA = [
    ("微汗出",[36533],721),
    ("常微汗本次已见",[40010],721),
    ("微盗汗本次已见",[37128],721),
    ("汗出而寒依吴注作恶寒",[5731],33774),
    ("口干苦渴取渴",[5918],6434),
    ("烦而不能食取不能食",[5924],-5839),
    ("阳胜汗不出而热取无汗",[1465],-721),
    ("迟与数限同法同处同一次计数而相斥",[31900],-33716),
    ("第197条后件与心热争本次头痛相同",[-38118],-23872),
    ("漏风本次恶风",[7088],7549),
    ("肾风两篇同次且恶风",[7057],7549),
    ("身重难以行取身重",[5922],33721),
    ("喘咳取喘",[5726],3515),
    ("头痛不堪取头痛",[5730],23872),
]


def additional(p,full,books,found):
    """同一套附加条件应用于所有路径，不把原表无模型和加条件后无模型混计。"""
    alt = trial(p,full,EXTRA)
    n = len(full.laws)
    bad, reduced = {}, {}
    singles = Counter()
    switched = {}
    local = {k:trial(p,t,EXTRA,k) for k,t in books.items()}

    def derived(seed, masks, cut=None):
        # 原规则闭包与本次启用的附加律交替到不动点，不把公共量或任选值当证据。
        known = full.forced(seed,cut)
        while True:
            add = {EXTRA[i][2] for i in masks if known.issuperset(EXTRA[i][1])} - known
            if not add:
                return known
            known = full.forced(known | add,cut)

    for a,b,d,core,q in found:
        if alt.model(core) is not None:
            require(q in alt.forced(core,None),("失去依据",a,b,d))
            require(all(local[k].status(core,q)=="两可" for k in origins(p["laws"][d])),
                    ("仅给受书增加兼候已足",a,b,d))
            # 先找全部可省项。各项单撤后，查何种附加解释足以替代。
            gates = {}
            for x in sorted(core):
                subset = core-{x}
                if q not in alt.forced(subset,None):
                    require(alt.model(subset|{-q}) is not None, ("缺少逐撤反模型",a,b,d,x))
                    continue
                needed = [i for i in range(len(EXTRA)) if q not in alt.forced(subset,n+i)]
                require(len(needed)==1 and alt.model(subset|{-q},n+needed[0]) is not None,
                        ("需另查替代证据",a,b,d,x,needed))
                gates[x] = needed[0]
                singles[needed[0]] += 1
            if gates:
                for size in range(1,len(gates)+1):
                    for drop in combinations(gates,size):
                        require(q in derived(core-set(drop),{gates[x] for x in drop}),
                                ("兼候不能一起补入",a,b,d,drop))
                reduced[a,b,d] = gates
            # 分列、单独补回与停用三条原规则，在最强解释内再作对照。
            y = p["laws"][b][1]
            left, right = set(p["laws"][a][0]) & core, set(p["laws"][d][0]) & core
            require(alt.model(left) is not None and alt.status(right,q) == "两可" and
                    alt.status(right|{y},q,b) == "必然", ("分列或独立补回改变",a,b,d))
            for j in (a,b,d):
                state = alt.status(core,q,j)
                if state=="两可":
                    continue
                require(state=="必然" and q in derived(core,[4],j),
                        ("新增异路",a,b,d,j,state))
                if j not in switched:
                    switched[j] = trial(p,full,EXTRA,exclude=(j,))
                require(switched[j].status(core,q,n+4) == "两可",("异路未阻",j))
            continue
        # 取单一试验律已能引发冲突，且在其余试验律全开时撤去该项即有解。
        # 对固定输入、正向添加律的单调族，这就覆盖全部开关选择。
        repairs = [i for i in range(len(EXTRA)) if alt.model(core,n+i) is not None]
        require(len(repairs)==1,("需查联合触发",a,b,d,repairs))
        bad[a,b,d] = repairs[0]
    for i,rule in enumerate(EXTRA):
        rows = [(a,b,d,k) for a,b,d,k,_ in found if bad.get((a,b,d)) == i]
        if rows:
            single = trial(p,full,[rule])
        for a,b,d,k in rows:
            require(single.model(k) is None, ("未单独阻断",i,a,b,d))
        print(i+1,rule[0],"冲突",len(rows),"可撤给证",singles[i],"冲突接收律",sorted({d for _,_,d,_ in rows}))
    print("附加条件全开","相容",len(found)-len(bad),"矛盾",len(bad))
    print("给证可减",len(reduced),"可撤项数分布",dict(Counter(map(len,reduced.values()))),
          "异路下可撤原律",sorted(switched))
    require(set(switched)=={3789,53334,33455}, "异路改变")
    return bad,reduced


def together(g,full,found,bad):
    """保留原有全部赋值及同一套共用量。逐行重放兼候全开时的正反见证。"""
    cols,sel,run = expand(g,"joint")
    t = trial(sel,full,EXTRA)
    book = dict(sel,laws=t.laws)
    rows = run["model"] + [sorted(k | full.fixed | {TOPIC}) for _,_,_,k,_ in found]
    plan = _solve(book,t.active,rows)
    _audit(book,t.active,dict(plan,inputs=rows))
    require(len(cols)==10134 and
            {r["input"] for r in plan["bad"]} ==
            {len(cols)+j for j,(a,b,d,_,_) in enumerate(found) if (a,b,d) in bad},
            "共存时反例范围改变")
    require(all(not v or {x for x in v if abs(x) in full.shared}==full.fixed for v in plan["model"]),
            "共用量发生变化")
    diff = [(cols[j],sorted(set(v)-set(old))) for j,(old,v) in
            enumerate(zip(run["model"],plan["model"])) if set(old)!=set(v)]
    print("旧列全部保留",len(cols),"新增相容路径列",len(found)-len(bad),"旧输入号及新增有号值",diff)


def body_sites(p,full):
    """两条受用律保留在同一列。把无部位 6937 还原为腰、项两个实参。"""
    n = len(p["atoms"])
    for i,body,head in ((17087,[6920,6937],24064),(17092,[6937,24075],24074)):
        require(p["laws"][i][:2] == [body,head], ("部位在原表已有变化",i))
    scoped = dict(p,atoms=p["atoms"] + [["observed_on",["site",s],"不可俯仰"] for s in ("腰","项")])
    require(all(x not in p["atoms"] for x in scoped["atoms"][n:]),"须复用已有部位键")
    old = trial(p,full,[("不分部位",[5712],6937)])
    sep = trial(scoped,full,[("只取腰部活动受限",[5712],n),
        ("腰部接收",[6920,n],24064),("项部接收",[24075,n+1],24074)],exclude=(17087,17092))
    wrong = Counter()
    for heat,waist,neck,lower,upper in product((False,True),repeat=5):
        seed = ({5706,5713} if heat else set()) | ({6920} if waist else set()) | ({24075} if neck else set())
        split = seed | ({n} if lower else set()) | ({n+1} if upper else set())
        merged = seed | ({6937} if lower or upper else set())
        for i,q in enumerate((24064,24074)):
            pain = (waist or heat,neck)[i]
            true = pain and (lower or heat,upper)[i]
            approx = pain and (lower or upper or heat)
            require(sep.status(split,q)==("必然" if true else "两可") and
                    old.status(merged,q)==("必然" if approx else "两可"), ("部位",q,split))
            if approx and not true:
                wrong[q] += 1
    key = {5706,5713,24075}
    require(sep.status(key|{-(n+1)},24064)=="必然" and sep.status(key|{-(n+1)},24074)=="两可"
            and sep.model(key|{-n}) is None and old.model(key|{-6937}) is None, "明确否定的范围")
    print("分部对照",32,"逐支多推",dict(wrong),"腰限且项明否可立")


def intervention(p,full,found):
    """第14.18条，另试把“当发汗乃愈”限于实施后已见汗出的一支。"""
    body,q = p["laws"][32577][:2]
    require(body==[721,45000,45002] and q==45003 and
            p["laws"][32576][:2]==[[45000,45002],33854] and
            p["atoms"][34973]==["observed","induced_sweating"],"发汗试验前提变化")
    guarded = trial(p,full,[("发汗后有汗",[*body,34973],q)],exclude=(32577,))
    rows = [k for _,_,d,k,_ in found if d==32577]
    for k in rows:
        require(guarded.status(k,33854)=="必然" and guarded.status(k,q)=="两可" and
                guarded.status(k|{-34973},q)=="两可" and guarded.status(k|{34973},q)=="必然",
                ("所见不能代施法",sorted(k)))
    print("第14.18条",len(rows),"保留当发汗，撤实施后转归两可")


def classify(row,receivers,local,bad,reduced):
    a,b,d,_,_ = row
    key = a,b,d
    group = receivers[d][0]
    if key in bad:
        return "兼候相反"
    if key in reduced:
        return "原给证可减"
    if key in local:
        return "受书转引" if local[key][0] == "WB" else "受书同文"
    if b in (53375,53440,53442):
        return "诊断或预断待证"
    if group in ("现候","现病","方本"):
        return group
    return "另须条件"


def report(p,found,receivers,roots,local,bad,reduced,detail):
    require(set(local).isdisjoint(set(bad)|set(reduced)) and set(bad).isdisjoint(reduced) and
            all(v=="必然" for _,v in local.values()), "分组重叠或备选路径未核实")
    counts,groups = Counter(),defaultdict(Counter)
    def cite(i):
        keys = refs(p["laws"],i)
        rows = []
        for key in sorted({k.split("@")[0] for k in keys}):
            r = roots[key]
            ids = [k for k in keys if k.startswith(key+"@")]
            rows.append({"分书":r["book"],"篇":r["chapter"],"条":r["clause"],"行":r["line"],"分项":ids})
        return rows
    for row in found:
        a,b,d,k,q = row
        key = a,b,d
        kind = classify(row,receivers,local,bad,reduced)
        groups[b][kind] += 1
        counts[kind] += 1
        if detail:
            result = dict(规则=key,来源=cite(a),接收=cite(d),极小给证=sorted(k),所交=SOURCES[b][1],
                          有号目标=q,来源限定=SOURCES[b][3],接收分组=receivers[d],结论=kind,
                          阻断开关=bad[key]+1 if key in bad else None,
                          可撤项及开关=[[x,i+1] for x,i in reduced.get(key,{}).items()],
                          本书对照=local.get(key))
            print(json.dumps(result,ensure_ascii=False,separators=(",",":")))
    selected = [r for r in found if classify(r,receivers,local,bad,reduced) in ("现候","现病","方本")]
    print("分列",dict(counts))
    print("同指候选",len(selected),"不同给证",len({r[3] for r in selected}),
          "不同有号目标",len({r[4] for r in selected}))
    require(len(selected)==209 and len({r[4] for r in selected})==122, "同指候选范围改变")
    print("各对应",[(b,sum(g.values()),sum(g[h] for h in ("现候","现病","方本"))) for b,g in sorted(groups.items())])
    print("余下各接收范围",dict(Counter(receivers[r[2]][0] for r in found
              if classify(r,receivers,local,bad,reduced)=="另须条件")))
    require(len(local)==67 and len(bad)==43 and len(reduced)==40,"同指解释范围发生变化")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--detail",action="store_true",help="逐路径列出两端分项、极小给证和所需条件")
    args = parser.parse_args()
    doc = load(DATA)
    g = joined(doc["global"])
    p = g["program"]
    active = list(accepted(p["laws"],"joint"))
    fixed = set(g["clinical"]["profiles"]["joint"]["common"])
    shared = set(g["instantiation"]["shared_atoms"])
    require(len(active) == 53382 and len(fixed) == 34 and active == g["profiles"]["joint"]["active"],
            "联合配置或公共量变化")
    full = Examiner(p,active,fixed,shared)
    books = {b:Examiner(p,list(accepted(p["laws"],"joint",{b})),fixed,shared,b) for b in BOOKS}
    found = inspect_routes(full,books)
    receivers = read_receivers()
    roots = verify_text(doc,g,found,receivers)
    local = local_parallels(p,books,found)
    bad,reduced = additional(p,full,books,found)
    together(g,full,found,bad)
    body_sites(p,full)
    intervention(p,full,found)
    report(p,found,receivers,roots,local,bad,reduced,args.detail)


if __name__ == "__main__":
    main()
