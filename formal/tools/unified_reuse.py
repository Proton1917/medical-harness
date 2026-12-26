"""据项目正文重建跨分书的平行位置并复核转用试验。只读。表末三栏为校读意见。"""
import argparse
import csv
from collections import Counter, defaultdict
from itertools import product
import re
import unicodedata

from global_conflicts import legal, relevant
from global_ledger import require
from global_named import joined
from global_witness import check_expanded, expand
from outline import ROOT, number
from unified_citations import locations
from unified_inference import DATA, TOPIC, Examiner, accepted, load

REGISTER = ROOT / "docs/统一理论/平行条文.tsv"
FIELDS = ("号", "甲键", "甲书篇条", "甲行", "甲短引", "甲分项", "甲归属", "甲方题",
          "乙键", "乙书篇条", "乙行", "乙短引", "乙分项", "乙归属", "乙方题",
          "最长", "对齐段（甲始末/乙始末）", "两行共用直律", "甲方文摘项", "乙方文摘项",
          "证据", "比较", "核读范围及差异")
KINDS = ("明引", "转述", "互参", "方文", "未定")
EFFECTS = ("同断", "增省", "异读", "异域", "片语", "存疑")


def offsets(row, text):
    """返回检索串每一字在原行的坐标。检索串绝不用作引文。"""
    raw = row["text"]
    start = len(raw) - len(re.sub(r"^〔[0-9.]+〕", "", raw))
    ix = [j for j in range(start, len(raw)) if not raw[j].isspace()
          and not unicodedata.category(raw[j]).startswith("P")]
    require(text == "".join(raw[j] for j in ix), ("检索串有变", row["key"]))
    return ix


def parallels(rows):
    """与原先按分书建索引互校，这里逐行在已读的各书中找全部极大段。"""
    index = defaultdict(list)
    blocks = defaultdict(list)
    for key, b in rows.items():
        for j in range(len(b)-7):
            gram = b[j:j+8]
            for ref, i in index[gram]:
                if key[:2] == ref[:2]:
                    continue
                a = rows[ref]
                if i and j and a[i-1] == b[j-1]:
                    continue
                n = 8
                while i+n < len(a) and j+n < len(b) and a[i+n] == b[j+n]:
                    n += 1
                blocks[ref, key].append((n, i, j))
            index[gram].append((key, j))
    return blocks


def serial(nums):
    """分项号按相邻范围缩写。"""
    result = []
    for n in sorted(nums):
        if result and result[-1][1]+1 == n:
            result[-1][1] = n
        else:
            result.append([n, n])
    return ",".join(str(i) if i == j else f"{i}-{j}" for i, j in result) or "—"


def formula(row):
    if not any(x["layer"] == "方文" for x in row["items"]):
        return "—"
    x = row["items"][0]
    return x["object"] if x["relation"] in ("题名", "方名") else x["subject"]


def preparation(row):
    """摘录行内已切分的方文。各次用量带回条件，异读、注语不替换底本。"""
    if formula(row)=="—":
        return "—"
    groups = defaultdict(list)
    for x in row["items"]:
        rel=x["relation"]
        if x["layer"]!="方文" or rel not in ("列药","组成","列味数","明列味数","列数",
                "用水","用水量","先煮","煎取","煎取量","煮取量","再取量","再煎取量",
                "服量","每服","服次","频次","每日","停服条件","续服","分服","加量"):
            continue
        cond = list(x["conditions"]) + ["除"+v for v in x["exceptions"]]
        if x["time"]:
            cond.append(x["time"])
        value=x["object"]
        if cond:
            value+="（"+"、".join(cond)+"）"
        groups[rel].append(value)
    return " ".join(k+"="+"、".join(v) for k,v in groups.items()) or "—"


def counts(doc, table):
    """只以明列数为准。不用命中字数、药名数量或方题推算味数。"""
    raw = {}
    for row in doc["research"]["locations"]:
        if row["key"][:2] not in ("SH","JG"):
            continue
        vals=[i["object"] for i in row["items"] if i["layer"]=="方文" and
              i["relation"] in ("列味数","列数","明列味数")]
        if len(vals)==1 and re.fullmatch(r"[〇一二三四五六七八九十]+味|[0-9]+",vals[0]):
            raw[row["key"]]=int(vals[0]) if vals[0].isdigit() else number(vals[0][:-1])
    pairs=[r for r in table if r[1] in raw and r[8] in raw]
    print("两侧明列味数",len(pairs),"异数",sum(raw[r[1]]!=raw[r[8]] for r in pairs),
          "同数异方题",sum(raw[r[1]]==raw[r[8]] and r[7]!=r[14] for r in pairs))


def position(row, spans):
    title = row["book"] + "·" + row["chapter"]
    if row["clause"] is not None:
        title += "〔" + str(row["clause"]) + "〕"
    hits = [x for x in row["items"] if any(x["start"] < end and x["end"] > start
            for start, end in spans)]
    start, end = spans[0]
    excerpt = row["text"][start:min(start+22, end)]
    who = list(dict.fromkeys(x["layer"]+"·"+x["speaker"] for x in hits))
    return [row["key"], title, str(row["line"]), excerpt,
            serial({int(x["id"].split("@")[1]) for x in hits}), "、".join(who) or "—", formula(row)]


def direct(row, laws, active):
    return {j for j in active.get(row["key"], ()) if laws[j][2] == "direct"}


def catalogue(doc, g):
    rows, items = locations(doc)
    records = {r["key"]:r for r in doc["research"]["locations"] if r["key"] in rows}
    require(set(g["citations"]) == set(items), "分项来源不全")
    laws = g["program"]["laws"]
    active = defaultdict(set)
    for j in g["profiles"]["joint"]["active"]:
        for key, mask in laws[j][3].items():
            if mask & 4 and key in items:
                active[key.split("@")[0]].add(j)
    matches = parallels(rows)
    order = sorted(matches, key=lambda ab: (ab[0][:2], ab[1][:2], -max(matches[ab])[0],
                                             records[ab[0]]["line"], records[ab[1]]["line"]))
    ix = {q:offsets(records[q], rows[q]) for q in {k for pair in matches for k in pair}}
    for number, (x, y) in enumerate(order, 1):
        parts = sorted(matches[x,y], reverse=True)
        left = [(ix[x][i], ix[x][i+n-1]+1) for n,i,j in parts]
        right = [(ix[y][j], ix[y][j+n-1]+1) for n,i,j in parts]
        spans = " ".join(f"{a}-{b}/{c}-{d}" for (a,b),(c,d) in zip(left,right))
        common = direct(records[x], laws, active) & direct(records[y], laws, active)
        yield ([str(number)] + position(records[x], left) + position(records[y], right) +
               [str(parts[0][0]), spans, serial(common),
                preparation(records[x]), preparation(records[y])])


def check_table(doc, g, rownum=None):
    with REGISTER.open(encoding="utf-8", newline="") as f:
        reader = csv.reader(f, delimiter="\t")
        require(tuple(next(reader)) == FIELDS, "表头变化")
        table = list(reader)
    expected = list(catalogue(doc,g))
    require(len(table) == len(expected) == 1875, "平行条文数变化")
    for actual, base in zip(table,expected):
        require(len(actual)==len(FIELDS) and actual[:-3]==base, ("定位有变",base[0]))
        source, effect, note = actual[-3:]
        require(source in KINDS and effect in EFFECTS and note, ("核读栏缺失",base[0]))
    print("行对", {n:sum(int(r[15])>=n for r in table) for n in (8,12,16,24)},
          "对齐段",sum(len(r[16].split()) for r in table),
          "涉及正文行",len({r[i] for r in table for i in (1,8)}))
    print("证据",dict(Counter(r[-3] for r in table)), "比较",dict(Counter(r[-2] for r in table)))
    print("有共用直律的行对",sum(r[17]!="—" for r in table),
          "伤寒金匮双方有方文层",sum(r[1][:2]=="SH" and r[8][:2]=="JG" and
          r[7]!="—" and r[14]!="—" for r in table))
    counts(doc,table)
    if rownum is None:
        return
    require(1<=rownum<=len(table),"行对号须在1至1875之间")
    line = table[rownum-1]
    print(*line)
    records = {r["key"]:r for r in doc["research"]["locations"]}
    for q in (line[1], line[8]):
        print(q,records[q]["text"])
        for x in records[q]["items"]:
            c = g["citations"][x["id"]]
            print(x["id"], x["quote"], x["layer"], x["speaker"], x["subject"],
                  x["relation"], x["object"], x["mode"], x["conditions"], x["exceptions"],
                  x["time"], c["use"], c.get("laws", []))


def shared_text(doc, g, full, detail):
    """一条律被两行共同支持，按实际出处遮去一处、两处或整律。"""
    keys = {key: set() for key in (r["key"] for r in doc["research"]["locations"])}
    for j in full.active:
        body, head, role, refs = full.laws[j]
        if role == "direct":
            for key, mask in refs.items():
                if mask&4 and key in g["citations"]:
                    keys[key.split("@")[0]].add(j)
    ext = relevant(full.laws, full.active)[0]
    results = Counter()
    pairs, shared = set(), set()
    directions = Counter()
    different, heads = set(), set()
    def transfer(removed, other):
        need=set(full.laws[removed][0]) | {TOPIC}
        want=set(full.laws[other][0])
        require(need<=ext and legal(full.atoms,need) and full.model(need) is not None,
                ("前件不可直接同给",removed))
        # 两边待比的直律均停用。若不能向前推出全部接收前件，须有一项能明否。
        tab=subtable(full,{removed,other})
        missing=want-tab.forced(need,None)
        if not missing:
            return None
        for a in sorted(missing):
            if tab.model(need|{-a}) is not None:
                return -a
        raise ValueError(("缺区分见证",removed,other))
    with REGISTER.open(encoding="utf-8", newline="") as f:
        for row in csv.DictReader(f, delimiter="\t"):
            x, y = row["甲键"], row["乙键"]
            for i,j in product(sorted(keys[x]),sorted(keys[y])):
                target=full.laws[i][1]
                if i==j or not target or target!=full.laws[j][1]:
                    continue
                a,b=transfer(i,j),transfer(j,i)
                directions[a is None,b is None]+=1
                different.add((x,y))
                heads.add(target)
                if detail:
                    print("同后件",x,y,i,j,target,"甲至乙、乙至甲的可明否项",
                          a if a is not None else "全得",b if b is not None else "全得")
            for j in sorted(keys[x] & keys[y]):
                pairs.add((x,y))
                shared.add(j)
                b, h, role, refs = full.laws[j]
                sites = {k.split("@")[0] for k,m in refs.items() if m&4}
                require(sites - {x} and sites - {y}, ("单撤影响共用律",j))
                seed = set(b) | {TOPIC}
                if not h or not seed<=ext or not legal(full.atoms,seed) or abs(h) in {abs(v) for v in seed}:
                    status = "域外或已给"
                elif full.model(seed) is None:
                    status = "同诊受阻"
                else:
                    require(full.status(seed,h)=="必然", ("未推出直律",j))
                    status = full.status(seed,h,j)
                more = bool(sites-{x,y})
                results[more,status] += 1
                if detail:
                    print("共用", x, y, j, "其余位置", sorted(sites-{x,y}),
                          "整律撤后",status, "前件",sorted(seed),"结论",h)
    require(len(shared)==84 and results=={(False,"两可"):71,(True,"两可"):27}, "出处遮去试验有变")
    print("共用直律",len(pairs),"对",len(shared),"条",sum(results.values()),
          "次（有无其他位置，撤律后）",dict(results))
    print("同后件异律",len(different),"对",len(heads),"后件",sum(directions.values()),
          "次（甲至乙，乙至甲）",dict(directions))
    require(directions=={(False,False):178,(True,False):15,(False,True):1,(True,True):3},
            "同后件转用变化")


# 同次同一受诊者。两个称名出处、四个表现、一个复合观察的三个投影分别开关。
# 顺序依次为 d,e,s,c,h,t,b,p,w。身热的两条候选途径都落在原有 3848。
HEAT = (
    ((34995,34994),35001), ((34995,41202),35001),
    ((34995,34996),721), ((34995,34997),33774),
    ((34995,34998),3848), ((34995,34999),6434),
    ((35001,35002),3848), ((35001,35002),4203), ((35001,35002),33721),
)
HEAT_INPUT = {34995,34208,35002}
TARGETS = (41203,41227)

# 分别核“日晡所剧”，“身有微热”“脉沉迟”，口燥但欲漱，呕而发热。
# 末组另设同一次饮水、则吐按即吐读的时间要求。
ADDED = (
    ("风湿", ((34120,34988,34989),41039)),
    ("身微热", ((38383,34916),45910)),
    ("脉沉迟", ((38383,36009),46118)),
    ("漱水", ((37543,38128,38129),45644)),
    ("呕者", ((2971,34120),45822)),
    ("饮水者", ((34862,36254),44687)),
    ("水入即吐", ((34862,36254),44690)),
)


def extend(program, links):
    extra = [[sorted(set(inputs)|{TOPIC}),out,"bridge",{f"trial/reuse/{j}":4}]
             for j,(inputs,out) in enumerate(links)]
    return dict(program, laws=program["laws"]+extra)


def trial(program, fixed, shared):
    return Examiner(program,list(accepted(program["laws"],"joint")),fixed,shared)


def all_columns(g, program, full):
    """旧模型有变化时，整列保留其旧值，再补入必要的新值。"""
    from global_solver_trials import _audit
    cols, sel, run = expand(g,"joint")
    models = run["model"]
    first = len(g["program"]["laws"])
    changed = []
    for i, model in enumerate(models):
        old = set(model)
        if any(old.issuperset(b) and h not in old for b,h,_,_ in full.laws[first:]):
            new = full.model(old)
            require(new is not None and old <= new, ("规定输入不能扩充",cols[i]))
            changed.append((cols[i], sorted(new-old)))
            models[i]=sorted(new)
    _audit(program, full.active, dict(inputs=sel["inputs"], model=models, bad=[]))
    require(all({x for x in row if abs(x) in full.shared}==full.fixed for row in models),
            "共用量漂移")
    print("规定列", len(cols), "生效律",len(full.active), "有号取值",sum(map(len,models)),
          "新增",changed[:15], "变动列数",len(changed))
    return changed


def subtable(full, disabled):
    """关闭几个独立的正向开关，保留全部既有析取和同一组共用量。"""
    from collections import ChainMap
    from copy import copy
    tab = copy(full)
    require(all(full.laws[j][2] in ("bridge","direct") and full.laws[j][1] for j in disabled),
            "只准关闭正向律")
    affected = {a for j in disabled for a in full.laws[j][0]}
    tab.fan = ChainMap({a:[j for j in full.fan[a] if j not in disabled] for a in affected},
                       full.fan)
    tab.adjusted = {}
    return tab


def mask_trials(full, first, detail):
    stats = Counter()
    separate = 0
    minimal = [[],[],[]]
    for bits in product((False,True),repeat=len(HEAT)):
        d,e,s,c,h,t,b,p,w = bits
        known = d or e
        hot = h or (known and b)
        pred = s and c and hot and t, known and hot and p and w
        separate += s and c and h and t and known and b and p and w
        on = {i for i,bit in enumerate(bits) if bit}
        tab = subtable(full,{first+i for i,bit in enumerate(bits) if not bit})
        # 除两处所主方外，核第三处吴氏许可。先核联合赋值，再核正向推导。
        three = (*pred, known)
        actual = []
        for values in product((False,True), repeat=3):
            seed = HEAT_INPUT | {q if v else -q for q,v in zip((*TARGETS, 51088),values)}
            if tab.model(seed) is not None:
                actual.append(values)
        expect = [v for v in product((False,True),repeat=3)
                  if all(not a or b for a,b in zip(three,v))]
        forced = tab.forced(HEAT_INPUT,None)
        require(actual==expect and three==tuple(q in forced for q in (*TARGETS,51088)),
                ("三个问题的联合答案有变",bits,actual,expect))
        stats[pred] += 1
        for group,yes in zip(minimal,(*pred,all(pred))):
            if yes and not any(m<=on for m in group):
                group.append(on)
        if detail:
            print("中暍", "".join("deschtbpw"[i] for i in sorted(on)),pred,actual)
    for group in minimal:
        require(all(not a<b for a in group for b in group), "多报极小组")
    print("中暍开关",dict(stats),"极小组",
          [["".join("deschtbpw"[i] for i in sorted(m)) for m in group] for group in minimal])
    print("分开身热两支各自使用时，两项同时有据", separate)
    require(separate==3 and stats=={(False,False):405,(True,False):35,(False,True):63,(True,True):9} and
            list(map(len,minimal))==[3,4,4], "开关范围有变")
    # 仅撤对应文字支撑的用途，不把另一条主张的缺失当作否定。
    for cut, result in (({24410,24411,24412,24413,24414},"011"),
                        ({29468,29469},"011"), ({24410,29468},"100"),
                        ({29492},"101"), ({36935},"110")):
        tab = subtable(full,cut)
        got = [tab.status(HEAT_INPUT,q) for q in (*TARGETS,51088)]
        require(got==["必然" if i=="1" else "两可" for i in result],("撤出处",cut))
        print("撤出处",sorted(cut),got)


def changes(full, plus, first, detail):
    # 原输入，目标，接收律，本例不可少的单边开关。另核两条来源可替代的中暍例。
    examples = (
        ({34995},41203,29469,{2,3,4,5}),
        ({34208,35001,35002},41227,29492,{6,7,8}),
        (HEAT_INPUT,41227,29492,{7,8}),
        ({34120,34988,34989},41043,29330,{9}),
        ({35651,38383,39586,34916,36009},46120,33466,{10,11}),
        ({-1469,6807,-8955,37543,38128,38129,45642,45643,45645,45655},45656,33065,{12}),
        ({2971,34120},45928,33293,{13}),
        ({34862,36254},44689,32331,{14,15}),
        ({34862,36254},44691,32332,{14,15}),
    )
    ext = relevant(full.laws, full.active)[0]
    n = 0
    for seed,q,j,needed in examples:
        body,head,_,refs=full.laws[j]
        require(q==head and q not in seed and seed<=ext and legal(full.atoms,seed|{TOPIC}),
                ("不准给入",j))
        require(full.status(seed,q)=="两可" and plus.status(seed,q)=="必然" and
                plus.status(seed,q,j)=="两可", ("转用无增益或已有他证",j))
        require(all(plus.status(seed-{x},q)=="两可" for x in seed),("给证非极小",j))
        require({k-first for k in range(first,len(plus.laws)) if plus.status(seed,q,k)=="两可"}
                ==needed,("对应可替代性发生变化",j))
        # 完整补给接收条件，区分原书已有判断与跨书补前件所得。
        require(full.status(set(body),q)=="必然" and plus.status(set(),q)=="两可",j)
        for k in needed:
            supplied=plus.laws[first+k][1]
            require(plus.status(seed|{supplied},q,first+k)=="必然", ("补回未恢复",k))
        n+=len(seed)
        print("转用",sorted(seed),q,j,"不可少的单边",sorted(needed))
        if detail:
            for tab,label in ((full,"原"),(plus,"加")):
                for v in (q,-q):
                    w=tab.model(seed|{v})
                    print(label,v, "反证" if w is None else sorted(w-tab.fixed))
    for a in (721,3848,6434,33774,4203,33721):
        seed = HEAT_INPUT|{-a}
        require(-a in ext and legal(full.atoms,seed|{TOPIC}) and
                full.model(seed) is not None and plus.model(seed) is None, ("同诊明否",a))
    # 同文而后行有不同的时间表示。未录同病程时间键不等于已明确不在其后。
    treated={32231,35651,39620,39623}
    require(full.status(treated,39622)=="必然" and full.status(treated,39622,28058)=="两可"
            and full.status(treated|{39626},39622,28058)=="必然","温里后攻表")
    require(all(plus.status({34862,36254},q)=="两可" for q in (36250,36206))
            and plus.status({37543,38128,38129},45656)=="两可"
            and plus.status({34995},41227)=="两可","共句跨越附加前件")
    print("转用合计",len(examples),"逐撤输入",n,"同诊明否",6,"时点对照通过")


def mistakes(program, full):
    # 反事实替换。用原有限表同一列中的原子，不作词典扩充。
    rows = [
        ({36423,33262},((36423,),36412),25545,36413),
        ({1469,24128},((1469,24128),43506),31407,36629),
        ({5798,5799,5811},((5798,5811),5804),3729,5803),
        ({5808,5809,5804},((5808,5804),5811),3732,5810),
        ({15552},((15552,),15390),10807,15391),
        ({44537,-6434},((44537,-6434),44547),32218,44546),
        ({35651,38383,39586,45910,46118},((46120,),39587),None,39587),
    ]
    ext=relevant(full.laws,full.active)[0]
    for seed,edge,j,q in rows:
        alt=trial(extend(program,[edge]), full.fixed, full.shared)
        require(seed<=ext and legal(full.atoms,seed|{TOPIC}) and full.status(seed,q)=="两可"
                and alt.status(seed,q)=="必然" and alt.status(seed,q,len(full.laws))=="两可"
                and alt.status(seed,q,33466 if j is None else j)=="两可", ("误接对照",q))
        print("误接",sorted(seed),edge,"误得",q)
    require(full.status({15552},15554)=="必然" and full.status({15552},15542)=="两可"
            and full.status({15536,15541},15542)=="必然", "燥湿佐法对照")
    # 只切换弦脉首字，不动后文数弦。43714 在原读用，另两次作为诊断探针。
    alt=Examiner(program, sorted((set(full.active)-{31579})|{31578}),full.fixed,full.shared)
    for x in (43714,43715):
        seed={34144,x}
        require([t.status(seed,43713) for t in (full,alt)]==
                (["必然","两可"] if x==43715 else ["两可","必然"]), "弦脉异读")
        require(alt.status(seed,43718)=="两可" and full.status(seed,43718)=="两可",
                "错接后文数弦")


def localized(program, full, g):
    """只把称名送入 2.27 的本题所主及三项拆读。局部量消去后不用增加原子。"""
    selected=(*HEAT[6:],program["laws"][29492][:2])
    links=list(HEAT[2:])+[edge for _,edge in ADDED]
    base=len(program["laws"])+len(links)
    extra=[]
    for (name,alias),(body,out) in product(HEAT[:2],selected):
        require(alias in body, "局部代入失去接收前件")
        extra.append((sorted((set(body)-{alias})|set(name)),out))
    narrow=extend(program,links+extra)
    tab=trial(narrow,full.fixed,full.shared)
    change=all_columns(g,narrow,tab)
    require(change==[(10852,[721,3848,6434,33774,41203])],("局部代入规定列",change))
    for values in product((False,True),repeat=3):
        seed=HEAT_INPUT|{x if v else -x for v,x in zip(values,(*TARGETS,51088))}
        require((tab.model(seed) is not None)==all(values[:2]),("局部答案变动",values))
    require(all(tab.status(HEAT_INPUT,q)=="必然" for q in TARGETS) and
            all(tab.status(HEAT_INPUT,q)=="两可" for q in (35001,*range(35004,35012),51088))
            and tab.status({35001},51088)=="必然","局部代入越界")
    # 撤掉接收律也要撤它的两条局部展开，不能把同一依据重算成独立证据。
    cut=subtable(tab,{29492,base+3,base+7})
    require(cut.status(HEAT_INPUT,41227)=="两可" and
            tab.status(HEAT_INPUT,41203,29469)=="两可", "重复使用所主")
    for j in (24410,29468):
        require(tab.status(HEAT_INPUT,41227,j)=="必然","另一处称名应仍有效")
    require(subtable(tab,{24410,29468}).status(HEAT_INPUT,41227)=="两可",
            "两处均撤后仍转用")
    print("局部代入，两项所主均得，吴氏许可两可，独立给太阳中暍后许可仍必然")


def same_decision(program, full, g):
    """只对方本354和东垣方许可假设同用法、同次终局决策并相斥。"""
    cases = [({27304,51104}, 51144,36983), ({-721,36198,51104},51145,36984)]
    denial = [[sorted(seed|{TOPIC,51088,stop}),0,"denial",{f"trial/reuse/{j}":4}]
              for seed,stop,j in cases]
    def make(edges, reject):
        candidate=extend(program,edges)
        if reject:
            candidate["laws"] += denial
        return candidate,trial(candidate,full.fixed,full.shared)
    ext=relevant(full.laws,full.active)[0]
    first=len(program["laws"])
    count=0
    for i,links in enumerate(((),HEAT[:1],HEAT[1:2],HEAT[:2])):
        _,bare=make(links,False)
        p,both=make(links,True)
        if i==3:
            all_columns(g,p,both)
        for extras,stop,ban in cases:
            for label in (34995,35001):
                seed=extras|{label}
                hit=bool(links) or label==35001
                require(seed<=ext and legal(full.atoms,seed|{TOPIC}) and bare.status(seed,stop)=="必然"
                        and bare.status(seed,51088)==("必然" if hit else "两可")
                        and (both.model(seed) is None)==hit, ("许可与禁止",seed,links))
                if not hit:
                    require(both.status(seed,51088)=="排除", "有禁令但许可未排除")
                    continue
                count+=1
                require(all(both.model(seed-{x}) is not None for x in seed) and
                        all(both.model(seed,j) is not None for j in (36935,ban)),
                        ("未恢复可满足性",seed))
                if label==34995:
                    require(subtable(both,set(range(first,first+len(links)))).model(seed) is not None,
                            "称名另有来路")
                    for j,edge in enumerate(links):
                        name = 24410 if edge==HEAT[0] else 29468
                        for law in (first+j,name):
                            require((both.model(seed,law) is None)==(i==3),("可替代出处",law))
    print("方本354，16组给证与称名配置，各验开关相斥，增设相斥后无解",count)
    require(count==14,"对照配置变化")


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--row",type=int,help="列出行对、两行完整分项及引文用途")
    parser.add_argument("--detail",action="store_true",help="列出所有共用律与中暍开关")
    parser.add_argument("--table",action="store_true",help="只核定位表")
    args=parser.parse_args()
    doc=load(DATA)
    g=joined(doc["global"])
    check_table(doc,g,args.row)
    if args.table or args.row is not None:
        return
    program=g["program"]
    fixed=set(g["clinical"]["profiles"]["joint"]["common"])
    shared=set(g["instantiation"]["shared_atoms"])
    full=trial(program,fixed,shared)
    require(len(full.active)==53382 and full.active==g["profiles"]["joint"]["active"] and
            len(fixed)==34 and check_expanded(g,"joint")==398458,"联合版本变化")
    shared_text(doc,g,full,args.detail)
    alt=extend(program,HEAT+tuple(e for _,e in ADDED))
    plus=trial(alt,fixed,shared)
    delta = all_columns(g,alt,plus)
    require(len(delta)==1 and delta[0][0]==10852 and len(delta[0][1])==15,
            "规定列变化范围不同")
    first=len(program["laws"])
    mask_trials(plus,first,args.detail)
    changes(full,plus,first,args.detail)
    mistakes(program,full)
    localized(program,full,g)
    same_decision(program,full,g)


if __name__=="__main__":
    main()
