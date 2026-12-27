"""同一脏名在起病、相乘和受邪诸问中的用法。只读底本、留存注本及既有对应。"""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import re
import csv
from outline import FORMAL as formal, ROOT
from unified_courses import lingshu, nanjing, require
from unified_reference import READ, span


@lru_cache(None)
def lines(path):
    return path.read_text(encoding="utf-8").splitlines()


def sources():
    names = dict(SW="黄帝内经", LS="黄帝内经", NJ="难经", JG="伤寒杂病论", SH="伤寒杂病论", WB="温病条辨")
    index = {x[0]: x for x in (row.split("\t") for row in lines(formal / "outline.tsv"))}

    def find(key, *quotes):
        _, _, n, _, _, _, prefix = index[key]
        row = lines((ROOT / "corpus") / (names[key[:2]] + ".txt"))[int(n)-1]
        require(row.startswith(prefix) and all(q in row for q in quotes), (key, quotes))
        return row

    # 不将同一条里的多个解释用途当作独立见证。
    cases = {
        40565: {"脾受肝之邪": ("JG01A.2", "四季脾旺不受邪，即勿補之"),
                "心本脏": ("WB01G.17", "心不受邪，受邪則死，瘧邪始受在肺，逆傳心包絡。")},
        42052: {"筋": ("JG05.26", "味酸則傷筋，筋傷則緩"), "骨": ("JG05.26", "鹹則傷骨，骨傷則痿"),
                "中焦": ("WB06C.8", "中焦受傷，無以散精氣", "無以行悍氣，而衛氣亦餒")},
        6937: {"腰": ("LS26.3", "腰痛，痛上寒，取足太陽陽明。痛上熱，取足厥陰。不可以俛仰，取足少陽。"),
               "项": ("LS26.3", "項痛不可俛仰，刺足太陽。")},
        30960: {"疟中气行": ("LS78.10", "其道遠，其氣深，其行遲，不能日作"),
                "病人行走": ("SH02.7", "行遲者，表強也；坐而伏者，短氣也；")}}
    seen = set()
    for old, roles in cases.items():
        word, mapping = READ[old]
        require(roles.keys() == mapping.keys(), old)
        for role, at in roles.items():
            find(*at)
            used = set(span(mapping[role]))
            require(used and not seen.intersection(used), (old, role))
            seen.update(used)
            print(old, word, role, "原律", sorted(used))
    require(len(seen) == 14, "受事涉及的原律变动")
    find("SW39.65", "如折，不可以俛仰，不可舉，刺足太陽。")
    find("SW35.10", "其行遲，不能與衛氣俱行")
    find("SW35.55", "皮毛先受邪氣", "乘夏則心先受之，乘至陰則脾先受之")
    find("LS04.21", "藏先病而形乃應者")
    find("LS47.33", "赤色出兩顴，大如母指者", "黑色出於庭，大如母指")
    find("LS47.34", "庭者，首面也", "下極者，心也")
    find("LS47.35", "腎乘心，心先病，腎為應，色皆如是。", "黑為腎")
    find("NJ48.18", "腎邪入心為汗出不可止也")
    find("NJ48.22", "飲食勞倦得之為實邪，傷寒得之為微邪，中濕得之為賊邪")
    find("NJ53.12", "肝當傳脾，脾季夏適王，王者不受邪")
    find("NJ53.13", "腎病傳心，心當傳肺，肺以秋適王，王者不受邪")
    find("NJ53.14", "肝病傳脾，脾當傳腎，腎以冬適王，王者不受邪")
    find("NJ77.3", "故先實其脾氣，無令得受肝之邪")
    find("JG01B.3", "鼻頭色青，腹中痛")
    find("SW19.39", "今風寒客於人", "弗治，病入舍於肺")
    find("SW19.40", "肺即傳而行之肝", "肝傳之脾", "脾傳之腎", "腎傳之心")
    sh = [find("SH06D.18", "此肝乘脾也，名曰縱"), find("SH06D.19", "此肝乘肺也，名曰橫")]
    cross = set(re.findall("此(.)乘(.)也", "".join(sh)))
    return lingshu(find("LS42.3"))[1], nanjing(find("NJ53.3"))[0], cross


@lru_cache(None)
def texts():
    path = ROOT / "docs/统一理论/相乘与色诊引文.tsv"
    with path.open(encoding="utf8", newline="") as src:
        items = list(csv.DictReader(src, delimiter="\t"))
    rows = {(r["书名"],int(r["段号"])):r["引文"] for r in items}
    require(len(rows) == len(items) == 17 and all(r["出处"].startswith("https://") for r in items),
            "外书引文定位不全")
    return rows


def verify_archives(library):
    for (name,number), words in texts().items():
        require(lines(library/(name+".txt"))[number-1] == words, (name, number, "原段未能读回"))


def commentary():
    def at(title, n, quote):
        row = texts()[title,n]
        require(quote in row, (title,n))
        return row

    at("註解傷寒論", 159, "表強者，由筋絡引急，而行步不利也。")
    at("金匱要略心典", 250, "枯泄相搏。即筋骨並傷之謂。")
    at("金匱要略心典", 19, "鼻頭、脾之部。青肝之色。腹中痛者。土受木賊也。")
    at("金匱要略心典", 15, "實脾者。助令氣王。使不受邪。所謂治未病也。")
    at("難經經釋", 240, "補其脾氣，則能御肝，不受克賊也。")
    ma = at("黃帝內經靈樞註證發微", 1385, "今下極之色黑，乃腎之乘心也，故心先受病，以腎色來克為之應耳。")
    zhang = at("類經", 377, "腎邪乘心，心先病於中，而腎色則應於外，如以下極而見黑色者是也。")
    at("類經", 873, "心傷而大虛，則腎氣乘之")
    at("類經", 873, "傳者以此傳彼，乘者以強凌弱")
    at("黃帝內經靈樞集註", 1152, "如腎乘心則心先病。而摶聚之赤色。出於兩顴。大如拇指矣。腎即為應。而黑色出於庭。")
    at("靈樞識", 1813, "張云。水邪剋火。腎乘心也。")
    at("針灸甲乙經", 139, "腎乘心，心先病，腎為應，色其（一作皆）如是。")
    # 依“某部见某色”的读法定方向，不能由字串顺序倒过来取。
    def pairs(text):
        return {("腎", "心")} | {(a, b) for b, a in re.findall("([肝心脾肺腎])部見([肝心脾肺腎])色", text)}
    five = pairs(ma)
    require(len(five) == 5 and pairs(zhang) == five, "两家取色的部位对照变化")
    lu = set()
    for n in (859, 861, 863):
        s = at("難經集註", n, "呂曰。").partition("丁曰。")[0]
        lu.update(re.findall("([肝心脾肺腎])乘([肝心脾肺腎])也", s))
    require(lu == {("脾", "心"), ("肺", "心"), ("腎", "心")}, "吕注三条")
    pulse = at("難經集註", 847, "是肝往乘心。故言從後來也。")
    at("難經集註", 855, "無他邪相乘。則為正邪。")
    lu.update(re.findall("是([肝心脾肺腎])往乘([肝心脾肺腎])。", pulse))
    return five, lu


def fibres(rows, key, answer):
    result = defaultdict(set)
    for row in rows:
        result[tuple(row[i] for i in key)].add(tuple(row[i] for i in answer))
    return result


def cost(rows, key, answer):
    return max(map(len, fibres(rows, key, answer).values()))


def study():
    paths, transfer, cross = sources()
    face, lu = commentary()
    direct = face | lu
    require((len(direct), cost(direct, [1], [0]), cost(direct, [0], [1])) == (8, 4, 2),
            "乘者和所乘者不能互相补全")
    print("色诊五组", sorted(face), "吕注四组", sorted(lu))
    print("只比两端共", len(direct), "组。已知所乘者再辨乘者须", cost(direct, [1], [0]),
          "值，反查须", cost(direct, [0], [1]), "值")
    # 用相生顺序编码两个位置的相对方向。此处不把“乘”释成某一种传法。
    ring = "肝心脾肺腎"
    coded = [(a,b,(ring.index(b)-ring.index(a))%5) for a,b in sorted(direct | cross)]
    require(len(coded) == 9 and cost(coded,[1],[0]) == 4 and cost(coded,[0],[1]) == 3,
            "增入纵横两条后问法变化")
    require({r[2] for r in coded} == {1,2,3,4} and
            all(cost(coded,[k,2],[0,1]) == 1 for k in (0,1)), "相对位置未恢复方向")
    print("计入纵横两例，四个相对位置能由任一端定位另一端", coded)
    # 起病、前站、后站、转次、间隔。保留“膂膀胱”整词。
    rows = []
    for start, events in paths.items():
        origin = start
        for k, (gap, end) in enumerate(events, 1):
            rows.append((start, origin, end, k, gap))
            origin = end
    signatures = [(a, b) for a, b in sorted(transfer.items())]
    simplified = {tuple(x.replace("腎", "肾") for x in p) for p in face}
    require(set(signatures) == simplified, "所胜方向没有逐对相符")
    for suffix in ([], [4], [3]):
        f = fibres(rows, [1, 2, *suffix], [0])
        print("相邻两端", {(): "单取", (4,): "加间隔", (3,): "加转次"}[tuple(suffix)],
              "不同输入", len(f), "起病最多", max(map(len, f.values())), "解")
    require(len(rows) == 21 and len(fibres(rows,[1,2],[0])) == 11, "《病传》范围")
    require([cost(rows, cols, [0]) for cols in ([1,2], [1,2,4], [1,2,3])] == [3,3,1], "起病复原")
    tied = [r for r in rows if r[1:3] in simplified]
    print("仅将所乘、传至按两端位置试配，起病、前站、后站、转次、间隔", tied)
    columns = ["起病", "乘者", "所乘部", "转次"]
    masks = [set(s) for k in range(5) for s in combinations(range(4), k)
             if cost(tied, s, [0,1,2]) == 1]
    minimal = [m for m in masks if not any(a < m for a in masks)]
    require(len(tied) == 6 and len(fibres(tied,[0,1,2],[3])) == 6, "位置试配范围")
    print("恢复三列的极小选列", [[columns[i] for i in sorted(m)] for m in minimal])


def check_table(reading):
    """观察只用原外给域。后件正反只是模型限制，逐列询问必然性。"""
    from itertools import product
    from global_solver_trials import _solve, _audit
    from global_conflicts import relevant, legal
    view = reading["table"]
    p = view["program"]
    active = view["profiles"]["joint"]["active"]
    fixed = set(reading["fixed"]) | {reading["topic"]}
    outside = relevant(p["laws"],active)[0]
    require(len(reading["fixed"]) == 34 and not reading.get("scoped"), "要求未另限汗法的合读候选")
    require(all(abs(p["laws"][j][1]) not in (421,1027,27073,71975,71976) for j in active),
            "题域或受邪输入已能从别处推出")
    for j, key, need, head in (
        (19009, "LS47.35@35", {1027,27073}, 27072),
        (19010, "LS47.35@36", {421,27073}, 27074),
        (23212, "NJ53.12@13", {1038,33097,33100,33101}, -33099),
        (23223, "NJ53.13@8", {4461}, 33117),
        (23238, "NJ53.14@9", {4366}, 33141),
        (37663, "WB01G.17@1", {1027}, -52103),
        (37664, "WB01G.17@2", {1027,71976}, 52104),
        (37665, "WB01G.17@3", {6331}, 52105),
    ):
        b,h,_,sources = p["laws"][j]
        require(set(b) == need and h == head and sources.get(key,0) & 4 and j in active, (key,j))
    cases = {}
    for choices in product((0,1027),(0,421),(0,27073)):
        cases[("五色", *choices)] = set(choices)-{0}
    context = {1027,421,27073,5039,33496,40564,40566}
    for choices in product((0,71975,-71975),(0,71976),(0,6331)):
        cases[("受邪", *choices)] = context | (set(choices)-{0})
    cases["肥气"] = context | {1038,33097,33100,33101}
    cases["痞气来传"] = context | {4366}
    cases["伏梁来传"] = context | {4461}
    rows = []
    query = (27072,27074,40560,40567,52104,52105,-52103,-33099,33141,33117,71975,71976)
    for key, data in cases.items():
        require(data <= outside and legal(p["atoms"], data | fixed), ("越出外给域",key,data-outside))
        rows.append(sorted(data|fixed))
        for x in query:
            rows.extend(sorted(data | fixed | {a}) for a in (x,-x))
    plan = _solve(p,active,rows)
    _audit(p,active,dict(plan,inputs=rows))
    require(all(not m or {x for x in m if abs(x) in reading["shared"]} == reading["fixed"]
                for m in plan["model"]), "共同量变化")
    patterns = {}
    print("生效规则",len(active),"证据组合",len(cases),"含正反试验",len(rows),"问题列",query)
    for k,key in enumerate(cases):
        i = k*(1+2*len(query))
        require(plan["model"][i],("条件无模型",key))
        pattern = ""
        for j,x in enumerate(query):
            yes,no = plan["model"][i+1+2*j:i+3+2*j]
            require(yes or no, ("正反均不可取",key,x))
            pattern += "?" if yes and no else "+" if yes else "-"
        patterns[key] = pattern
        print(key,pattern)
    colour = {value[:2] for k,value in patterns.items() if k[0] == "五色"}
    recipient = {value[2:6] for k,value in patterns.items() if k[0] == "受邪"}
    require(len(cases) == 23 and len(colour) == 4 and len(recipient) == 12, "问答区分数变化")
    for key, row in patterns.items():
        if key[0] == "五色":
            _, heart, kidney, ascendant = key
            answers = (heart and ascendant, kidney and ascendant, heart)
            require(row[:2]+row[6] == "".join("+" if q else "?" for q in answers), ("色诊条件",key))
        elif key[0] == "受邪":
            _, spleen, heart, diagnosis = key
            answers = (spleen > 0, spleen < 0, heart, diagnosis)
            require(row[2:6] == "".join("+" if q else "?" for q in answers), ("受邪与心疟",key))
    for i, label in enumerate(("肥气","痞气来传","伏梁来传"), 7):
        require(patterns[label][i] == "+" and patterns[label][-2:] == "??", (label,"额外同指"))
    print("心先病与肾为应的回答",len(colour),"类。两种受邪和心疟补证下的四问回答",len(recipient),"类。")
    return patterns


if __name__ == "__main__":
    from argparse import ArgumentParser

    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--table", action="store_true", help="另按合读候选的全表律查角色与判词")
    parser.add_argument("--library", type=Path, help="用留存电子本逐一核对原段")
    args = parser.parse_args()
    if args.library:
        verify_archives(args.library)
    study()
    if args.table:
        from lookup import read_document
        from global_named import joined
        from unified_reading import build
        check_table(build(joined(read_document()["global"])))
