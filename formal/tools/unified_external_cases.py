"""复算外部医案。默认只读人工判读表。--pages 另核各书原页，程序不联网。"""
from argparse import ArgumentParser
from collections import Counter
from html import unescape
from itertools import product
from pathlib import Path
import re

BOOKS = dict(zip("SXYZWUJDMCQ", """
傷寒九十論 洄溪醫案 寓意草 張聿青醫案 王旭高臨證醫案 吳鞠通醫案
經方實驗錄 丁甘仁醫案 孫文垣醫案 程杏軒醫案 回春錄""".split()))

# 前两轮每一笔正文明确含浮的脉象。书题序（丁氏按段）、段序、短引、判读。
# A 明记不限部的单称；B/C 连写浮数/浮紧；N/T 同一脉语另有数/紧。
# P 作者当次不许汗，M 明主或宜麻黄汤，R 直接否决该方，E 明判表、表证或表热。
# 单字标记只指记录型，点号表示未取这些标记。J4 的单称、表证由同案作者复述。
OBSERVED = """
S2 3 浮而大 .
S4 6 脈雖浮數無力 BNP
S5 8 脈浮澀而緊 T
S8 14 六脈虛浮而緊 T
S12 20 脈浮。自汗 A
S30 51 關以上浮 .
S31 52 脈浮而弱 .
S37 63 脈浮而微弱 .
S39 67 自關以上浮大 E
S49 78 脈緩而浮 E
S55 88 脈浮大而緊 T
S60 94 脈浮而緊 T
S61 95 脈浮大而長 .
S63 97 脈浮緊。身熱 CTPR
S81 125 浮澀而緊大 T
S82 127 趺陽脈浮且澀 .
S84 131 脈浮而長 .
Y18 40 平叔之脈。弦浮大 .
Y21 51 兩寸脈浮而空 .
Y56 140 脾胃脈浮 .
J1 2 脈浮而緩 .
J4 22 脈不沉而浮 AE
J7 49 兩脈浮緊 CTM
J8 54 脈浮緊 CTM
J9 59 脈息浮緊有力 CT
J10 64 察其脈，浮緊 CT
J12 78 脈浮緊 CT
J13 87 脈浮緊 CT
J14 98 右三部弦緊而浮 T
J15 106 脈浮數 BN
J18 126 自汗，脈浮 A
J21 147 脈仍浮緊 CT
J40 323 脈浮緩 E
J45 360 兩脈浮弦而大 .
J54 404 脈陽浮陰弱 .
J80 633 右三部脈浮滑 .
J82 692 漸轉浮弦 .
J90 782 脈浮緩 .
J91 796 右脈獨見浮緩 E
J92 803 脈浮小緊 TM
J92 805 脈浮大 .
D1 1 脈浮滑 E
D5 5 脈浮緊而滑 CT
D11 11 脈浮滑而數 N
D13 13 脈浮滑而數 N
D25 25 寸關浮緊而數 CNT
D27 27 診脈浮緊而弦 CT
D46 46 脈象浮弦 .
"""

# 其余含“浮”段逐段复核，段内兼有按语时按原案正文优先。
OMITTED = {
    "S": {"明否": [65], "论、引、假设及非直接判读": [4,54,62,66,73,84,103,104,105,116,128,130]},
    "X": {"面浮或浮麦": [55,58,59]},
    "Y": {"浮肿、阳浮等": [26,29,45,55,59,111,146]},
    "J": {
        "同案复述、按语和转录": [26,27,70,145],
        "引文、旁案或通论": [48,53,58,63,71,81,86,105,257,282,286,453,477,528,614,643,660,779,857,863],
        "仅近似": [194],
        "药名及其他非脉字": [17,18,143,144,153,180,201,385,402,406,407,460,472,522,612,696,778,783,789,797,903],
    },
    "D": {"浮火": [36]},
}
# 键为同一门或书内的段序。另核重要判词和近例，不凭程序分词判断是否为本案。
EVIDENCE = {
    "S": {6: ["予曰雖麻黃證。而尺遲弱。","未可發汗。","及六七日。尺脈方應。遂投以麻黃湯。"],
          16: ["咽乾。煩渴。","蓋少陰不當發汗。"], 20:["中風證強責汗之過也。"],
          38:["其脈細而沉。","曰太陰證也。"], 65:["脈不浮"], 67:["表證未罷。"],
          78:["病人表證如此。","腹且不滿。"], 95:["以不當汗而汗之。"],
          97:["屬麻黃湯。予曰。不可。","此證亦有不可汗者。","衄家不可發汗。"],
          104:["然脈反見數。","答曰其脈浮而數。"], 115:["子診趺陽脈大而緊。曰太陰證也。"],
          125:["但恐當汗不汗。","言未已。衄血作。"]},
    "Y": {40:["第其腹未滿。"], 51:["關尺脈微而細。","口燥咽乾。"]},
    "J": {22:["太陰病，脈浮者，可發汗，宜桂枝湯。本證似之。"],
          24:["本案乃余所親歷"],26:["今脈浮，表證重，故宜桂枝湯。"],
          27:["實為太陰病","況脈浮而不緊，其不為麻黃湯證明矣。"],
          49:["麻黃湯主之。"],54:["宜麻黃湯。"],78:["證屬麻黃","宜治以葛根湯。"],
          98:["左三部不見浮象，按之則緊"],106:["二人無汗，一人有汗。","無汗者同與葛根湯，有汗者去麻黃"],
          128:["大渴引飲"],323:["今表證未盡"],796:["而表熱不去"],803:["宜麻黃湯。"]},
    "D": {1:["外寒束於表分","擬汗解化滯"],25:["脈象尺弱，寸關浮緊而數。"],27:["咽痛淡紅不腫"]},
    "T": {72:["咽喉乾燥","脈濡小而數"],303:["脈象浮緊而數。"],538:["咽痛乾燥","脈浮滑而數"],
          542:["咽喉燥癢"],716:["咽喉乾燥","脈濡滑而數"],920:["脈浮緊而數。"]},
    "M": {230:["延予診治，六脈浮緊而數，予曰：此周痹也。"]},
}

def records():
    return [(key,int(n),q,code) for key,n,q,code in
            (s.split() for s in OBSERVED.strip().splitlines())]


def case_readings(obs):
    """三案按当诊分开。姜案的太阴与麻黄汤证明否另据曹评。"""
    selected = {
        "S4": (6, "脈雖浮數無力", "BNP"),
        "S63": (97, "脈浮緊。身熱", "CTPR"),
        "J4": (22, "脈不沉而浮", "AE"),
    }
    rows = [(key, (n, quote, code)) for key,n,quote,code in obs if key in selected]
    if len(rows) != len(selected) or dict(rows) != selected:
        raise ValueError("许氏两案或姜案的初诊脉语、判读有变")
    for book,n,quote in (("S",6,"予曰雖麻黃證。而尺遲弱。"), ("S",6,"未可發汗。"),
                         ("S",97,"此證亦有不可汗者。"), ("J",22,"本證似之。"),
                         ("J",27,"實為太陰病"), ("J",27,"其不為麻黃湯證明矣。")):
        if not any(quote in text for text in EVIDENCE.get(book,{}).get(n,())):
            raise ValueError(("缺三案判词", book, n, quote))
    return {flag: {key for key,(_,_,code) in rows if flag in code} for flag in "ABCP"}


def summary():
    obs = records()
    assert len({(key[0],n) for key,n,_,_ in obs}) == len(obs)
    cases = case_readings(obs)
    print("含浮的当次脉语段",Counter(k[0] for k,*_ in obs),"书面组",len({k for k,*_ in obs}))
    for f in ("A","B","C","N","T","NT",""):
        rows = [(k,n,w) for k,n,_,w in obs if all(x in w for x in f)]
        print(f or "宽取浮",len(rows),{x:[k+("/"+str(n) if k=="J92" else "") for k,n,w in rows if x in w]
                           for x in "PMRE"})
    # 与 Lean 的三案充要条件独立对照。逐项传播到三个见证，对禁令或明否检验。
    valid = []
    for b,c,d,e,p in product((0,1),repeat=5):
        single = cases["A"] | (cases["B"] if b else set()) | (cases["C"] if c else set())
        permit = (single & {"J4"}) | (single if d else set()) | (cases["B"] if e else set())
        syndrome = {"S4"} | (single if p else set())
        good = not (permit & cases["P"]) and "J4" not in syndrome
        assert good == (not e and not p and (not d or not (b or c)))
        if good:
            valid.append("".join(map(str,(b,c,d,e,p))))
    print("三案例开关符合数",len(valid),"/ 32",valid)
    # 每增一位，允许独立写入八种完整特征值。检查所有分项次数与三见次数。
    reached = {(0,0,0,0)}
    for size in range(7):
        expected = {(a,b,c,k) for a,b,c in product(range(size+1),repeat=3)
                    for k in range(max(0,a+b+c-2*size),min(a,b,c)+1)}
        assert expected == reached
        if size == 6:
            print("六位可实现计数向量",len(reached))
            break
        reached = {(a+x,b+y,c+z,k+x*y*z) for a,b,c,k in reached
                   for x,y,z in product((0,1),repeat=3)}


def load_pages(folder):
    def read(k):
        name = BOOKS[k]
        f = folder / (name + ".html")
        if not f.exists():
            f = folder / name / "index.html"
        text = f.read_text(encoding="utf-8")
        assert name in text
        return text

    def strip(s):
        return unescape(re.sub(r"<[^>]+>","",s)).strip()

    def block(k, start="", end="", section="h1"):
        active = not start
        index = 0
        d = {}
        for _,tag,raw in re.findall(r'<(h[1-6]|div) data-sec="(h[1-6]|p)"[^>]*>(.*?)</\1>',read(k),re.S):
            p = strip(raw)
            if tag != "p":
                if end and active and p == end:
                    break
                if start and p == start:
                    active = True
                if active and tag == section and not (k=="J" and p==start):
                    index += 1
            elif active:
                d[len(d)+1] = (index,p)
        return d

    prior = {key:block(book,start,end) for key,book,start,end in [
        ("Z","Z","風溫","卷二"),("W","W","溫邪門","暑邪門"),
        ("F","U","風溫","溫疫"),("H","U","傷寒","中燥")]}
    assert [len(v) for v in prior.values()] == [157,206,62,123]
    main = {k:block(k) for k in "SXY"}
    main["J"] = block("J","第一集上卷",section="h2")
    main["D"] = block("D","傷寒案","風溫案","h2")
    # 姓氏行开案，二诊至六诊并入上案。第29、48段没有单列新诊。
    starts = [1,3,5,7,9,11,13,15,23,25,27,30,42,46,49,51]
    assert starts == [n for n,(_,s) in main["D"].items() if re.match(".[左右]　",s)]
    main["D"] = {n:(max(i for i in starts if i<=n),p) for n,(_,p) in main["D"].items()}
    assert [len(r) for r in main.values()] == [143,131,164,905,52]
    assert [len({i for i,_ in r.values()}) for r in main.values()] == [90,58,67,100,16]
    extra = {"T":block("D","風溫案"),"M":block("M","卷一"),
             "C":block("C","初集"),"Q":block("Q","一、內科")}
    assert [len(r) for r in extra.values()] == [1338,406,312,635]
    return main,extra,prior


def duplicates(groups):
    # 保留字形，另查跨组连续20字相同。共享经文、同方或短句不能据此断为同案。
    seen = {}
    exact = {}
    pairs = set()
    repeated = set()
    for key,book in groups.items():
        for n,(_,p) in book.items():
            tag = key+str(n)
            if p in exact:
                repeated.add((exact[p],tag))
            exact[p] = tag
            t = re.sub(r"[^\u3400-\u9fff\U00020000-\U000323af]","",p)
            for i in range(len(t)-19):
                w = t[i:i+20]
                tags = seen.setdefault(w,[])
                for other in tags:
                    if other[0]!=key:
                        pairs.add((other,tag))
                if not tags or tags[-1]!=tag:
                    tags.append(tag)
    print("整段重合（与最近前段）",len(repeated),sorted(repeated))
    print("跨组同20字的段对",len(pairs),sorted(pairs))


def check_pages(folder):
    main,extra,prior = load_pages(folder)
    for code,rows in main.items():
        actual = {n for n,(_,p) in rows.items() if "浮" in p}
        keep = set()
        for key,n,q,_ in records():
            if key[0]==code:
                assert rows[n][0]==int(key[1:]) and q in rows[n][1],(key,n,q)
                keep.add(n)
        for omitted in OMITTED[code].values():
            assert keep.isdisjoint(omitted)
            keep.update(omitted)
        assert keep==actual, (code,sorted(keep^actual))
        print(code,"段数、含浮段、含浮书面组",len(rows),len(actual),len({rows[n][0] for n in actual}))
    for key,parts in EVIDENCE.items():
        book = (main if key in main else extra)[key]
        for n,phrases in parts.items():
            for phrase in phrases:
                assert phrase in book[n][1],(key,n,phrase)
    for key,book in {**main,**extra}.items():
        def found(test):
            return [n for n,(_,p) in book.items() if test(p)]
        print(key,"咽喉乾燥、咽喉干燥字头、嗇嗇惡寒变体、大渴段数、浮数紧同段、咽喉近字与浮同段",
              found(lambda s:"咽喉乾燥" in s),found(lambda s:re.search("咽喉[乾干燥]",s)),
              found(lambda s:re.search("[嗇瑟][嗇瑟]惡寒",s)),len(found(lambda s:"大渴" in s)),
              found(lambda s:all(x in s for x in "浮數緊")),
              found(lambda s:"浮" in s and re.search("[咽喉].{0,3}[燥乾干]",s)))
    # Q 为他录，C 中一部分为辑录，均排除于主检。保留对重。
    duplicates({**main,**extra,**prior})


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--pages",type=Path,help="原始网页所在目录。文件名为书名.html 或书名/index.html")
    args = ap.parse_args()
    summary()
    if args.pages:
        check_pages(args.pages)
