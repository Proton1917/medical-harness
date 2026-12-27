"""病传七条与高士宗逐段注文。默认只用项目原文和摘引，外书全文、医案网页可另核。"""
import argparse
from collections import Counter
import csv
from itertools import combinations, accumulate, product
from lookup import read_document, sources as locations
from pathlib import Path
import re

from unified_courses import CORPUS, FORMAL, DAYS, NORMAL, suwen, lingshu, nanjing, require

EXCERPTS = FORMAL.parent / "docs/统一理论/病传异读引文.tsv"
CASE_FILES = {"吳鞠通醫案":"Wu", "王旭高臨證醫案":"Wang"}


def excerpts(path, library=None):
    with path.open(encoding="utf-8", newline="") as f:
        entries = list(csv.DictReader(f, delimiter="\t"))
    checked = {}
    books = {}
    for row in entries:
        name, n, quote = row["书名"],int(row["段号"]),row["引文"]
        require(n>0 and bool(quote) and row["语境"] and row["篇次"] and
                row["出处"]==f"https://jicheng.tw/tcm/book/{name}/index.html", "引文出处")
        if name in CASE_FILES:
            continue
        if library:
            if name not in books:
                books[name] = (library / (name+".txt")).read_text(encoding="utf-8").splitlines()
            require(quote in books[name][n-1], ("外书原段不符",name,n))
        # 只按摘录的原段取值，不以未录的段落为阴性。
        checked.setdefault(name,{})[n-1] = quote
    require(len(entries)==18 and sum(map(len,checked.values()))==14, "外部引文条数")
    if library:
        print("四部电子本逐段核对 14 处引文通过")
    return checked,entries


def materials(texts=None):
    if texts is None:
        texts,_ = excerpts(EXCERPTS)
    lines = (CORPUS / "黄帝内经.txt").read_text(encoding="utf-8").splitlines()
    nj = (CORPUS / "难经.txt").read_text(encoding="utf-8").splitlines()
    _, symptoms = suwen(lines)
    _, visits = lingshu(lines[2545])
    cycle, _ = nanjing(nj[309])
    organs = {x.translate(NORMAL): y.translate(NORMAL)
              for x,y in re.findall(r"([胃膀胱小腸]+)者，([心脾腎])之府", nj[213])}
    require(organs == {"胃":"脾", "小肠":"心", "膀胱":"肾"} and
            cycle == dict(zip("心肺肝脾肾", "肺肝脾肾心")) and
            all(k in lines[2161] for k in ("心合小腸","脾合胃","腎合膀胱")) and
            "入循膂，絡腎，屬膀胱" in lines[2241] and
            "屬於膀胱，散之腎，循膂，當心入散" in lines[2279], "脏腑归类")
    require(symptoms.keys() == visits.keys() and len(visits) == 7, "七个起点")

    annotations = texts["黃帝素問直解"]
    # 只提取高氏解释各站时的“始传之”“又某日传”等，不取前面引《病传》的“而之”。
    commentary, waits = {}, {}
    for k, origin in enumerate(symptoms):
        raw, note = lines[1319+k], annotations[4362+2*k]
        require(("病先發於" + origin) in note.translate(NORMAL), ("注文起点", origin))
        case = re.findall(r"([一二三五])日(?:始|而)?傳(?:之)?(心|肺|肝|胃|脾|腎|膀胱)", note)
        commentary[origin] = [(DAYS[d], x.translate(NORMAL)) for d,x in case]
        gaps = [DAYS[d] for d in re.findall(r"([一二三五六十])日",raw)]
        require(len(gaps)==4 and gaps[:3] == [d for d,_ in visits[origin]]
                == [d for d,_ in commentary[origin]], ("三段时间",origin))
        ls_case = next(s for s in lines[2545].split("病先發於")[1:] if
                       s.split("，")[0].translate(NORMAL) == origin)
        waits[origin] = (DAYS[re.search(r"([二三十])日不已",ls_case)[1]], gaps[3])
        require(DAYS[re.search(r"又([二三六十])日而病不已",note)[1]]==gaps[3], ("高注末候",origin))
    require("三日腹脹，又三日傳之胃，而不傳之心也。" in annotations[4370]
            and "三日兩脅支痛，又三日而傳之肝也。" in annotations[4370]
            and "我剋剋我，皆為逆傳，其義一也。" in annotations[4370]
            and "五日身體重，又五日傳之脾，而不傳之心也。" in annotations[4372]
            and "又六日而病不已，則死" in annotations[4372]
            and "又一日傳胃，又一日傳脾，而不傳小腸與心也" in annotations[4374], "高氏辨说")
    zhang = texts["類經"]
    require("三日而上之心，三日而之小腸" in zhang[1196]
            and "三日腹脹，（即三日而之小腸也。）三日兩脅支痛，（即三日而上之心也。" in zhang[1201]
            and "此云身體重者，疑誤。" in zhang[1202],
            "张氏所引与所释不是同一层")
    shi = texts["素問識"]
    require("簡按志高並仍原文而釋之。非。" in shi[2675] and "今仍張注。" in shi[2677], "丹波氏辨说")
    jia = texts["針灸甲乙經"][883]
    require("病先發於胃，脹滿。五日之腎，少腹腰脊痛，胻酸。三日之膀胱，背膂筋痛，小便閉。"
            "五日而上之心，身重。六日不已，死。冬夜半，夏日昳。" in jia, "甲乙胃组")
    # 胃、膀胱的传路和时长用文渊阁本。本组不拿另一电子本“膀脘”补作膀胱。
    require("一日之小腸而腹脹。二日之脾而身體痛。" in jia, "甲乙膀胱组")
    require("冬大晨" in lines[1323] and "冬雞鳴" in lines[1325]
            and "冬大晨" in lines[2545] and "冬雞鳴" in lines[2545], "冬季时称")
    return symptoms, visits, commentary, cycle, organs, waits


def source_ids():
    """核对正文的分项号和引文，连同相同观察下拆列的各项。"""
    lines = (CORPUS / "黄帝内经.txt").read_text(encoding="utf-8").splitlines()
    result = {}
    locs = locations(read_document())
    for key in ("LS42.3",*(f"SW65.{n}" for n in range(6,13))):
        record = locs[key]
        require(record["text"]==lines[record["line"]-1] and record["key"]==key, ("正文",key))
        origin = record["text"].removeprefix("夫病傳者，").split("病")[0].translate(NORMAL)
        for item in record["items"]:
            require(item["quote"]==record["text"][item["start"]:item["end"]], item["id"])
            if item["relation"]=="起处":
                origin = item["object"]
            if item["relation"] in ("表现","传至","上传至"):
                require(item["layer"]=="正文" and item["speaker"]=="岐伯",item["id"])
                quotes = result.setdefault((key,origin),{})
                quotes.setdefault(item["quote"],[]).append(int(item["id"].split("@")[1]))
    return result


def station_table(symptoms, visits, commentary, same, directions, texts):
    ids = source_ids()
    rows = []
    for k,start in enumerate(symptoms):
        sw_key = f"SW65.{k+6}"
        sw = list(ids[sw_key,start].items())[1:]
        ls = list(ids["LS42.3",start].items())
        number = 4363+2*k
        gao = re.findall(r"[一二三五]日(?:始|而)?傳(?:之)?(?:心|肺|肝|胃|脾|腎|膀胱)",
                         texts["黃帝素問直解"][number-1])
        times = list(accumulate(d for d,_ in visits[start]))
        require(len(sw)==len(ls)==len(gao)==3,("三段",start))
        for i,((s,ns),(l,nl),g) in enumerate(zip(sw,ls,gao)):
            step=start,i+1
            d,x = visits[start][i]
            require(len(nl)==1 and s[0]==l[0]==g[0] and DAYS[s[0]]==d and
                    symptoms[start][i] in s and l[:-1].translate(NORMAL).endswith(x) and
                    g.translate(NORMAL).endswith(commentary[start][i][1]),step)
            swid = sw_key+'@'+str(ns[0]) + (f'–{ns[-1]}' if len(ns)>1 else '')
            cells = (f"{start} {i+1}", str(times[i]), f"{swid} {s}", f"@{nl[0]} {l}",
                     f"{number} {g}", " / ".join(same[step]), " / ".join(directions[step]))
            rows.append("| "+" | ".join(cells)+" |")
    return rows


def partitions(keys):
    """按首次出现次序给各类编号，遍历全部等价关系，不给同一划分重复计数。"""
    if not keys:
        yield {}
    else:
        for q in partitions(keys[:-1]):
            for new in range(max(q.values(), default=-1)+2):
                yield q | {keys[-1]:new}


def common(keys, pairs):
    valid = [q for q in partitions(tuple(keys)) if all(q[a]==q[b] for a,b in pairs)]
    best = max(valid,key=lambda q:len(set(q.values())))
    require(all(all(q[x]==q[y] for x in keys for y in keys if best[x]==best[y]) for q in valid),
            "最细共同划分未覆盖全部问法")
    return valid, {frozenset(x for x in keys if best[x]==k) for k in set(best.values())}


def minimal(witnesses, fail):
    found = []
    for n in range(len(witnesses)+1):
        for xs in combinations(witnesses,n):
            if not any(s.issubset(xs) for s in found) and fail(xs):
                found.append(frozenset(xs))
    return found


def reachability(lingshu_rows, gao_rows, cycle):
    """五脏固定，其余每一部位全表取一类。只在换类时要求传所胜。"""
    def edges(table):
        return sorted({(a,b) for x,steps in table.items()
                       for a,b in zip([x]+[z for _,z in steps], [z for _,z in steps])})
    old, new = edges(lingshu_rows), edges(gao_rows)
    pool = sorted({k for pair in old + new for k in pair} - cycle.keys())
    require(set(pool)=={"膀胱","膂膀胱","胃","小肠"}, "部位域")
    maps = [dict(zip(pool,t)) | {x:x for x in cycle} for t in product(cycle, repeat=len(pool))]
    def valid(p,row):
        x,y = (p[a] for a in row)
        return x==y or cycle[x]==y
    counts = [sum(all(valid(p,row) for row in tab) for p in maps) for tab in (old,new)]
    require(counts==[8,0] and len(new)==12, "只许传所胜或不变")
    families = {frozenset(row for row in new if valid(p,row)) for p in maps}
    def denied(rows):
        return not any(set(rows)<=s for s in families)
    bad = minimal(new,denied)
    require(Counter(map(len,bad))=={2:5,3:2}
            and frozenset({("肾","胃"), ("胃","脾")}) in bad, "最小反例")
    for n in range(len(new)+1):
        for rows in combinations(new,n):
            require(denied(rows)==any(k.issubset(rows) for k in bad), "极小障碍覆盖")
    print("五脏固定，另四部位的625种投影中，《病传》与高注可循所胜或不动的数量",counts)
    print("高注十二类有向边中全部极小障碍", [sorted(x) for x in bad])


def compare(symptoms, visits, commentary, cycle, organs, wait, spine="肾", detail=True):
    pi = {x:x for x in cycle} | organs | {"膂膀胱":spine}
    def move(x,y):
        if x == y:
            return "同类"
        if cycle[x] == y:
            return "所胜"
        if cycle[y] == x:
            return "所不胜"
        raise ValueError(("非相邻换脏",x,y))
    same, directions, fine, words = {}, {}, {}, {}
    for start in symptoms:
        old = pi[start], pi[start]
        times = list(accumulate(d for d,_ in visits[start]))
        for n, ((_,l),(_,g),word) in enumerate(zip(visits[start],commentary[start],symptoms[start])):
            key = start, n+1
            fine[key] = l,g
            pair = pi[l],pi[g]
            same[key] = pair
            directions[key] = tuple(move(x,y) for x,y in zip(old,pair))
            old = pair
            require(words.setdefault(word,pair)==pair, ("同词在同读法下异类",word))
            if detail and pair[0]!=pair[1]:
                print(start,n+1,"累计",times[n],"日",word,"《病传》",l,"高注",g,"归类",pair)
    require(len(same)==21 and len(words)==16, "病候表")
    # 对任意值域的问题，其相等关系都是五个脏类上的划分。
    sites, best = common(tuple(cycle),same.values())
    dynamic = [q for q in sites if all(q[cycle[i]]==q[cycle[j]]
               for i in cycle for j in cycle if q[i]==q[j])]
    require(len(dynamic)==1 and len(set(dynamic[0].values()))==1, "所胜后继的商")
    typ = tuple(("同类","所胜","所不胜"))
    direction, _ = common(typ,directions.values())
    require(len(direction)==1, "存在非平凡共同传向问题")
    print("膂膀胱归",spine,"病位同答的最细分组",sorted("".join(sorted(g)) for g in best),
          "兼容所胜后继的划分数",len(dynamic))
    if not detail:
        require(best=={frozenset("心肝脾肾"),frozenset("肺")}, "归心对照")
        return
    different = [k for k,(l,g) in same.items() if l!=g]
    disagree = [k for k,(l,g) in directions.items() if l!=g]
    require(best=={frozenset("心肝脾"),frozenset("肺"),frozenset("肾")} and len(different)==5,
            "逐站归类")
    require(len(sites)==5 and sum(1 for _ in partitions(tuple(cycle)))==52, "全部划分")
    expected = {("肺","肺"):1, ("肝","肝"):2, ("脾","脾"):6, ("肾","肾"):7,
                ("心","脾"):4, ("心","肝"):1}
    require(Counter(same.values())==expected and set(words.values())==set(expected),
            "六个两读目的脏类对")
    require(len(set(same.values()) | {(pi[k],pi[k]) for k in symptoms}) == 7, "含起点另有心心")
    print("两读分别保留目的脏类的联合值与频次",dict(Counter(same.values())))
    # 保留部位的有序对时，同一个病候只有“腹脹”需再由一日、三日区分。
    collisions = set()
    for a,b in combinations(fine,2):
        x,i=a
        y,j=b
        word = symptoms[x][i-1]
        if word==symptoms[y][j-1] and fine[a]!=fine[b]:
            collisions.add((word,*sorted((visits[x][i-1][0],visits[y][j-1][0]))))
    require(len(set(fine.values()))==10 and collisions=={("腹脹",1,3)}, "两读细部位联合值")
    print("两读细部位共十对，病候冲突与所需区分的间隔", sorted(collisions))
    require([k for k,(x,y) in directions.items() if x=="所不胜"]==[] and
            set(disagree)=={("胃",3),("肾",2),("肾",3),("膀胱",2)}, "所胜及反向")
    tiny = minimal(disagree,lambda s: len(common(typ,[directions[k] for k in s])[0])==1)
    require(len(tiny)==3 and all(len(z)==2 and ("肾",3) in z for z in tiny), "最小冲突定位")
    require(Counter(directions.values())=={("所胜","所胜"):9, ("同类","同类"):8,
            ("所胜","所不胜"):3, ("同类","所不胜"):1}, "三种传向")
    print("传向联合分布",dict(Counter(directions.values())))
    print("迫使纯传向只能同答的全部极小站对",sorted(sorted(x) for x in tiny))
    # 不用未决的胃末日数，保留冬季肾、膀胱的同日历记录即可复现全部合并。
    keys = [(x,i) for x in ("肾","膀胱") for i in (1,2,3)]
    require(common(tuple(cycle),[same[k] for k in keys])[1]==best and
            len(common(typ,[directions[k] for k in keys])[0])==1 and
            wait["肾"]==(3,3) and wait["膀胱"]==(2,2), "留两路")
    require(words["腹脹"]==("心","脾") and words["兩脇支痛"]==("心","肝"), "两段判别")
    # 胃第三站所到部位与“不已”末候。第三份取甲乙文渊阁本。
    first,second=fine["胃",3]
    observed={(first,wait["胃"][0]),(second,wait["胃"][1]),("心",6)}
    require(observed=={("心",2),("心",6),("脾",6)} and
            all(len({row[i] for row in observed})==2 for i in (0,1)), "胃组反向恢复")
    print("全程固定一种解释时，16条原词中可区分两表的条目", [w for w,v in words.items() if v[0]!=v[1]])
    print("胃第三站与末候见于三处的联合值", sorted(observed))
    paired_questions(same.values(), cycle, best)
    return same,directions


def paired_questions(sites, cycle, best):
    """一个经名问题与一个病传问题任意配问。两个问题的读法可分别替换。"""
    lines = (CORPUS / "黄帝内经.txt").read_text(encoding="utf-8").splitlines()
    tables = []
    for n in (518,2733,2849):
        # 只取「夫人之常數」后、刺约前的六项，不采上文带形候的语句。
        line = lines[n-1].split("夫人之常數，")[-1].split("故曰刺")[0]
        records = re.findall(r"([太少厥陽明陰]{2})常?([多少][血氣][多少][血氣])", line)
        row = {k:tuple(dict(zip(s[1::2],s[::2]))[f] for f in "血氣") for k,s in records}
        require(len(records)==6 and set(row)=={"太陽","少陽","陽明","少陰","厥陰","太陰"}, "六经常数")
        tables.append(row)
    a, b, c = ("多","少"), ("少","多"), ("多","多")
    values = (a,b,c)
    triples = {k:tuple(tab[k] for tab in tables) for k in tables[0]}
    require(triples=={"太陽":(a,a,a),"少陽":(b,b,b),"陽明":(c,c,c),"少陰":(b,b,b),
                      "厥陰":(a,b,a),"太陰":(b,a,a)}, "三篇逐经复核")
    pairs = {p for t in triples.values() for p in combinations(t,2)}
    _, blood = common(values,pairs)
    require(blood=={frozenset((a,b)),frozenset((c,))}, "血气的同答划分")
    nodes = set(product(values,cycle))
    links = {((u,x),(v,x)) for (u,v),x in product(pairs,cycle)}
    links |= {((v,x),(v,y)) for v,(x,y) in product(values,sites)}
    swap = lambda s: (s[0][::-1],s[1])
    follow = lambda s: (s[0],cycle[s[1]])
    def components(operations):
        linked = links.copy()
        while True:
            extra = {(op(u),op(v)) for op in operations for u,v in linked} - linked
            if not extra:
                break
            linked |= extra
        groups = []
        left = nodes.copy()
        while left:
            current = {left.pop()}
            while True:
                extra = {z for u,v in linked if u in current or v in current for z in (u,v)} - current
                if not extra:
                    break
                current |= extra
            left -= current
            groups.append(frozenset(current))
        return set(groups)
    expected = {frozenset(product(v,g)) for v in blood for g in best}
    dynamic = {frozenset(product(v,cycle)) for v in blood}
    require(components(())==components((swap,))==expected and
            components((follow,))==components((swap,follow))==dynamic, "独立配问及运算继承")
    print("一经一站独立配问，15 个取值的同答分组数。无额外条件、交换血气、传所胜、二者同保",
          [len(components(ops)) for ops in ((),(swap,),(follow,),(swap,follow))])


def case_check(entries, pages=None):
    """既有四门逐诊证据与全书用词只作回顾性核对。"""
    quotes = {(CASE_FILES[r["书名"]],r["篇次"],int(r["段号"])):r["引文"] for r in entries
              if r["书名"] in CASE_FILES}
    require(len(quotes)==4, "医案四处引文")
    for author, title, n, phrases in (
        ("Wu","卷四/痹",87,("趙　四十五歲　乙酉正月十五日","腎水上凌心，心悸短氣，腹脹胸痹")),
        ("Wu","卷四/痹",129,("五月初三日","大凡腹脹之疾，不責之太陰，即責之厥陰。","一者病起肝鬱")),
        ("Wang","卷之二/虛勞門",12,("腹脹、脘痞、厭食，脾虛氣滯之愆",)),
        ("Wang","卷之四/雜病門",29,("病出於肝，關於心，乘於脾，故又腹脹也。",))):
        require(all(k in quotes[author,title,n] for k in phrases), ("医案对照",author,title,n))
    if not pages:
        print("已核医案四段摘引。未给 --cases，未核 HTML 原页及全书计数。")
        return
    from unified_cases import load_cases
    from unified_tongue import source_rows
    terms = ("腹脹", "兩脇支痛", "身體重", "身體痛")
    source = {name:source_rows(pages/(name+".html")) for name in ("Wu","Wang","Zhang")}
    for (author,title,n),quote in quotes.items():
        actual, = (s for t,i,s in source[author] if t==title and i==n)
        require(quote in actual, ("书面医案引文",author,title,n))
    registered = {"Z":("Zhang","卷一/風溫"),"W":("Wang","卷之一/溫邪門"),
                  "F":("Wu","卷一/風溫"),"C":("Wu","卷五/傷寒")}
    detail = {k+str(n):s for k,(name,section) in registered.items()
              for title,n,s in source[name] if title==section}
    visits = load_cases()
    selected = [v for _,rows in visits.values() for v in rows]
    require(len(visits)==72 and len(selected)==216 and all(
        all(q in detail[v.ref] for q in v.quotes) for v in selected), "逐诊出处")
    require(not any(w in detail[v.ref] for v in selected for w in terms), "四门有直接命中")
    print("四门72案组216诊未命中四个原词。全书依次取腹脹、兩脇支痛、身體重、身體痛")
    counted = {a:(len(rows),*(sum(w in t for _,_,t in rows) for w in terms)) for a,rows in source.items()}
    require(counted=={"Wu":(3037,19,0,0,0),"Wang":(1981,22,0,0,0),"Zhang":(4254,41,0,0,0)}, "医案命中")
    print(counted)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--evidence", type=Path, default=EXCERPTS, help="18 处外书引文 TSV")
    parser.add_argument("--library", type=Path, help="按电子本原段校对四部书的 TXT 目录")
    parser.add_argument("--cases", type=Path, help="带 Wu、Wang、Zhang 三份 HTML 原页的目录")
    parser.add_argument("--report", type=Path, help="另核含 21 站表格的 Markdown 文稿")
    parser.add_argument("--show-table", action="store_true", help="列出 21 站")
    options = parser.parse_args()
    texts,entries = excerpts(options.evidence,options.library)
    sources=materials(texts)
    reachability(sources[1],sources[2],sources[3])
    same,directions=compare(*sources)
    rows=station_table(*sources[:3],same,directions,texts)
    require(len(rows)==21,"站数")
    if options.show_table:
        print(*rows,sep="\n")
    if options.report:
        actual = [line for line in options.report.read_text(encoding="utf-8").splitlines()
                  if re.match(r"\| (?:心|肺|肝|脾|肾|胃|膀胱) [123] \|", line)]
        require(actual==rows,"逐站表格与原书复算不符")
        print("21 站正文、分项号、注释和运算与文稿一致")
    compare(*sources, spine="心", detail=False)
    case_check(entries,options.cases)
