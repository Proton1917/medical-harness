"""原有连续案组的日期联合检验。默认只用随附短引，--pages 可另核张、王、吴三书原页。"""
from argparse import ArgumentParser
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
from global_ledger import require
from unified_cases import DISPUTED, check_lean, check_page, load_cases
from unified_event_clock import NOW, ONSET, span
from unified_history import Histories


# 每一项分别给实际诊次、原时间位、按一日起计的病日、所据分项及原文片段。
QUESTIONS = (
    ("F4", 41274, (4,5), "JG03.4@2", "或病四、五日而出"),
    ("F7", 5584, (6,), "SW31.7@10", "六日，厥陰受之"),
    ("F10", 34861, (5,6), "SH03.24@1", "凡得時氣病，至五六日"),
)
ORDINAL = {4:5571, 7:5595, 12:5616, 13:36707}
WANG = (
    ("W04", ("W32","W35"), (12,13), ("溫邪十二日", "症交十三日")),
    ("W08", ("W64","W66","W68"), (4,7), ("症方四日", "症交七日")),
    ("W10", ("W73","W76","W78","W82"), (7,13), ("症交七日", "症交十三日")),
)

# 段号沿用原逐诊表，按门内正文计。多段短引分别核对，不拼成一句。
# 张聿青医案卷一〈风温〉、王旭高临证医案卷之一〈温邪门〉、吴鞠通医案卷一〈风温〉与卷五〈伤寒〉。
QUOTES = {
    "Z92": ("四日前忽然熱起", "病屬風溫，方在五日"),
    "Z97": ("三診　昨進大劑泄熱",),
    "W32": ("秦　溫邪十二日",),
    "W35": ("又　昨用甘寒生津扶正", "症交十三日"),
    "W64": ("高　舌白，口渴，咽痛。濕溫化熱，症方四日。",),
    "W66": ("又　溫邪挾積化燥。昨服藥後戰汗不透",),
    "W68": ("症交七日", "昨午投生津達邪一劑，今結胸症已具。"),
    "W73": ("楊　胸悶頭痛，寒熱往來", "症交七日"),
    "W76": ("得汗得便",),
    "W78": ("又　用和胃化邪法，一劑頗安，二劑反劇。",),
    "W82": ("又　症交十三日，身熱不揚",),
    "F1": ("初六日　風溫，脈浮數，邪在上焦。",),
    "F4": ("初七日　風溫誤汗，昨用芳香逐穢，雖見小效，究未能解。今日脈沉數，乃上行極而下也，渴甚。",),
    "F7": ("初八日　大勢已解，余焰尚存，今日脈浮，邪氣還表。",),
    "F10": ("初九日　脈沉數有力，邪氣入里，舌老黃微黑，可下之。",),
    "F13": ("初十日　昨服增液，黑糞已下。舌中黑邊黃，口渴，面赤，脈浮",),
    "C11": ("初九日　昨服開肺與大腸痹法",),
    "C14": ("初八日　舌苔仍有新白",),
}


def materials(pages=None):
    cases = load_cases()
    terms = check_lean(cases)
    visits = {v.ref:v for _,line in cases.values() for v in line}
    require(len(visits)==216 and len(cases)==72 and QUOTES.keys()<=visits.keys(), "三书四门记录范围有变")
    if pages is not None:
        zhang, wang, wu = map(Path, pages)
        for book,page in zip("ZWFC", (zhang,wang,wu,wu)):
            rows = check_page(book, page, cases, terms)
            ids = [k for k in visits if k[0]==book]
            require(len(ids)==len(rows), "原段与诊次错位")
            for key,row in zip(ids,rows):
                require(all(q in row for q in QUOTES.get(key,())), ("原文不符",key))
    print("逐诊底表",len(cases),"组",len(visits),"诊，日期短引",sum(map(len,QUOTES.values())),
          "已逐页核对" if pages is not None else "据随附摘录")
    def has(ref, phrase):
        return any(phrase in q for q in QUOTES[ref])
    for group, tags, _, anchors in WANG:
        seq = tuple(v.ref for v in cases[group][1][:len(tags)])
        require(seq == tags and DISPUTED.isdisjoint(tags) and
                has(tags[0],anchors[0]) and has(tags[-1],anchors[1]), group)
    require(has("W66","昨服藥後戰汗不透") and has("W68","昨午投生津達邪一劑")
            and has("W78","一劑頗安，二劑反劇"), "王案剂次或时间字样有变")
    require(has("Z92","四日前忽然熱起") and has("Z92","方在五日")
            and has("Z97","三診　昨進大劑泄熱"), "张案原句有变")
    require(has("C11","初九日") and has("C14","初八日") and
            {"C9","C11","C14"} <= DISPUTED, "日期存疑处不能连用")

    # 沿用〈风温〉首案已核的五诊输入。初九可下、初十黑粪已下均未指定为一次施下。
    given = {"F1":[49490,33816,58248],"F4":[49490,58023,17898],"F7":[3289],
             "F10":[53142],"F13":[51150,2445,3289]}
    events = {k:dict(patient="风温首案",course="一",episode="本次",time=[i,0],observations=obs)
              for i,(k,obs) in enumerate(given.items(),6)}
    events["F4"]["history"]=[35052]
    ids = tuple(v.ref for v in cases["F01"][1][:5])
    require(tuple(events)==ids and DISPUTED.isdisjoint(ids), "吴案诊次或断点有变")
    for i,(ref,day) in enumerate(zip(ids,("初六日","初七日","初八日","初九日","初十日")),6):
        require(QUOTES[ref][0].startswith(day) and events[ref]["time"]==[i,0], ref)
    require(has("F4","昨用芳香逐穢") and has("F13","昨服增液"), "续诊依据有变")
    return events


def onset_test(engine, reading, events):
    questions = [[k,x] for k,x,*_ in QUESTIONS]
    def run(ask):
        r = engine.run(dict(events=events,ask=ask,readings=[reading]))["results"][reading]
        require(r["status"]=="model" and not any(z["supplied"] for z in r["answers"]), "试问不是诊录")
        return r
    r = run(questions)
    solver = engine.solvers[reading]
    dates = []
    for ref,x,days,key,quote in QUESTIONS:
        loc = engine.corpus.locations[key.split("@")[0]]
        item, = [i for i in loc["items"] if i["id"]==key]
        require(quote in item["quote"] and solver.atoms[x][0]=="time" and -x in solver.negative
                and solver.parts[x]==([],span(ONSET,NOW,min(days)-1,max(days)-1),[]), (key,x))
        require(any(key in solver.laws[j][3] and x in solver.laws[j][0] for j in solver.indices),
                ("原条没有使用该日标",key))
        dates.append({events[ref]["time"][0]-n+1 for n in days})

    # 除有限集中的各日起，其他起病日等价于一个更早的代表。
    union = set.union(*dates)
    domain = {o for o in union|{min(union)-1} if o<=min(e["time"][0] for e in events.values())}
    words = {"".join(w) for w in product("+-0",repeat=3)}
    def fits(w,o):
        return all(c=="0" or (c=="+")==(o in d) for c,d in zip(w,dates))
    allow = {w for w in words if any(fits(w,o) for o in domain)}
    require(set(r["feasible"])==allow, "完整表与仅用日期的判断不合")
    for word, trial in r["tests"].items():
        if word not in allow:
            require(trial["status"]=="incompatible" and trial["reason"]=="day", ("非日期障碍",word))
            continue
        clock = r["clocks"][trial["clock"]]
        o, = [value[0] for p,value in zip(clock["points"],clock["stamps"]) if p[0]==ONSET]
        require(fits(word,o), ("共同日期见证不符",word,o))
    by_size = {}
    for size in (1,2):
        rows = words.copy()
        for positions in combinations(range(3),size):
            result = run([questions[i] for i in positions])
            def restrict(w):
                return "".join(w[i] for i in positions)
            require({restrict(w) for w in allow}==set(result["feasible"]), "分问投影不合")
            rows = {w for w in rows if restrict(w) in result["feasible"]}
        by_size[size] = rows
    require(by_size[2]-allow=={"+--"}, "逐对核验的遗漏变化")
    complete = {w for w in allow if "0" not in w}
    keys = [p for n in range(4) for p in combinations(range(3),n)
            if len({tuple(w[i] for i in p) for w in complete})==len(complete)]
    require(keys == [(0,2),(0,1,2)] and all((w[1]=="+") == (w[0]=="+" and w[2]=="-")
                                          for w in complete), "完整日标的最少分辨项改变")
    require({w[1] for w in allow if w[0]=="+" and w[2]=="-"}=={"+","0"}, "漏记被误当明否")
    print(reading, "吴案同一起病日",list(map(sorted,dates)), "单问拼合、逐对、合问", len(by_size[1]),
          len(by_size[2]),len(allow),"逐对仍漏",sorted(by_size[2]-allow),"只看明给与明否",sorted(complete),
          "完整日标最小问题集",[questions[i] for i in keys[0]],flush=True)


def interval_test(engine,reading):
    for group,ids,(a,b),_ in WANG:
        # 这里只取两端明载的病日和中间诊序，不把昨服等同于上次所开，也不转诊断。
        def run(days):
            events = {ref:dict(patient=group, course="同案",episode="本次",time=[n,i])
                      for i,(ref,n) in enumerate(zip(ids,days))}
            for ref,n in ((ids[0],a),(ids[-1],b)):
                events[ref]["history"]=[ORDINAL[n]]
            return engine.run(dict(events=events,readings=[reading]))["results"][reading]
        feasible = set()
        for internal in combinations_with_replacement(range(a,b+1),len(ids)-2):
            days = (a,*internal,b)
            result = run(days)
            require(result["status"]=="model", (group,days))
            clock = result["clocks"][result["base"]["clock"]]
            starts = [v[0] for p,v in zip(clock["points"],clock["stamps"]) if p[0]==ONSET]
            require(starts==[1],("两端未共用同一起点",group,days))
            feasible.add(tuple(j-i for i,j in zip(days,days[1:])))
        for n in (a,b):
            require(engine.solvers[reading].parts[ORDINAL[n]]==([],span(ONSET,NOW,n-1,n-1),[]),
                    ("病日词号变化",n))
        # 将末端推迟一日但仍称原病日，只是对程序的反向检验。
        miss=run([a]*(len(ids)-1)+[b+1])
        require(miss["status"]=="incompatible" and miss["base"]["reason"]=="day", "漏验同一起病日")
        for order in (False,True):
            good={t for t in feasible if not order or min(t)>0}
            mixed=set(product(*(set(col) for col in zip(*good))))
            require({z for z in mixed if sum(z)==b-a}==good,"共用日期的逆向恢复失效")
            print(reading,group,"不同日" if order else "可同日","分问、联合",len(mixed),len(good),
                  "可行日差示例",min(good),max(good),flush=True)


def run(pages=None):
    visits=materials(pages)
    engine=Histories()
    for name in ("joint","candidate","scoped"):
        onset_test(engine,name,visits)
        interval_test(engine,name)
        engine.solvers.clear()


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--pages", nargs=3, type=Path, metavar=("Zhang.html","Wang.html","Wu.html"),
                        help="用指定的本地三书原页逐段核对引文，顺序为张、王、吴")
    run(parser.parse_args().pages)


if __name__=="__main__":
    main()
