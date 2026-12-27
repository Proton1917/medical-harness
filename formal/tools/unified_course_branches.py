"""按病传先后及逐站病位比较两读，区分原路径、有向关系与有传向标签的双模拟。"""
import argparse
from collections import Counter, defaultdict
import csv
from itertools import product, combinations
from pathlib import Path
import re

from unified_course_readings import materials, common, partitions
from unified_courses import FORMAL, CORPUS, NORMAL, require

EXCERPTS = FORMAL.parent / "docs/统一理论/病传分支引文.tsv"
P = {"心":"甲", "肝":"甲", "脾":"甲", "肺":"乙", "肾":"丙"}


def role_evidence(path, library, lines, cycle):
    with path.open(encoding="utf-8", newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    require(len(rows)==12, "病传分支外书引文")
    notes, files = defaultdict(list), {}
    for row in rows:
        name, number, text = row["书名"],int(row["段号"]),row["引文"]
        slug = name.replace("醫宗金鑑·","醫宗金鑑/")
        require(row["出处"]==f"https://jicheng.tw/tcm/book/{slug}/index.html"
                and row["篇次"] and row["语境"] and text and number>0, row)
        notes[name,number].append(text)
        if library:
            if name not in files:
                files[name]=(library/(name+".txt")).read_text(encoding="utf-8").splitlines()
            require(text in files[name][number-1], ("外书原段",name,number))
    if library:
        print("七部外书 12 段摘引已按电子本核实")
    else:
        print("依据 12 段摘引计算。未给 --library，未重核外书全文。")
    require("五藏相通，移皆有次，五藏有病，則各傳其所勝" in lines[413]
            and all(q in lines[415] for q in ("肺即傳而行之肝","肝傳之脾","脾傳之腎","腎傳之心",
                                             "心即復反傳而行之肺"))
            and "然其卒發者，不必治於傳，或其傳化有不以次。" in lines[416]
            and "五五二十五變及其傳化" in lines[417]
            and "腎乘心，心先病，腎為應，色皆如是。" in lines[2613], "病传、相乘与先病")
    jia, emotions = notes["針灸甲乙經",937]
    require("移皆不次" in jia and "則各傳其所勝" in jia and "然其卒發者，不必治。" in emotions,
            "文渊阁异文")
    def agents(s):
        return {m:x.translate(NORMAL) for m,x in re.findall(
            r"([怒悲喜恐憂])(?:，大虛)?則([腎肝肺脾心])氣乘矣",s)}
    raw = agents(lines[416])
    require(len(raw)==5 and raw==agents(emotions), "经文明列施乘五项")
    gao, = notes["黃帝素問直解",1268]
    zhang, = notes["黃帝內經素問集註",62]
    require("肝當作肺。肺當作肝。悲當作思。" in zhang and
            "怒則肝氣乘矣。悲則肺氣乘矣。" in zhang and
            "傳者以此傳彼，乘者以強凌弱" in notes["類經",873][0] and
            "志云。肝。當作肺。" in notes["素問識",923][0] and
            "簡按悲。不必改。" in notes["素問識",924][0],"传、乘及改字意见")
    def actions(s,pattern):
        return {e:(u.translate(NORMAL),v.translate(NORMAL)) for e,u,v in re.findall(pattern,s)}
    a = actions(gao,r"或因而([喜怒悲恐憂])大，[^。]+，則(.)氣乘(.)矣。")
    b = actions(zhang,r"([喜怒思恐憂])(?:大。則心氣虛。|則.氣傷。?)而(.)氣乘於(.)矣。")
    require({k:x for k,(x,_) in a.items()}==raw and len(b)==5 and
            set(a.values())==set(b.values())==set(cycle.items()), "五志施受")
    shared = a.keys() & b.keys()
    require(shared==set("喜怒恐憂") and [e for e in shared if a[e]!=b[e]]==["怒"]
            and a["怒"]==b["思"]==("肝","脾") and a["悲"]==b["怒"]==("肺","肝"), "共同触发条件")
    for q in (P, {x:(v=="甲") for x,v in P.items()}):
        require(q[a["怒"][0]]!=q[b["怒"][0]] and q[a["怒"][1]]==q[b["怒"][1]], "分施受")
    print("五志。高氏",a,"张志聪改读",b,"共同情志中仅怒不同")
    require("乘其所勝" in notes["註解傷寒論",179][0] and
            "反乘所不勝" in notes["註解傷寒論",179][0] and
            "木行乘土" in notes["註解傷寒論",821][0] and "木行乘金" in notes["註解傷寒論",823][0]
            and all("似有遺誤" in notes["醫宗金鑑·訂正仲景全書傷寒論註",i][0] for i in (777,779)),
            "纵横的解释及两条疑文")


def paths():
    signs, ling, gao, cycle, organs, _ = materials()
    pi = {x:x for x in cycle} | organs | {"膂膀胱":"肾"}
    series = [{s:[pi[s]]+[pi[x] for _,x in row] for s,row in book.items()} for book in (ling,gao)]
    forced = [(x,y) for s in signs for x,y in zip(series[0][s],series[1][s])]
    valid, best = common(tuple(cycle),forced)
    require(len(valid)==5 and best=={frozenset("心肝脾"),frozenset("肺"),frozenset("肾")}, "同答限制")
    return signs,ling,cycle,series,valid


def signatures(signs, ling, cycle, series):
    """各路径逐站，末站不再接末候。可见标签取间隔、传向两者的指定部分。"""
    expected = {
        ("无",False,False):([1,1,1,1],7),
        ("无",True,False):([7,6,3,1],7),
        ("组",False,False):([6,6,4,2],7),
        ("组",True,False):([7,7,6,2],7),
        ("脏",True,False):([10,10,10,4],4),
        ("组",True,True):([10,10,9,2],4)}
    for (code,time,direction),(numbers,count) in expected.items():
        sig={}
        for i,book in enumerate(series):
            for s,points in book.items():
                for t in range(3,-1,-1):
                    x = points[t]
                    obs = {"无":None, "组":P[x], "脏":x}[code]
                    continuation = None
                    if t<3:
                        y=points[t+1]
                        label = "同类" if x==y else "所胜" if cycle[x]==y else "所不胜"
                        d = ling[s][t][0]
                        continuation = (d if time else None,label if direction else None,sig[i,s,t+1])
                    sig[i,s,t] = (t,obs,continuation)
        by_stage=[len({sig[i,s,t] for i in (0,1) for s in signs}) for t in range(4)]
        good={s for s in signs if sig[0,s,0]==sig[1,s,0]}
        require(by_stage==numbers and good==(set(signs) if count==7 else set("心肺肝脾")),
                ("原路径双模拟",code,time,direction))
        print("当前读数、间隔、传向",code,time,direction,"分步和合计",by_stage,sum(by_stage),"同配起点",count)
        if (code,time,direction)==("组",True,False):
            check_codes(signs,ling,sig)


def check_codes(signs,ling,sig):
    """问原病候另带站次、上段间隔时能否保留当前及全部后续读数。"""
    stages=list(partitions((0,1,2,3)))
    gaps=list(partitions(tuple(sorted({d for row in ling.values() for d,_ in row}))))
    require(len(stages)==len(gaps)==15,"四项划分")
    cases=0
    for f,g in product(stages,gaps):
        keys, buckets = {}, defaultdict(set)
        for i,s,t in sig:
            word = ("起",s) if t==0 else ("候",signs[s][t-1])
            key = (word,f[t],g[ling[s][t-1][0]] if t else None)
            keys[i,s,t] = key
            buckets[key].add(sig[i,s,t])
        same = all(len(b)==1 for b in buckets.values())
        stable = all(sig[x][:2]==sig[y][:2] and
                     (x[2]==3 or (ling[x[1]][x[2]][0]==ling[y[1]][y[2]][0] and
                      keys[x[0],x[1],x[2]+1]==keys[y[0],y[1],y[2]+1]))
                     for x,y in combinations(sig,2) if keys[x]==keys[y])
        require(same==stable==(len({f[1],f[2],f[3]})==3 and g[1]!=g[3]), "站次及上段间隔充要条件")
        cases+=int(same)
    require(cases==40,"编码对数")
    print("固定以原病候或起病处为输入，225 种附加编码中可保表内后续者",cases)


def projectable(parts, edges, tag):
    """某一类内任取出发代表，各个标签下的后继类集合都必须相同。"""
    cells = {x:set() for x in parts}
    for x,y in edges:
        cells[x].add((tag[x,y],parts[y]))
    by_class = {}
    return all(by_class.setdefault(parts[x],answer)==answer for x,answer in cells.items())


def families(series,cycle,valid):
    def pairs(book):
        return {(x,y) for row in book.values() for x,y in zip(row,row[1:])}
    left,right = map(pairs,series)
    low = left | right
    forward = set(cycle.items())
    adjacent = forward | {(y,x) for x,y in forward}
    upper = adjacent | {(x,x) for x in cycle}
    full = set(product(cycle,repeat=2))
    require(len(left)==len(right)==8 and len(low)==10 and forward<=low<=upper, "原表有向对")
    names = {"".join(str(q[x]) for x in cycle):q for q in valid}
    require(list(cycle)==list("心肺肝脾肾") and set(names)=={"00000","00001","01000","01001","01002"},
            "依次合并甲乙丙")
    single,split,three = "00000","01001","01002"
    blank = {p:None for p in full}
    directions = {(x,y):("同" if x==y else "胜" if cycle[x]==y else "反" if cycle[y]==x else "余")
                  for x,y in full}
    def inspect(edges,tag=blank):
        return {k for k,q in names.items() if projectable(q,edges,tag)}
    require(all(inspect(t)=={single} for t in (left,right,low,forward,adjacent)), "原路和无同类对照")
    require(all(not inspect(t,directions) for t in (left,right,low)), "已见图的传向标签")
    require(inspect(upper)=={single,split} and inspect(upper,directions)=={single}, "相邻上界")
    print("两表去重与合并",len(left),len(right),len(low),"上界缺口",sorted(upper-low))
    need = {("心","肾"),("肝","肾"),("肝","肺"),("脾","肺")}
    for bound in (upper,full):
        extras = sorted(bound-low)
        total, fit, tagged, counts = 0,0,0, Counter()
        for n in range(len(extras)+1):
            for added in combinations(extras,n):
                edges=low | set(added)
                got=inspect(edges)
                labeled=inspect(edges,directions)
                total+=1
                counts.update(got)
                fit+=int(len(got)>1)
                tagged+=int(bool(labeled))
                two = any(("肝",x) in edges for x in "肺肾") and any(("肺",x) in edges for x in "肺肾")
                criteria = {single:True, split:two, three:need<=edges,
                            "00001":all((x,"肾") in edges for x in "心肺肝"),
                            "01000":all((x,"肺") in edges for x in "肝脾肾")}
                require(got=={k for k,v in criteria.items() if v},("后继分组",added))
                # 每处所胜唯一且都已出现。常值时每一脏还须同样具有所有已启用标签。
                other = {x for x,y in edges-upper}
                possible = upper<=edges and (not other or len(other)==5)
                require(labeled==({single} if possible else set()),("传向",added))
        expected = (32,8,1,[32,0,0,8,0]) if bound==upper else (32768,19712,244,[32768,4096,4096,18432,2048])
        require((total,fit,tagged,[counts[k] for k in sorted(names)])==expected,"补齐数")
        print("枚举关系、可保非常值、保标签后可行数及各划分相容数",total,fit,tagged,dict(counts))
    return low, inspect, single, split


def literature(lines,low,inspect,single,split):
    nj=(CORPUS/"难经.txt").read_text(encoding="utf-8").splitlines()
    sh=(CORPUS/"伤寒杂病论.txt").read_text(encoding="utf-8").splitlines()
    # 仅完整取“某脏欬不已则某腑受之”五句，不给后句三焦安一个脏类。
    organs = {a.translate(NORMAL):b.translate(NORMAL)
              for a,b in re.findall(r"(小腸|大腸|胃|膽|膀胱)者，([心肺脾肝腎])之府",nj[213])}
    cough = {(x.translate(NORMAL),organs[y.translate(NORMAL)]) for x,y in
             re.findall(r"([心肺脾肝腎])欬不已則(小腸|大腸|胃|膽|膀胱)受之",lines[797])}
    require(len(organs)==5 and "久欬不已則三焦受之" in lines[797] and cough=={(x,x) for x in P},
            "久咳移腑")
    require("水行乘火，金行乘木，名曰縱；火行乘水，木行乘金，名曰橫" in sh[77], "平脉法")
    trans = {}
    for i,clause in ((523,"〔108〕"),(525,"〔109〕")):
        require(sh[i-1].startswith(clause),clause)
        x,y,d = re.search(r"此(.)乘(.)也，名曰([縱橫])。",sh[i-1]).groups()
        trans[d]=(x,y)
    require(trans=={"縱":("肝","脾"),"橫":("肝","肺")}, "纵横")
    horizontal = set(trans.values())
    cold = {(x.translate(NORMAL),y.translate(NORMAL)) for x,y in re.findall(r"(.)移寒於(.)，",lines[784])}
    hot = {(x.translate(NORMAL),y.translate(NORMAL)) for x,y in re.findall(r"(.)移熱於(.)，",lines[785])}
    require(len(cold)==len(hot)==5 and ("肺","肾") in cold & hot,"气厥论寒热")
    rich=low|cough|horizontal
    require(len(rich)==13 and rich-low=={("肝","肺"),("肝","肝"),("肺","肺")}, "三种关系的并集")
    require(inspect(rich)=={single,split} and all(inspect(low|t)=={single} for t in (cough,horizontal))
            and inspect(rich-{("肝","肺")})==inspect(rich-{("肺","肺")})=={single}, "跨篇消去")
    # 让每一种语境各保留一个标签，包括同一对脏类在多处出现的情况。
    require(not set.intersection(*(inspect(r) for r in (low,cough,horizontal))), "保留语境")
    # 第二种独立取材，换用气厥论移寒或移热，分别核对。
    for t in (cold,hot):
        assembled = low|horizontal|t
        require(inspect(assembled)=={single,split} and inspect(assembled-{("肺","肾")})=={single}
                and inspect(assembled-{("肝","肺")})=={single},"肺及肾对照")
    print("跨篇有向对数。病传及高注加纵横，另配久咳、移寒、移热分别为",
          len(rich),len(low|horizontal|cold),len(low|horizontal|hot))


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--evidence",type=Path,default=EXCERPTS,help="病传分支引文 TSV")
    parser.add_argument("--library",type=Path,help="逐段核对电子本 TXT 目录")
    args=parser.parse_args()
    lines=(CORPUS/"黄帝内经.txt").read_text(encoding="utf-8").splitlines()
    signs,ling,cycle,series,valid=paths()
    role_evidence(args.evidence,args.library,lines,cycle)
    signatures(signs,ling,cycle,series)
    literature(lines,*families(series,cycle,valid))


if __name__=="__main__":
    main()
