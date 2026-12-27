"""同名且主列量比一致后，复核多少个次序位置能取回逐位药名和处理记载。"""
from global_ledger import require
from itertools import combinations
from collections import defaultdict, Counter
from fractions import Fraction as F
from unified_dose_operations import stable, partition_keys
from outline import ROOT
from lookup import read_document
from unified_recipes import catalogue
from unified_formula_scale import compare,operand,EQUAL,EMPTY,SJ,JW,WULING
from unified_herb_action import selected

def table(doc):
    forms,_=catalogue(doc)
    g=doc["global"]
    rs=g["recipes"]
    items={it["id"]:it for loc in doc["research"]["locations"] for it in loc["items"]}
    refs=g["objects"]["index"]["recipes"]
    used={k for recipe in refs for slot in recipe for k in slot}
    richer={}
    outside=[]
    for i,r in enumerate(rs):
        name,slots=forms[i]
        for k in r["clauses"]:
            it=items[k]
            f=selected(g,it)
            if k in used or f["relation"]!="处理":
                continue
            positions=[p for p,(d,q,c) in enumerate(slots) if f["subject"][1]==it["subject"]==name+"中"+d[0]]
            if not positions:
                outside.append(k)
                continue
            p,=positions
            anchor,=[items[a] for a in refs[i][p] if g["citations"][a]["role"]=="member"]
            require((i,p) not in richer and f["recipe"]==i and f["time"] is None, "未满足 (i, p) not in richer and f['recipe'] == i and (f['time'] is None)")
            require(anchor["id"].split("@")[0]==k.split("@")[0], "未满足 anchor['id'].split('@')[0] == k.split('@')[0]")
            require(anchor["start"]<=it["start"]<it["end"]<=anchor["end"], "未满足 anchor['start'] <= it['start'] < it['end'] <= anchor['end']")
            require(f["mode"] in ("陈述","否定") and f["object"]==["action",it["object"]], "未满足 f['mode'] in ('陈述', '否定') and f['object'] == ['action', it['object']]")
            richer[i,p]=("preparation" if f["mode"]=="陈述" else "negative", it["object"])
    require(outside==["JG05.49@9","JG07.61@8"] and len(richer)==99, "未满足 outside == ['JG05.49@9', 'JG07.61@8'] and len(richer) == 99")
    enhanced=[(name,tuple((d,q,tuple(sorted(c+((richer[i,p],) if (i,p) in richer else ()))))
                          for p,(d,q,c) in enumerate(slots))) for i,(name,slots) in enumerate(forms)]
    require(len(set(enhanced))==515, '未满足 len(set(enhanced)) == 515')
    return forms,enhanced,[r["occurrences"][0]["locations"][0] for r in rs]

def compare_slots(forms,keys):
    bags=defaultdict(list)
    doses={}
    for i,(name,slots) in enumerate(forms):
        bags[tuple(sorted(d for d,q,c in slots))].append(i)
    same={(i,j) for group in bags.values() for i,j in combinations(group,2)}
    for i in {x for pair in same for x in pair}:
        doses[i]={d[0]:operand(keys[i][:2],q,True) for d,q,c in forms[i][1] if d[1]=="member"}
    good=set()
    for i,j in sorted(same):
        require(len(doses[i])==len(doses[j])==len(forms[i][1]), '未满足 len(doses[i]) == len(doses[j]) == len(forms[i][1])')
        tag,gaps,_=compare((i,j),(doses[i],doses[j]))
        if not gaps and tag in (EQUAL,EMPTY,SJ,JW,WULING):good.add((i,j))
    named={(i,j) for i,j in good if forms[i][0]==forms[j][0]}
    require((len(same),len(good),len(named))==(108,50,36), '未满足 (len(same), len(good), len(named)) == (108, 50, 36)')
    return named

def groups(pairs):
    parent=list(range(524))
    def root(a):
        while parent[a]!=a:a=parent[a]
        return a
    for i,j in pairs:parent[root(i)]=root(j)
    sets=defaultdict(list)
    for i in range(524):sets[root(i)].append(i)
    require(pairs=={p for g in sets.values() for p in combinations(g,2)}, '未满足 pairs == {p for g in sets.values() for p in combinations(g, 2)}')
    return Counter(map(len,sets.values()))

def probes(forms,keys,pairs,rich):
    require(groups(pairs)=={1:458,2:30,3:2}, '未满足 groups(pairs) == {1: 458, 2: 30, 3: 2}')
    print("制本分组",groups(pairs))
    for kind in (0,1):
        edges=defaultdict(list)
        for i,j in sorted(pairs):
            selected=lambda s: (s[0],s[2]) if kind else s[0]
            letters=tuple(k for k,(a,b) in enumerate(zip(forms[i][1],forms[j][1]),1) if selected(a)!=selected(b))
            edges[letters].append((i,j))
        retained=set(edges.pop((),[]))
        compulsory={e[0] for e in edges if len(e)==1}
        universe=sorted({k for e in edges for k in e})
        covers=[pick for n in range(len(universe)+1) for pick in combinations(universe,n)
                if all(set(pick)&set(e) for e in edges)]
        require(len(universe)==9, '未满足 len(universe) == 9')
        n=min(map(len,covers))
        minima=[pick for pick in covers if len(pick)==n]
        print("药名与处理" if kind else "药名",len(retained),groups(retained),"差异集合",len(edges),"可问",universe,
              "最少",n,"解",minima,"单差",compulsory)
        require(groups(retained)==({1:504,2:10} if kind else {1:483,2:19,3:1}), '未满足 groups(retained) == ({1: 504, 2: 10} if kind else {1: 483, 2: 19, 3: 1})')
        print("未分开的对",sorted(retained))
        if not kind:
            require(minima==[(3,6)] and len(retained)==22, '未满足 minima == [(3, 6)] and len(retained) == 22')
        else:
            require(len(retained)==10 and {(59,222),(134,366)}<=retained, '未满足 len(retained) == 10 and {(59, 222), (134, 366)} <= retained')
            if rich:
                require(minima==[(1,2,3,4,5,8),(1,2,3,5,6,8)], '未满足 minima == [(1, 2, 3, 4, 5, 8), (1, 2, 3, 5, 6, 8)]')
                require(compulsory=={1,2,3,5,8}, '未满足 compulsory == {1, 2, 3, 5, 8}')
            else:
                require(minima==[(1,2,3,4,5,8)], '未满足 minima == [(1, 2, 3, 4, 5, 8)]')
        for e,rs in sorted(edges.items()):
            if rich and (not kind or len(e)==1 or e==(4,6)):
                print(e,[(i,j,forms[i][0],keys[i],keys[j]) for i,j in rs])
            if rich and kind and (len(e)==1 or e==(4,6)):
                i,j=rs[0]
                for k in e:
                    print("分别读",k,selected(forms[i][1][k-1]),selected(forms[j][1][k-1]))
    return retained

def wuling(forms):
    # 指定的操作只是顺读主列；次序不指投药先后。
    fields=lambda i:tuple(x[0] for x,q,c in forms[i][1])
    sh,jg,wb=map(fields,(32,232,404))
    require(sh==("猪苓","泽泻","白术","茯苓","桂枝"), "未满足 sh == ('猪苓', '泽泻', '白术', '茯苓', '桂枝')")
    require(jg==("泽泻","猪苓","茯苓","白术","桂枝"), "未满足 jg == ('泽泻', '猪苓', '茯苓', '白术', '桂枝')")
    require(wb==("猪苓","赤术","茯苓","泽泻","桂枝"), "未满足 wb == ('猪苓', '赤术', '茯苓', '泽泻', '桂枝')")
    labels=partition_keys(frozenset((x,y)) for x,y in zip(sh,jg))
    require(all(labels[i]==labels[j] for i,x in enumerate(sh) for j,y in enumerate(jg) if x==y), '未满足 all((labels[i] == labels[j] for (i, x) in enumerate(sh) for (j, y) in enumerate(jg) if x == y))')
    require({frozenset((x,y)) for x,y in zip(sh,jg)}=={
            frozenset(("猪苓","泽泻")),frozenset(("茯苓","白术")),frozenset(("桂枝",))}, "未满足 {frozenset((x, y)) for (x, y) in zip(sh, jg)} == {frozenset(('猪苓', '泽泻')), frozenset(('茯苓', '白术')), frozenset(")
    # 末位自环只为了把操作写成全函数，另记末位标志。
    nxt=tuple(min(x+1,4) for x in range(5))
    shared,order=stable(labels,(nxt,),False)
    require(len(set(shared))==1, '未满足 len(set(shared)) == 1')
    eq,finer=stable(tuple(int(k==4) for k in range(5)),(nxt,),True)
    require(len(set(eq))==5, '未满足 len(set(eq)) == 5')
    print("五苓散，同位同问三组，顺读只剩常量",order,"保留末位并可顺读，所需位置",finer)
    # 上层只取配比与第二位，第一位各保留其名。原目录中两名不同。
    require(fields(257)==("茵陈蒿末","五苓散") and fields(435)==("茵陈末","五苓散"), "未满足 fields(257) == ('茵陈蒿末', '五苓散') and fields(435) == ('茵陈末', '五苓散')")
    a=(ROOT / "corpus/伤寒杂病论.txt").read_text(encoding="utf-8").splitlines()
    b=(ROOT / "corpus/温病条辨.txt").read_text(encoding="utf-8").splitlines()
    require("茵陳蒿末（十分）　五苓散（五分）（方見痰飲中。）" in a[2509], "未满足 '茵陳蒿末（十分）\\u3000五苓散（五分）（方見痰飲中。）' in a[2509]")
    require("五苓散方見前" in b[806] and "茵陳末（十分）　五苓散（五分）" in b[807], "未满足 '五苓散方見前' in b[806] and '茵陳末（十分）\\u3000五苓散（五分）' in b[807]")
    require("豬苓（三分，去皮）" in a[2266] and "桂枝（二分，去皮）" in a[2266], "未满足 '豬苓（三分，去皮）' in a[2266] and '桂枝（二分，去皮）' in a[2266]")
    require("豬苓（一兩）" in b[642] and "桂枝（五錢）" in b[642] and "足前成二兩" in b[689], "未满足 '豬苓（一兩）' in b[642] and '桂枝（五錢）' in b[642] and ('足前成二兩' in b[689])")
    require(F(2,3)!=F(5,10), '未满足 F(2, 3) != F(5, 10)')
    print("茵陈五苓散外层同为10比5，回指本书五苓散，桂枝与猪苓分别2/3和1/2。")
    require("以水八升，煮取三升，分溫二服" in a[2571], "未满足 '以水八升，煮取三升，分溫二服' in a[2571]")
    require("水八升，煮取二升，分溫二服" in b[1181], "未满足 '水八升，煮取二升，分溫二服' in b[1181]")
    require("瓜蒂（二十個）" in a[1625] and "瓜蒂（二十個）" in b[323], "未满足 '瓜蒂（二十個）' in a[1625] and '瓜蒂（二十個）' in b[323]")
    require("去滓，頓服" in a[1626] and "先服一杯，不吐再服，吐停後服" in b[324], "未满足 '去滓，頓服' in a[1626] and '先服一杯，不吐再服，吐停後服' in b[324]")
    print("黄土汤二服同答，取液分数3/8与1/4；一物瓜蒂汤同二十个，顿服与先服一杯不同。")

def run():
    plain,rich,keys=table(read_document())
    pairs=compare_slots(plain,keys)
    old=probes(plain,keys,pairs,False)
    new=probes(rich,keys,pairs,True)
    require(old-new=={(92,473)} and new-old=={(263,492)}, '未满足 old - new == {(92, 473)} and new - old == {(263, 492)}')
    require(groups(old|new)=={1:502,2:11} and groups(old&new)=={1:506,2:9}, '未满足 groups(old | new) == {1: 502, 2: 11} and groups(old & new) == {1: 506, 2: 9}')
    print("两套药位读法最细共同分组及同时保两套答案分组",groups(old|new),groups(old&new))
    wuling(rich)
if __name__=='__main__':run()
