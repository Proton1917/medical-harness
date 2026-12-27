"""只读四分书原文。比较各味的分类，保留完整出处及运算角色。"""
from global_ledger import require
from itertools import combinations
from outline import ROOT
import re

O, F = "肝心脾肺腎", "酸苦甘辛鹹"
V = range(5)
PAIRS = tuple(combinations(V, 2))


def sources():
    raw = {k: (ROOT / "corpus" / (k + ".txt")).read_text(encoding="utf-8").splitlines()
           for k in ("黄帝内经", "伤寒杂病论", "难经")}
    idx = {k: int(n)-1 for k, _, n, *_ in
           (s.split("\t") for s in (ROOT / "formal/outline.tsv").read_text(encoding="utf-8").splitlines())}

    def line(k):
        return raw[{"JG":"伤寒杂病论", "NJ":"难经"}.get(k[:2],"黄帝内经")][idx[k]]

    def taste(k, before="", after=""):
        values = re.findall(before + "([" + F + "])" + after, line(k))
        require(len(values) == 1, (k,before,after,values))
        return F.index(values[0])

    # 按五入排列。四十九难只读配位，“自入”承上文“脾主味”。
    require("脾主味" in line("NJ48.14") and "淡入胃" in line("LS78.7"), "未满足 '脾主味' in line('NJ48.14') and '淡入胃' in line('LS78.7')")
    for i, o in enumerate(O):
        require((F[i]+"入"+o) in line("SW21.37") and (F[i]+"入"+o) in line("LS78.7"), "未满足 F[i] + '入' + o in line('SW21.37') and F[i] + '入' + o in line('LS78.7')")
        require(("穀味"+F[i]+"，先走"+o) in line("LS56.2"), "未满足 '穀味' + F[i] + '，先走' + o in line('LS56.2')")
        require((("自入" if o=="脾" else "入"+o)+"為"+F[i]) in line("NJ48.14"), "未满足 ('自入' if o == '脾' else '入' + o) + '為' + F[i] in line('NJ48.14')")
        require(("青赤黃白黑"[i]+"色宜"+F[i]) in line("LS56.4"), "未满足 '青赤黃白黑'[i] + '色宜' + F[i] in line('LS56.4')")
    require("其味鹼" in line("NJ30.16"), "未满足 '其味鹼' in line('NJ30.16')")
    ban, color, need, add, drain = [], [], [], [], []
    for i, o in enumerate(O):
        prefix = o+"色"+"青赤黃白黑"[i]+"，宜食"
        ban.append(taste("LS56.5",o+"病禁"))
        color.append(taste("LS56.5",prefix))
        require(ban[i] == taste("JG24.3",o+"病禁"), "未满足 ban[i] == taste('JG24.3', o + '病禁')")
        require(color[i] == taste("SW21.34",prefix), "未满足 color[i] == taste('SW21.34', prefix)")
        key = "SW21."+str(23+i)
        need.append(taste("SW21."+str((20,21,21,22,22)[i]),o+"苦[^。，]+，急食"))
        add.append(taste(key,after="補之"))
        drain.append(taste(key,after="寫之"))
        require(add[i]==taste(key,o+"欲.，急食"), "未满足 add[i] == taste(key, o + '欲.，急食')")
        require(("木火土金水"[i]+"位之主，其寫以"+F[drain[i]]+"，其補以"+F[add[i]]) in line("SW74C.21"), "未满足 '木火土金水'[i] + '位之主，其寫以' + F[drain[i]] + '，其補以' + F[add[i]] in line('SW74C.21')")
    # 五走按受者反查。五禁和五裁的语气、用量不参与这一步。
    walk = set()
    for t in "筋骨肉氣血":
        i = taste("SW21.42",after="走"+t)
        require(i == taste("LS60.18",after="走"+t), "未满足 i == taste('LS60.18', after='走' + t)")
        j = taste("LS78.7",after="走"+t)
        if i!=j:
            walk.add(tuple(sorted((i,j))))
    require("故鹹入而走血矣" in line("LS60.20") and "故苦入而走骨" in line("LS60.22"), "未满足 '故鹹入而走血矣' in line('LS60.20') and '故苦入而走骨' in line('LS60.22')")
    require("酸入肝，焦苦入心，甘入脾。" in line("JG01A.3"), "未满足 '酸入肝，焦苦入心，甘入脾。' in line('JG01A.3')")
    require("肝虛則用此法，實則不在用之。" in line("JG01A.3"), "未满足 '肝虛則用此法，實則不在用之。' in line('JG01A.3')")
    require("助用焦苦，益用甘味之藥調之。" in line("JG01A.3"), "未满足 '助用焦苦，益用甘味之藥調之。' in line('JG01A.3')")
    liver = {tuple(sorted((add[0],taste("JG01A.3","補用"))))}
    # 六十九难另属经法。仅比较五十三难所列子母位置，不据此开方。
    require("虛者補其母，實者瀉其子" in line("NJ69.3"), "未满足 '虛者補其母，實者瀉其子' in line('NJ69.3')")
    child = [None]*5
    s = line("NJ53.3").split("假令心病傳脾，")[1]
    organs = "心脾"+"".join(re.findall("傳([肝心脾肺腎])", s))
    require(organs == "心脾肺腎肝心", "未满足 organs == '心脾肺腎肝心'")
    for p,q in zip(organs, organs[1:]):
        child[O.index(p)] = O.index(q)
    ops = dict(补=add,泻=drain,脏病禁=ban,脏色宜=color,所苦急食=need,
               母位=[child.index(i) for i in V],子位=child)
    return ops, walk, liver


def partitions(p=(0,)):
    if len(p) == 5:
        yield p
    else:
        for t in range(max(p)+2):
            yield from partitions(p+(t,))


def relation(p):
    return frozenset((x,y) for x,y in PAIRS if p[x]==p[y])


def stable(p,f):
    return all(p[x]!=p[y] or p[f[x]]==p[f[y]] for x,y in PAIRS)


def finest(edges, maps):
    p = list(V)
    while True:
        before = tuple(p)
        pairs = set(edges)
        for x,y in relation(p):
            pairs.update((f[x],f[y]) for f in maps)
        for x,y in pairs:
            low,high=sorted((p[x],p[y]))
            p = [low if q==high else q for q in p]
        if tuple(p)==before:
            return relation(p)


def label(p):
    return "｜".join("".join(F[i] for i in V if p[i]==j) for j in sorted(set(p))).replace("鹹","咸")


def four_books(ops,walk,liver):
    """从四份分书标记出发。只在同题、同一外给脏或同一受者处对齐。"""
    table={(s,i):5*s+i for s in range(4) for i in V}
    # 素问/灵枢按五入与先走，难经按四十九难，金匮按脏病禁味。
    links=[((p,i),(q,i)) for p,q,f in ((0,1,V),(0,2,V),(1,3,ops["脏病禁"]),(0,1,ops["脏色宜"])) for i in f]
    # 酸入肝、甘入脾另对照。焦苦保持原词。
    links.extend([((0,0),(3,0)),((0,2),(3,2))])
    def merge(a,b):
        x,y=table[a],table[b]
        for k in table:
            if table[k]==y:table[k]=x
    for a,b in links:merge(a,b)
    require(all(table[s,i]==table[0,i] for s in range(4) for i in V), '未满足 all((table[s, i] == table[0, i] for s in range(4) for i in V))')
    require(len(set(table.values()))==5, '未满足 len(set(table.values())) == 5')
    for i,j in walk:merge((0,i),(1,j))
    require(len(set(table.values()))==4, '未满足 len(set(table.values())) == 4')
    for i,j in liver:merge((0,j),(3,i))
    require(len(set(table.values()))==3, '未满足 len(set(table.values())) == 3')
    print("四分书20个位置按脏、再按五走、再令补肝同标，分别归为5、4、3类")


def main():
    ops,w,l=sources()
    four_books(ops,w,l)
    require(w=={(1,4)} and l=={(0,3)}, '未满足 w == {(1, 4)} and l == {(0, 3)}')
    print("肝、心、脾、肺、肾。按本位编号列各项取值")
    for name,f in ops.items():
        print(name,"".join((O if name.endswith("位") else F)[i] for i in f))
    parts={relation(p):p for p in partitions()}
    require(len(parts)==52, '未满足 len(parts) == 52')
    eligible = {r:{k for k,f in ops.items() if stable(p,f)} for r,p in parts.items()}
    count=0
    for edges in (set(),w,l,w|l):
        for n in range(len(ops)+1):
            for chosen in combinations(ops,n):
                valid=[r for r in parts if edges<=r and set(chosen)<=eligible[r]]
                r=finest(edges,[ops[k] for k in chosen])
                require(r in valid and all(r<=t for t in valid), '未满足 r in valid and all((r <= t for t in valid))')
                count+=1
    print("核对",len(parts),"种划分和",count,"种条件。补泻同时可继承的全部划分")
    both=[p for r,p in parts.items() if {"补","泻"}<=eligible[r]]
    require(len(both)==5, '未满足 len(both) == 5')
    print("，".join(map(label,both)))
    print("附加条件、无操作、补、泻、补与泻、脏病禁、脏色宜、所苦急食")
    for name,e in (("五走",w),("补肝同标",l),("两项并用",w|l)):
        print(name,*[label(parts[finest(e,[ops[k] for k in tags])])
                     for tags in [(),("补",),("泻",),("补","泻"),("脏病禁",),("脏色宜",),("所苦急食",)]])
    joint=parts[finest(w,[ops["补"],ops["泻"]])]
    require(label(joint)=="酸｜苦甘咸｜辛", "未满足 label(joint) == '酸｜苦甘咸｜辛'")
    require(eligible[relation(joint)]=={"补","泻"}, "未满足 eligible[relation(joint)] == {'补', '泻'}")
    for name,f in ops.items():
        if name.endswith("位"):
            continue
        # 给定脏名，判断候选味是不是表列那一味。未列不作医学上的明否。
        exact=[O[i] for i in V if sum(joint[t]==joint[f[i]] for t in V)==1]
        print("只知候选味类仍可精确核对",name,"".join(exact))
    def same(p):
        return "".join(O[i] for i in V if p[ops["补"][i]]==p[ops["脏病禁"][i]])
    require(same(V)=="肝心" and all(same(p)=="肝心腎" or len(same(p))==5 for p in both if w<=relation(p)), "未满足 same(V) == '肝心' and all((same(p) == '肝心腎' or len(same(p)) == 5 for p in both if w <= relation(p)))")
    print("所欲急食与脏病禁，原味重合",same(V),"三类重合",same(joint))


if __name__=="__main__":
    main()
