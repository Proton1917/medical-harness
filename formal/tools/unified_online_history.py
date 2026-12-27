"""按本诊身热、汗出更新。出典和七处断接方案只供查询。默认重放短证书，无求解器依赖。"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from itertools import combinations
from unified_progression import DISPUTED, check_lean, key, load_cases, require, residual, segments

CHARS = "0123456789ABCDEFGHIJKLMNOPQRSTU"
SIGNS = ("++","+-","+.","-+","-.",".+",".-","..")
# 第零行是复位状态。下划线代表全体实际前缀都没有要求这项转移。
MAIN = """123_1425 6_4_77_7 89_____9 8_8_8_88 _____8_6 ___87A_B __A__E9E ____F__C
_______D ___8__D2 _____3_8 __G____H __D____I __J____J ___H_K_L _____I_G
K______M _______N __K____H _______O __M_____ _______P _______Q ____R__R
_______S _______T _____E_R __G_7__K _______U _______F _______L"""
SECOND = """123_1425 6_4_77_7 89_____9 8_8_8_88 _____8_6 ___87A_B __A__E9F ____G__C
_______D ___8__D2 _____H_8 __I____J __D____E __K____K _____L_J __LJ___M
_____F_I __I_7__L L______N _______O _______P __N_____ _______Q _______R
____H__H _______S _______T _____F_H _______U _______G _______M"""
VISITS = """123B4567 8_5__4_9 A0J____C A_B_A_AB ____1__C _____B_D __K____8 ___BCE_F
__E____A _____L_4 __9_R__L _______2 __J_1__I __L__91G _____A_B __H____I
_______M ___I___6 _______N _____H_O _______G _______J _______P ____A__A
D______K _______Q _______S __L_1__O _______T _____R_R"""
# 张案段号指定一段原始病史，0 单指空前缀。
ANCHORS = (0,2,4,6,8,16,18,20,22,24,26,28,30,32,34,36,38,40,42,45,47,57,63,
           70,78,88,95,130,132,134,136)


def profiles(cases):
    """三个固定门及吴氏伤寒门每种断接。只用原来已有段，断处另从空前缀起。"""
    cuts = sorted(DISPUTED,key=lambda x:int(x[1:]))
    raw = {b:list(segments(cases,b,())) for b in "ZWF"}
    for mask in range(1<<len(cuts)):
        raw[mask] = list(segments(cases,"C",{x for i,x in enumerate(cuts) if mask>>i&1}))
    return raw,{b:residual(d) for b,d in raw.items()}


def lower_bound(raw,rows):
    history = {0:()}
    for _,seq,refs in raw["Z"]:
        for i,x in enumerate(refs):
            history[int(x[1:])] = seq[:i+1]
    proofs = {i:history[i] for i in ANCHORS}
    require(len(set(proofs.values()))==31, "下界前缀数改变")
    pairs=[]
    for i,j in combinations(ANCHORS,2):
        a,b=proofs[i],proofs[j]
        if set(rows["Z"][a])!=set(rows["Z"][b]):
            continue
        require(a in rows["W"] and b in rows["W"] and
                set(rows["W"][a])!=set(rows["W"][b]),("两前缀未分开",i,j))
        pairs.append((i,j))
    require(pairs==[(88,136),(95,134)],("跨门区分改变",pairs))
    return proofs


def transition(text):
    items=text.split()
    require(len(items) in (30,31) and all(len(row)==len(SIGNS) for row in items),"转移表宽度")
    step={(CHARS[i],a):v for i,row in enumerate(items) for a,v in zip(SIGNS,row) if v!="_"}
    require(all(t in CHARS[:len(items)] for t in step.values()),"目标越界")
    return step


def online(step, seq):
    """只读身份无关的两个符号。本函数没有门名、案号、日期、长度或首尾标志。"""
    q="0"
    yield q
    for a in seq:
        require((q,a) in step, ("给定状态没有登记这种后继",q,a))
        q=step[q,a]
        yield q


def kernel(count):
    """由完整后缀的频数取得在此中止的频率和下一诊各符号频率。"""
    freq=Counter()
    for u,n in count.items():
        freq[u[0] if u else None]+=n
    return {a:Fraction(n,sum(freq.values())) for a,n in freq.items()}


def verify(raw,rows,proofs,text,start=True):
    step=transition(text)
    assigned={};visited=set()
    # 先串行喂入原表，再从逐次输出取每个前缀的状态。
    for data in raw.values():
        for _,seq,_ in data:
            before=None
            for i,q in enumerate(online(step,seq)):
                h=seq[:i]
                require(assigned.setdefault(h,q)==q,"相同病史依赖出处或切法")
                if i:
                    visited.add((before,h[-1]))
                before=q
    required={assigned[h] for h in proofs.values() if h or start}
    require(len(required)==30+int(start) and set(assigned.values())==required and
            visited==set(step), "不可达状态、缺边或下界没有取等")
    require(all(q!="0" for h,q in assigned.items() if h) if start else
            any(q=="0" for h,q in assigned.items() if h),"起点复用口径")
    tests = targets = recovered = 0
    for book,bucket in rows.items():
        laws={}
        for h,r in bucket.items():
            if h or start:
                q=assigned[h]
                tests+=1
                require(laws.setdefault(q,kernel(r))==kernel(r),("一步分布不唯一",book,h))
        # 只从本门的停止率、一步率和公共转移表恢复任意长的完整后续。
        ready={};work=set()
        def follow(q):
            if q in ready:
                return ready[q]
            require(q in laws and q not in work,("有正概率的环或缺状态",book,q))
            work.add(q)
            answer={}
            for a,p in laws[q].items():
                if a is None:
                    answer[()]=p
                else:
                    for tail,w in follow(step[q,a]).items():
                        answer[(a,)+tail]=p*w
            require(sum(answer.values())==1,"后续未归一")
            work.remove(q)
            ready[q]=answer
            return answer
        for h,r in bucket.items():
            if h or start:
                expected={u:Fraction(n,sum(r.values())) for u,n in r.items()}
                require(follow(assigned[h])==expected,("完整后缀恢复失败",book,h))
                recovered+=len(expected)
        targets+=len(laws)
    require((tests,recovered)==((3976,7094) if start else (3845,5710)), "前缀或后缀计数变化")
    print("含空问题" if start else "只答非空","类数、使用的转移、前缀查询、非零后缀、门内有效状态数总和",
          len(required),len(visited),tests,recovered,targets)
    return assigned


def main(detail=False):
    cases=load_cases()
    check_lean(cases)
    raw,rows=profiles(cases)
    proofs=lower_bound(raw,rows)
    require(len(cases)==72 and sum(len(v) for _,v in cases.values())==216 and
            len(rows)==131 and sum(len(raw[g]) for g in ("Z","W","F",127))==79,"原逐诊表改变")
    print("原案、诊次、断接方式、实际前缀、张王下界对数",len(cases),216,len(rows)-3,
          len(set().union(*rows.values())),len(proofs)*(len(proofs)-1)//2)
    a=verify(raw,rows,proofs,MAIN)
    b=verify(raw,rows,proofs,SECOND)
    c=verify(raw,rows,proofs,VISITS,False)
    w=rows["W"]
    x,y=("+.",),("..",".+",".+")
    require(key(w[x])==key(w[y])==((("..",),1),) and a[x]==a[y] and b[x]!=b[y],
            "两份最短更新表未分出不同的等价关系")
    first={ref:seq[:i+1] for _,seq,refs in raw["W"] for i,ref in enumerate(refs)}
    require((first["W24"],first["W136"])==(x,y),"王案示例位置改变")
    print("两种最优表对 W24 与 W136 的编号",(a[x],a[y]),(b[x],b[y]))
    for gate in (0,127):
        group=[rows[k] for k in ("Z","W","F",gate)]
        index=set().union(*group)
        labels={tuple(key(q[h]) if h in q else None for q in group) for h in index}
        require((len(index),len(labels))==((101,73) if not gate else (92,67)),"域外回答边界改变")
        print("原序" if not gate else "七处断开","实际前缀、若须辨别各门未见时的不同答案数",
              len(index),len(labels))
    signatures={h:tuple(key(r[h]) if h in r else None for r in rows.values()) for h in a}
    whole={}
    for h,label in signatures.items():
        if not h:
            continue
        edge=signatures[h[:-1]],h[-1]
        require(whole.setdefault(edge,label)==label,"完整签名不能更新")
    require(len(set(signatures.values()))==90,"完整问题向量数有变")
    print("另问全部断接方式中各门是否见过时",len(set(signatures.values())))
    for book in "ZW":
        r=rows[book][("..",)]
        require((r[()],sum(r.values()))==((9,12) if book=="Z" else (5,14)), "首诊未记的跨门例变化")
        print("仅首诊 ..，中止数与总数",book,r[()],sum(r.values()))
    if detail:
        for n in ANCHORS:
            h=proofs[n]
            print("张案定位",n,h,"三表状态",a[h],b[h],c[h])
        for h in sorted(a,key=lambda x:(len(x),x)):
            print("前缀",h,"三表状态",a[h],b[h],c[h])
    return a,b,c


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("--detail",action="store_true")
    main(ap.parse_args().detail)
