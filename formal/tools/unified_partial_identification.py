"""复算五类同判、缺失配对及疗效与报告事件的联合界。只使用既有汇总资料。"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations,product
from pathlib import Path
import re

from unified_external import CMP, LABELS, BASE_LABELS
from unified_trial_evidence import N, contrast
from unified_courses import FORMAL, require

SCALE = 10**7


def sourced():
    """读取项目已有摘数。全部定位在公开论文汇总表，不连接不同队列的患者。"""
    folder=FORMAL.parent/"docs/统一理论"
    ko=(folder/"经验检验.md").read_text(encoding="utf-8")
    trial=(folder/"辨证与干预的证据强度.md").read_text(encoding="utf-8")
    wong=(folder/"跨人群与量表.md").read_text(encoding="utf-8")
    cases=(folder/"候选合读与原表.md").read_text(encoding="utf-8")
    require("215 / 216" in cases and "216 / 216" in cases and "F51" in cases,"四门同诊投影")
    diag=tuple(map(int,re.search(r"分项为 (\d+)、(\d+)、(\d+)、(\d+)、(\d+)",ko).groups()))
    require(diag==(147,158,80,66,1) and "628/658" in ko and "PMC3546413" in ko,"Ko 辨证")
    require("PMC3655622" in wong and "1,084" in wong and "1,080" in wong and
            all(f"| {s} | "+"、".join(map(str,cell))+" |" in wong for s,cell in zip(LABELS,CMP)),
            "Wong 表 11")
    require(N==189 and all(w in trial for w in ("PMC7670171","174 与 172","26 与 39","65 人、68 次",
            "2 对 0","PMC5293993","13/18","10/19","两组各 20 人")),"Li 与 Lai 两组摘数")
    return diag


def pct(x):
    return f"{float(x)*100:.4f}"


def band(lo,hi):
    return f"[{pct(lo)}, {pct(hi)}]"


# 单项 Clopper–Pearson 尾部水平 1/(40m)，m 项用 Bonferroni。
# 在分母 10^7 的网格上向外取界。反演时比较分子全用整数，含大样本和零事件。
def tail_sign(k,n,m,a):
    b=SCALE-a
    weight=value=1
    for j in range(1,n-k+1):
        weight=weight*b*(n-j+1)//j
        value=value*a+weight
    return 40*m*value*a**k-SCALE**n


@lru_cache(None)
def lower(k,n,m):
    require(0<=k<=n and n>0 and m>=1,(k,n,m))
    if k==0:
        return F(0)
    # 取较短的尾计算；大于半数时也可直接使用此式。
    left,right=0,SCALE
    while left+1<right:
        a=(left+right)//2
        if tail_sign(k,n,m,a)<=0:
            left=a
        else:
            right=a
    require(tail_sign(k,n,m,left)<=0<tail_sign(k,n,m,right),"二项反演")
    return F(left,SCALE)


def upper(k,n,m):
    return 1-lower(n-k,n,m)


def interval(n,lo,hi,m):
    return lower(lo,n,m),upper(hi,n,m)


def contrast_band(n,a,b,c,d):
    """同分母两组，实际可同取的两个极端分别为 (a,d) 和 (b,c)。"""
    lo=lower(a,n,2)-upper(d,n,2)
    hi=upper(b,n,2)-lower(c,n,2)
    for x,y,z,i in ((a,d,lo,1),(b,c,hi,2)):
        compare=contrast([(1,x,n),(-1,y,n)])[i]
        require(abs(compare-100*float(z))<0.00008,("与既有二项计算不合",x,y,z))
    return lo,hi


def kappa(n,a,e):
    return F(n*a-e,n*n-e)


def chance_limits(d,m):
    """五类对角 d 固定，m 个非对角配对未知。返回偶然一致的分子极值。"""
    low,second,_,penult,high=sorted(d)
    sq=sum(x*x for x in d)
    return sq+m*(low+second),sq+m*(penult+high)+m*m//2


def verify_witness(d,m,top):
    """在最小两类间单向放置，或在最大两类间尽量均分。"""
    i,j=sorted(range(5),key=d.__getitem__,reverse=top)[:2]
    table=[[x*int(r==c) for c in range(5)] for r,x in enumerate(d)]
    x=m//2 if top else m
    table[i][j],table[j][i]=x,m-x
    rows=list(map(sum,table))
    cols=list(map(sum,zip(*table)))
    e=sum(a*b for a,b in zip(rows,cols))
    require(sum(rows)==sum(d)+m and e==chance_limits(d,m)[int(top)],"κ 极值见证")
    return e


def all_added(m):
    """五类新增同判数及新增分歧数。"""
    for a,b,c,d,e in combinations(range(m+5),5):
        yield a,b-a-1,c-b-1,d-c-1,e-d-1,m-e+4


def agreement(diag,missing):
    baseline=628
    n=baseline+missing
    lo=F(1)
    hi=F(0)
    total=0
    for counts in all_added(missing):
        total+=1
        d=tuple(a+b for a,b in zip(diag,counts))
        m=176+counts[-1]
        el,eh=chance_limits(d,m)
        # 只在改善已知极值时约分。
        if (n*(n-m)-eh)*lo.denominator < (n*n-eh)*lo.numerator:
            lo=kappa(n,n-m,eh)
            worst=(d,m,eh)
        if (n*(n-m)-el)*hi.denominator > (n*n-el)*hi.numerator:
            hi=kappa(n,n-m,el)
            best=(d,m,el)
    require(total=={0:1,30:324632}[missing],"五类失配数枚举")
    for (d,m,e),top in ((worst,True),(best,False)):
        require(verify_witness(d,m,top)==e and sum(d)+m==n,"五类补表")
    require((lo,hi)=={0:(F(78679,133943),F(107367,162631)),
                      30:(F(78019,145793),F(121277,179181))}[missing],"κ 精确数")
    print("Ko",n,"κ 极值",lo,hi,"对应对角、分歧数、偶然一致分子",worst,best)
    # 将全部失配放到最大列。反向让最大列不增，176 个失配由该行分别移至两列。
    gain=(sum(diag)-max(diag)-176-missing,sum(diag)+missing-max(diag))
    require(max(diag[4]+157,diag[3]+19,diag[2]+missing)<=158 and sum(diag)==452,"恒答界")
    print("照抄首评净多同判人数",gain,"分别相当于百分点",band(*(F(x,n) for x in gain)))
    if missing:
        one=interval(n,452,482,1)
        c,base=interval(n,452,482,6),interval(n,158,364,6)
        # 任一恒答方案的真实命中率中，最大者至少 1/5。
        joint=c[0]-base[1], c[1]-max(F(1,5),base[0])
        print("任补三十份后同判率 95% 包络 %",band(*one),
              "相对最佳恒答的保守联合 95% 包络，百分点",band(*joint))
        require(joint[0]>0,"一致率相对恒答")


def association(a,b,c,d):
    return F(a,a+b)-F(c,c+d)


def wong():
    plain,with_base,conf=[],[],[]
    for label,row,npos in zip(LABELS,CMP,BASE_LABELS):
        a,b,c,d=row
        m=1084-sum(row)
        # 表 4 的 1080 人假设为同一 1084 人的子集，另四人的首项标签可任取。
        H=range(npos-a-b,npos-a-b+5)
        require(min(H)>=0 and max(H)<=m,label)
        def cells(h):
            return (a,b+h,c+m-h,d),(a+h,b,c,d+m-h)
        def attainable(hs):
            return (min(association(*cells(h)[0]) for h in hs),
                    max(association(*cells(h)[1]) for h in hs))
        wide=attainable(range(m+1))
        tight=attainable(H)
        # 完整穷举所有 h 和各行补入的医师判入数，另核两组端点确实可取。
        all_tables=[(h,association(a+u,b+h-u,c+v,d+m-h-v)) for h in range(m+1)
                    for u in range(h+1) for v in range(m-h+1)]
        for allowed,bounds in ((range(m+1),wide),(H,tight)):
            vals=[z for h,z in all_tables if h in allowed]
            require((min(vals),max(vals))==bounds,label)
        # 为各行取条件概率差。给定 h 后，端点单调。九项共 18 个条件比例。
        lo=min(lower(a,a+b+h,18)-upper(c+m-h,c+d+m-h,18) for h in H)
        hi=max(upper(a+h,a+b+h,18)-lower(c,c+d+m-h,18) for h in H)
        if wide[0]>0: plain.append(label)
        if tight[0]>0: with_base.append(label)
        if lo>0 or hi<0: conf.append(label)
        print(label,"有效配对差、任补、另用表4、18 比例保守 95% 包络，均为百分点",
              pct(association(*row)),band(*wide),band(*tight),band(lo,hi))
    require(plain==["平和"] and with_base==["平和","阳虚","气郁"] and not conf,"九项方向")


def compatible_cells(n,yes,no):
    """成功及发生过报告事件两项只给边际。目标为成功且未报告事件。"""
    for both in range(max(0,yes+no-n),min(yes,no)+1):
        x=(both,yes-both,no-both,n-yes-no+both)
        require(min(x)>=0 and sum(x)==n and x[0]+x[1]==yes and x[0]+x[2]==no,"联合四格")
        yield x


def trials():
    # Li 等，假定各臂 189 人两种记录逐人可对齐。
    t=list(compatible_cells(N,174,26))
    u=list(compatible_cells(N,172,39))
    differences={x[1]-y[1] for x,y in product(t,u)}
    require(len(t)==16 and len(u)==18 and differences==set(range(-2,31)), "成功与未报告事件")
    print("Li 两组联合终点差的最小和最大见证",t[-1],u[0],t[0],u[-1])
    print("Li 两臂已报成功差 95% 包络",band(*contrast_band(N,174,174,172,172)))
    print("Li 仅报严重事件差 95% 包络",band(*contrast_band(N,2,2,0,0)))
    print("Li 联合终点差及保守 95% 包络，百分点",band(F(-2,N),F(30,N)),
          band(*contrast_band(N,148,163,133,150)))
    for s,e in ((174,26),(172,39)):
        for r in range(N-e+1):
            vals={x[1] for k in range(e,e+r+1) for x in compatible_cells(N,s,k)}
            require(vals==set(range(max(0,s-e-r),min(s,N-e)+1)),"事件漏报")
    # Lai 先导，仅补原有二元分析的三人。另试放开所有未完成者。
    pairs={(13+i,10+j) for i in range(3) for j in range(2)}
    require({a-b for a,b in pairs}==set(range(2,6)),"三人未入分析")
    print("Lai 仅补三人，百分点",band(F(2,20),F(5,20)),band(*contrast_band(20,13,15,10,11)))
    def retained(n,success,done):
        return {a+b for a in range(max(0,success-(n-done)),min(done,success)+1)
                for b in range(20-done+1)}
    full={x-y for x in retained(18,13,13) for y in retained(19,10,16)}
    require(full==set(range(-6,14)),"只固定完成者")
    print("Lai 假设完成者均进入分析，只保留完成者应答、其他人试作未知，百分点",band(F(-6,20),F(13,20)))


def main():
    d=sourced()
    for m in (0,30):
        agreement(d,m)
    wong()
    trials()


if __name__=="__main__":
    main()
