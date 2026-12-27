"""已公布配对表上的读法选择。代价、附加边际及可读的统计量是条件试验。"""
from fractions import Fraction as F
from itertools import combinations,product
from collections import Counter
from unified_courses import require
from unified_external import CMP, LABELS, BASE_LABELS
from unified_partial_identification import sourced


def binary_tables():
    """从有效配对的两边际和一致数重建四格，比较漏报相对误报的全部正代价。"""
    variants={"原有效配对":[],"任补至1084":[],"另用表4":[]}
    for title, intervals in variants.items():
        for name,(a,b,c,d),P in zip(LABELS,CMP,BASE_LABELS):
            n,x,y,s=a+b+c+d,a+b,a+c,a+d
            j,r=divmod(x+y+s-n,2)
            require(r==0 and (j,x-j,y-j,n+j-x-y)==(a,b,c,d),name)
            m=0 if title=="原有效配对" else 1084-n
            L,H=(P-x,P+4-x) if title=="另用表4" else (0,m)
            require(0<=L<=H<=m and H+a<b and m-L+c<d,("等代价",title,name))
            # 不靠原式复算。遍历缺失者的四种补值，取每个读法都能胜过恒答的区间交集。
            bounds=[F(0),F(n+m),F(0),F(n+m)]
            for h in range(L,H+1):
                for u in range(h+1):
                    for v in range(m-h+1):
                        t=F(b+h-u,a+u)
                        z=F(d+m-h-v,c+v)
                        bounds=[max(bounds[0],t),min(bounds[1],z),max(bounds[2],z),min(bounds[3],t)]
            require(bounds==[F(b+H,a),F(d,c+m-L),F(d+m-L,c),F(b,a+H)],(title,name))
            for orient,(lo,hi) in zip(("照抄","反向"),(bounds[:2],bounds[2:])):
                if lo<hi:
                    intervals.append((name,orient,lo,hi))
                    print(title,name,orient,lo,hi)
        # 严格改善区间开端点不能合并。单独检查每个端点以及相邻端点中点。
        ends=sorted({x for _,_,lo,hi in intervals for x in (lo,hi)})
        def present(t):
            return tuple(name for name,_,l,r in intervals if l<t<r)
        segments=[(x,y,present((x+y)/2)) for x,y in zip(ends,ends[1:])]
        top=max(len(t) for _,_,t in segments)
        require(all(len(present(x))<top for x in ends),("端点",title))
        print(title,"共用代价比最大严格改善项数",top)
        for l,r,items in segments:
            if len(items)==top:
                print("  ",l,r,items)
        require((len(intervals),top)=={"原有效配对":(9,4),"任补至1084":(1,1),"另用表4":(3,2)}[title],title)


def diagnostic():
    diag=sourced()
    require(diag==(147,158,80,66,1),"Ko 来源")
    # 给定原对角线，首评为第 5 类的失配可集中到第 1 列，剩余分给第 2 行两列。
    possible=set()
    for t in range(1,177):
        other=176-t
        best=sum(diag[:4])+max(t,diag[-1])
        require(other-other//2<=diag[1],"剩余错判分配")
        possible.add(628-best)
    require(possible==set(range(1,177)),"仅用原边际的样本最优错误")
    print("仅固定五个同判数与分歧总数，样本内最佳错误数",min(possible),max(possible))

    # 以下首评与次评的附加边际是为检验可辨性而设的整数见证。
    errors=[]
    kappa=set()
    all_rules=tuple(product(range(5),repeat=5))
    rules=tuple((0,1,2,i,j) for i,j in product(range(5),repeat=2))
    best_sets=[]
    for t in range(89):
        cells=[[x*int(i==j) for j in range(5)] for i,x in enumerate(diag)]
        cells[3][:2]=[t,88-t]
        cells[4][:2]=[88-t,t]
        rows,cols=tuple(map(sum,cells)),tuple(map(sum,zip(*cells)))
        require(rows==(147,158,80,154,89) and cols==(235,246,80,66,1) and
                sum(rows)==628 and sum(diag)==452,"五类及双边际")
        e=sum(r*c for r,c in zip(rows,cols))
        kappa.add(F(628*452-e,628*628-e))
        def loss(k):
            return 628-sum(cells[i][v] for i,v in enumerate(k))
        full=[loss(k) for k in all_rules]
        row=[loss(k) for k in rules]
        require(min(full)==min(row) and all((k[0],k[1],k[2])==(0,1,2)
                for k,z in zip(all_rules,full) if z==min(full)),"前三行")
        w=max(t,88-t)
        require(min(row)==243-w-max(66,w),"表内误差")
        best_sets.append(tuple(i for i,e in enumerate(row) if e==min(row)))
        errors.append(row)
    require(len(kappa)==1 and len(set(best_sets))==7,"κ 与并列最优")
    optimum=[min(row) for row in errors]
    require((min(optimum),max(optimum),len(set(optimum)))==(67,133,45),"表内最少错误数")
    print("两边际固定、假设子族的 κ",next(iter(kappa)),"最少错误数、全部并列最优、原表各需区分",
          len(set(optimum)),len(set(best_sets)),len(errors))
    for relative in (False,True):
        cost=[[v-int(relative)*min(row) for v in row] for row in errors]
        for n in range(1,5):
            value,menu=min((max(min(row[k] for k in s) for row in cost),s)
                          for s in combinations(range(25),n))
            require(value==((88,22,14,0) if relative else (155,133,133,133))[n-1],"最坏预算")
            print("额外错误" if relative else "错误",n,value,
                  [(rules[k][3]+1,rules[k][4]+1) for k in menu])
            # 针对最坏界分别核不可共用读法的表。按一张表挑一份读法，不按个体分配。
            if relative and n<=3:
                ts=((0,88),(0,44,88),(0,36,52,88))[n-1]
                require(all(max(cost[i][k],cost[j][k])>=value
                            for i,j in combinations(ts,2) for k in range(25)),"互斥证书")
    # 给整个最优误差的数值也仍未必能选对同一条规则。
    require(optimum[0]==optimum[88] and set(best_sets[0]).isdisjoint(best_sets[88]),"同误差异读法")
    print("每个误差数值的表数分布",dict(Counter(Counter(optimum).values())))


if __name__=="__main__":
    binary_tables()
    diagnostic()
