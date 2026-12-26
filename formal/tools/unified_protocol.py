"""按 Wong 等（2013）表 4、11、13 的已核四格复算，只使用汇总资料。"""
from fractions import Fraction
from itertools import combinations, permutations, product

from unified_external import BASE_COUNTS, BASE_LABELS, CMP, LABELS, LONG


def matched(left, right, k):
    """直接选取重叠四格 a、b、c、d。只把第三格可取的连续区间合并。"""
    l1, l0 = left
    r1, r0 = right
    possible = set()
    for a in range(min(l1, r1, k)+1):
        for b in range(min(l1-a, r0, k-a)+1):
            if k-a-b > l0:
                continue
            # 第四格为 k-a-b-c，须非负且不大于 r0-b。
            lo, hi = max(0, k-a-r0), min(k-a-b, r1-a)
            possible.update(range(b+lo, b+hi+1))
    assert possible and len(possible) == max(possible)-min(possible)+1
    return min(possible), max(possible)


def overlap():
    q = LABELS.index("气虚")
    left, right = CMP[q], LONG[q]
    n = 1084
    missing = n-sum(left)
    assert (left,right) == ((69,524,64,391),(109,123,8,163))
    levels = []
    for i in (0, 2):
        l, r = left[i:i+2], right[i:i+2]
        levels.append([matched(l,r,sum(r)-u) for u in range(missing+1)])
    base = BASE_LABELS[q]
    unknown = n - sum(BASE_COUNTS)
    all_points, restricted = set(), set()
    for x in range(sum(left[:2]), n-sum(left[2:])+1):
        for k in range(sum(right)-missing, sum(right)+1):
            values = set()
            for u in range(x-sum(left[:2])+1):
                v = sum(right)-k-u
                if not 0 <= v <= n-x-sum(left[2:]):
                    continue
                (l,h),(p,qmax) = levels[0][u],levels[1][v]
                values.update(range(l+p,h+qmax+1))
            assert values == set(range(max(k-363,633-x),251))
            all_points.update((k,d) for d in values)
            if base <= x <= base+unknown:
                restricted.update((k,d) for d in values)
    for points, minimum in ((all_points,Fraction(4,367)),(restricted,Fraction(22,385))):
        rates = [Fraction(d,k) for k,d in points]
        assert (min(rates),max(rates)) == (minimum,Fraction(250,367))
        print("共同配对与分歧的可行整数对数、分歧率端点", len(points),min(rates),max(rates))


def continuous_order(a,b,c):
    """固定哪一行居中，端点可任意增加非负有理数。按逐格最大值的折点取最小总量。"""
    ts = {Fraction(0),Fraction(1)}
    for x,y,z in zip(a,b,c):
        if min(x,z) < y < max(x,z):
            ts.add(Fraction(y-z,x-z))
    return min((sum(max(t*x+(1-t)*z,y) for x,y,z in zip(a,b,c)),t) for t in ts)


def selection():
    scored = []
    for group in combinations(range(len(CMP)),3):
        bound = min(continuous_order(CMP[i],CMP[j],CMP[k])[0] for i,j,k in permutations(group))
        scored.append((bound,group))
    best,indices = max(scored)
    assert best == Fraction(34228,29) and indices == (1,3,8)
    print("逐三题检验",len(scored),"组。最强有理下界",best,[LABELS[i] for i in indices])
    # 1181 时，中间表第 2 格与第 2、4 格之和须给出同一个斜率。
    for p,q,m,a,c,b in product(range(1026,1030),range(915,917),range(953,955),
                               range(345,349),range(524,526),range(462,464)):
        assert Fraction(m-q,p-q) != Fraction(c-b,c-a)
    witness = ((23,347,126,686),(101,464,126,491),(141,524,126,391))
    for i,row in zip((8,3,1),witness):
        assert sum(row) == 1182 and all(x>=y for x,y in zip(row,CMP[i]))
    assert all(20*x+39*z==59*y for x,y,z in zip(*witness))
    maxima = tuple(map(max,zip(*CMP)))
    assert maxima == (101,524,126,813)
    a,b,c,d = maxima
    print("三项整数门槛 1182。九项同表门槛",sum(maxima),"被邀者分歧界",b+c,2128-a-d)


def worst(n,x,y,budget):
    """固定一套答案，遍历首评与对照的一切配对。2 表示两者都报。"""
    costs = []
    for a,b in product(range(3),repeat=2):
        if x*(a==2)+(n-x)*(b==2) > budget:
            continue
        costs.append(max((j,x-j,0)[a] + (y-j,n+j-x-y,0)[b]
                         for j in range(max(0,x+y-n),min(x,y)+1)))
    return min(costs)


def minimax():
    checked = 0
    for n in range(13):
        for x,y,b in product(range(n+1),repeat=3):
            broadest = max(t for t in (0,x,n-x,n) if t<=b)
            assert worst(n,x,y,b) == min(y,n-y,n-broadest)
            checked += 1
    a,b,c,d = CMP[LABELS.index("气虚")]
    n,x,y = a+b+c+d,a+b,a+c
    assert worst(n,x,y,x) == 133
    print("独立枚举宽度与最坏漏报",checked,"组。香港气虚额外宽度上限",x,"只用边际",worst(n,x,y,x))


if __name__ == "__main__":
    overlap()
    selection()
    minimax()
