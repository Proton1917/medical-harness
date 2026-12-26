"""对 Wong 等 2013 表 11 的联合概率作精确有理数计算，只在展示时使用小数。"""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, prod

from unified_external import CMP, LABELS


def margins(p):
    a, b, c, d = p
    return a+b, a+c, a*d-b*c


def normalize(row):
    return tuple(F(v, sum(row)) for v in row)


def transform(p, f, g):
    """按是、否排列两端的输入，各通道给定输入时输出是的概率。"""
    return tuple(sum(v * (f[i] if u == 0 else 1-f[i]) *
                     (g[j] if w == 0 else 1-g[j])
                     for (i, j), v in zip(product(range(2), repeat=2), p))
                 for u, w in product(range(2), repeat=2))


def limits(x, u):
    """首项边际 x 变为 u 时，通道斜率正、负方向的可用长度。"""
    return min(u/x, (1-u)/(1-x)), min(u/(1-x), (1-u)/x)


def channel(x, u, slope):
    first = u-slope*x
    return first+slope, first


def witness(p, q):
    x, y, d = margins(p)
    u, v, e = margins(q)
    if not d or not e:
        return None if e else ((u,u), (v,v))
    a, b = limits(x, u)
    c, h = limits(y, v)
    w = e/d
    if not -max(a*h, b*c) <= w <= max(a*c, b*h):
        return None
    for s in (a, -b):
        if s and -h <= w/s <= c:
            f, g = channel(x, u, s), channel(y, v, w/s)
            assert all(0 <= z <= 1 for z in f+g)
            assert transform(p, f, g) == q
            return f, g
    raise AssertionError("可行界内没有找到构造")


def determinant(rows):
    return sum((-1)**sum(i > j for i, j in combinations(perm, 2)) *
               prod(r[k] for r, k in zip(rows, perm))
               for perm in permutations(range(4)))


def binomial_tail(yes, n, p):
    """按观测方向计算包含端点的单边二项尾概率。"""
    num, den = p.numerator, p.denominator
    indices = range(yes+1) if yes < n*p else range(yes, n+1)
    return F(sum(comb(n, k)*num**k*(den-num)**(n-k) for k in indices), den**n)


def confidence():
    # 九个问题乘以两个观测端，双侧共 36 个方向。每格只须核查所需方向的端点。
    checks = ((0,0,30,-1), (3,0,30,1), (3,0,48,-1), (1,0,48,1),
              (0,1,17,-1), (3,1,17,1), (1,1,17,-1))
    for i,j,k,direction in checks:
        row = CMP[i]
        yes, n, p = row[0]+row[1+j], sum(row), F(k,100)
        assert direction*(yes-n*p) > 0
        tail = binomial_tail(yes,n,p)
        assert tail*36 < F(1,100)
        print(LABELS[i], ("量表","医师")[j], yes,n, "<" if direction<0 else ">",p,
              f"{float(tail):.7g}")


def latent_range(tables):
    # 给定隐状态的共同边际，允许两端误差率逐项改变。输出是问题层面的边际可行性。
    ranges = [(F(0),F(1))]
    positive = []
    for p in tables:
        x,y,d = margins(p)
        if d < 0:
            y,d = 1-y,-d
        lo,hi = d/(d+(1-x)*(1-y)), x*y/(d+x*y)
        positive.append((lo,hi))
        new = sorted((max(l,u),min(h,v)) for l,h in ranges
                     for u,v in ((lo,hi),(1-hi,1-lo)) if max(l,u) <= min(h,v))
        ranges = []
        for l,h in new:
            if ranges and l <= ranges[-1][1]:
                ranges[-1] = (ranges[-1][0],max(h,ranges[-1][1]))
            else:
                ranges.append((l,h))
    print("按正斜率取向（负行列式项翻医师一端）",max(l for l,_ in positive),min(h for _,h in positive))
    print("允许每项自行定向后的共同边际可行区间",ranges)
    for l,h in ranges:
        for x in (l,h,(l+h)/2):
            source = (x,F(0),F(0),1-x)
            for p in tables:
                pair = witness(source,p)
                assert pair is not None and transform(source,*pair)==p
    for x in (F(1,4),F(1,3),F(1,2)):
        print("隐状态概率、可达项数", x,
              sum(witness((x,F(0),F(0),1-x),p) is not None for p in tables))


def main():
    tables = tuple(map(normalize, CMP))
    fixed = tuple(product((F(0),F(1)), repeat=2))
    print("源项，未归一化行列式，局部随机可达，确定可达")
    count, simple, increasing = 0, 0, 0
    for i, p in enumerate(tables):
        assert margins(p)[2] != 0
        random_targets, fixed_targets = [], []
        deterministic = {transform(p,f,g) for f,g in product(fixed, repeat=2)}
        for j, q in enumerate(tables):
            pair = witness(p,q)
            x,y,d = margins(p)
            u,v,e = margins(q)
            increasing += 0 <= e/d <= limits(x,u)[0]*limits(y,v)[0]
            if pair is not None:
                assert transform(p,*pair) == q
                random_targets.append(LABELS[j])
            if q in deterministic:
                assert pair is not None
                fixed_targets.append(LABELS[j])
        print(LABELS[i],margins(CMP[i])[2],random_targets,fixed_targets)
        count += len(random_targets)
        simple += len(fixed_targets)
    print("有向对含自身，随机与确定",count,simple)
    print("均不反向的有向对数",increasing)
    print("样例通道",witness(tables[0],tables[1]))
    x,y,d = margins(tables[0])
    u,v,e = margins(tables[8])
    a,b = limits(x,u)
    c,h = limits(y,v)
    print("平和至特禀，所需倍率和非负限制上界", e/d, max(a*c,b*h))
    latent_range(tables)
    minor = [determinant(rows) for rows in combinations(CMP,4)]
    assert all(minor)
    print("四行子式数、绝对值最小、最大",len(minor),min(map(abs,minor)),max(map(abs,minor)))
    for m in (256,512):
        noise = (F(m-1,m), F(1,m))
        inverse = (F(m-1,m-2), F(-1,m-2))
        weights = [transform(p,inverse,inverse) for p in tables]
        for p, w in zip(tables,weights):
            assert sum(w)==1 and min(w)>0 and transform(w,noise,noise)==p
        print("误差率、最小混合权重、气虚项权重", F(1,m),min(map(min,weights)),weights[1])
    confidence()


if __name__ == "__main__":
    main()
