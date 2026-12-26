"""复核三篇论文的汇总数。仅使用频数、均值与样本标准差，无联网或病历输入。"""
from collections import Counter
from fractions import Fraction as F
from math import comb, exp, fsum, lcm, sqrt

# Li 等 2020，10.2147/COPD.S276082，表2、表3、图1。
# 三层依次为外寒内饮、痰热、痰湿。基线减第14天，均值和标准差单位为0.01分。
T = (27, 112, 50), (769, 539), (2048, 644)
P = (29, 112, 48), (558, 521), (2080, 534)
TARGET = tuple((a+b)//2 for a, b in zip(T[0], P[0]))
SCALE = 313200
N = 189


def moments(freq):
    return tuple(sum(n*x**j for x, n in freq.items()) for j in (0, 1, 2))


def caps(n, mean, sd):
    """返回可显示指定均值的总分及样本标准差约束的平方和范围。"""
    for s in range(((2*mean-1)*n+199)//200, ((2*mean+1)*n+199)//200):
        bot = (2*sd-1)**2*n*(n-1) + 40000*s*s
        top = (2*sd+1)**2*n*(n-1) + 40000*s*s
        q0, q1 = (bot+40000*n-1)//(40000*n), (top-1)//(40000*n)
        yield s, q0+(q0-s) % 2, q1-(q1-s) % 2


def balanced(n, s):
    """总分给定时，平方和最小的两相邻档分布。"""
    x, r = divmod(s, n)
    return +Counter({x: n-r, x+1: r})


def qmin(n, s):
    x, r = divmod(s, n)
    return x*x*n + (2*x+1)*r


def summary_ok(freq, desc):
    n, s, q = moments(freq)
    return n == N and any(s == k and lo <= q <= hi for k, lo, hi in caps(n, *desc))


def pair_hist(base, delta, reserved=()):
    """只处理整数档及其频数。配回基线直方图，检查第14天所得分仍在量表内。"""
    base, delta = base.copy(), delta.copy()
    out = Counter()
    for x, y, n in reserved:
        assert 0 < n <= min(base[x], delta[y])
        base[x] -= n
        delta[y] -= n
        out[x, y] += n
    for x in sorted(base):
        for y in sorted(delta):
            n = min(base[x], delta[y])
            if n:
                out[x, y] += n
                base[x] -= n
                delta[y] -= n
    assert not (+base or +delta)
    assert all(0 <= x <= 40 and 0 <= x-y <= 40 for x, y in out)
    return out


def witness(arm, cells, reserve=()):
    # 构造满足基线两个显示值的频数表，仅供验证端点可达。
    base = Counter({10: 18, 12: 45, 25: 126} if arm == T else {11: 13, 18: 114, 28: 62})
    assert tuple(sum(f.values()) for f in cells) == arm[0]
    delta = sum(cells, Counter())
    assert summary_ok(base, arm[2]) and summary_ok(delta, arm[1])
    pair_hist(base, delta, reserve)
    return tuple(moments(f)[1] for f in cells)


def extreme(arm):
    """遍历满足平方和上限的总分三元组。放宽范围求界后，用实际分档见证取等。"""
    sizes, stats, _ = arm
    a, b, c = sizes
    assert sum(sizes) == N and all(SCALE*t % k == 0 for t, k in zip(TARGET, sizes))
    u, v, w = (SCALE*t//k for t, k in zip(TARGET, sizes))
    lo, hi = [None]*4, [None]*4
    for s, _, cap in caps(N, *stats):
        def domain(k):
            return {i: qmin(k, i) for i in range(-40*k, 40*k+1)
                    if abs(s-i) <= 40*(N-k) and qmin(k, i)+qmin(N-k, s-i) <= cap}
        first, middle, last = map(domain, sizes)
        for x, qx in first.items():
            for z, qz in last.items():
                y = s-x-z
                if y not in middle or qx+middle[y]+qz > cap:
                    continue
                for j, value in enumerate((x, y, z, u*x+v*y+w*z)):
                    if lo[j] is None or value < lo[j][0]:
                        lo[j] = value, (x, y, z)
                    if hi[j] is None or value > hi[j][0]:
                        hi[j] = value, (x, y, z)
    for _, totals in lo + hi:
        cells = tuple(balanced(n, k) for n, k in zip(sizes, totals))
        assert witness(arm, cells) == totals
    return lo, hi


def trial():
    (tl, th), (pl, ph) = map(extreme, (T, P))
    print("各证与标准化的两端，改善差为加药减安慰剂")
    for j, (a, b) in enumerate(zip(T[0]+(N*SCALE,), P[0]+(N*SCALE,))):
        left = F(tl[j][0], a) - F(ph[j][0], b)
        right = F(th[j][0], a) - F(pl[j][0], b)
        print(("外寒内饮", "痰热", "痰湿", "标准化")[j],
              left, right, f"{float(left):.6f}", f"{float(right):.6f}")
        print("取等的三层总分", tl[j][1], ph[j][1], "和", th[j][1], pl[j][1])
    # 若每层都小于27/14分，考虑整数性，按加药组构成加权的总差至多为 upper。
    upper = sum(a*F((27*lcm(a, b)-1)//14, lcm(a, b)) for a, b in zip(T[0], P[0]))
    # 用对照组按照共同构成加权的得分上限和原总分上限，限制同一总差。
    lower = 1453 - (2*F(ph[3][0], SCALE)-1055)
    assert upper < lower
    print("假设均小于27/14分时的上限与必要下限", upper, lower)
    # 以下两组是界的数学见证。各预留一对取值，分别供9人和7人改填。
    ta = (balanced(27, -82), Counter({7: 43, 8: 65, -3: 1, 17: 1, -5: 1, 19: 1}),
          balanced(50, 686))
    pa = (balanced(29, -144), balanced(112, 633), balanced(48, 566))
    t = witness(T, ta, ((10, 8, 9),))
    p = witness(P, pa, ((28, -5, 7),))
    gaps = [F(x, a)-F(y, b) for x, a, y, b in zip(t, T[0], p, P[0])]
    assert max(gaps) == F(27, 14)
    assert 0 <= 10-8+25 <= 40 and 0 <= 28+5-25 <= 40
    print("最大层差取下限的见证", *(str(x) for x in gaps))
    print("16次各改25分的粗差", F(sum(t)-sum(p)-16*25, N))
    # 按证的7次失败在三层共享。固定用同一方时，另外两层可各自补全。
    for weak in (False, True):
        possible = set()
        for a in range(8):
            for b in range(8-a):
                fail = (a, b, 7-a-b)
                worst = min(y+N-n for y, n in zip(fail, T[0]))
                possible.update(range((7 if weak else min(fail))-7, worst-7+1))
        assert possible == set(range(0 if weak else -7, 78))
        print("各固定方失败数均不更少", weak, "最少失败固定方减按证", min(possible), max(possible))


def fisher(a, n, b, m):
    """固定两行人数和应答总数，双侧概率按点概率不大于观察表的各项求和。"""
    def weight(x):
        return comb(n, x)*comb(m, a+b-x)
    obs = weight(a)
    rows = (weight(i) for i in range(max(0, a+b-m), min(n, a+b)+1))
    return F(sum(w for w in rows if w <= obs), comb(n+m, a+b))


def binomial(k, n, alpha):
    """二项分布的双侧 Clopper–Pearson 区间。反演有限和，二分60次。"""
    def lower(x):
        if x == 0:
            return 0.0
        lo, hi = 0.0, 1.0
        for _ in range(60):
            p = (lo+hi)/2
            tail = fsum(comb(n, i)*p**i*(1-p)**(n-i) for i in range(x, n+1))
            if tail < alpha/2:
                lo = p
            else:
                hi = p
        return lo
    return lower(k), 1-lower(n-k)


def contrast(terms):
    low = high = 0.0
    d = F(0)
    for s, x, n in terms:
        d += s*F(x, n)
        l, h = binomial(x, n, 0.05/len(terms))
        low += l if s > 0 else -h
        high += h if s > 0 else -l
    return tuple(round(v*100, 4) for v in (float(d), low, high))


def secondary():
    # Li 等表3、4，安全性额外假设两组均按189人统计。
    assert sum((20, 1, 1, 1, 1, 1, 1, 1)) + sum((32, 2, 2, 1, 1, 1, 1, 1)) == 68
    for name, t, p in (("治疗失败", 7, 10), ("报告不良事件", 26, 39), ("严重不良事件", 2, 0)):
        print(name, "差和保守95%区间，百分点", contrast([(1, t, N), (-1, p, N)]))
    # Lai 等，10.1136/bmjopen-2016-011709，图1、表3及 Menstrual regularity。
    rr = F(13, 18)/F(10, 19)
    e = 1.96*sqrt(1/13-1/18+1/10-1/19)
    print("个体方相对固定方，粗优势比、风险比、风险比对数近似95%区间",
          F(13*9, 5*10), float(rr), float(rr)*exp(-e), float(rr)*exp(e))
    values = [(F(13+i-10-j, 20), fisher(13+i, 20, 10+j, 20))
              for i in range(3) for j in range(2)]
    print("只补三人，风险差与双侧Fisher检验范围",
          [(float(min(v)), float(max(v))) for v in zip(*values)])
    # Jiang 等，10.1155/2012/129452，图1(b)，只用图中整数。
    print("按图中整数，分层Pearson卡方、双侧Fisher检验")
    for x, a, y, b in ((24, 47, 50, 58), (31, 43, 23, 45)):
        chi = F((a+b)*(x*b-y*a)**2, a*b*(x+y)*(a+b-x-y))
        print(x, a, y, b, float(chi), float(fisher(x, a, y, b)))
    print("应答率差之差和保守95%区间，百分点",
          contrast([(1, 31, 43), (-1, 23, 45), (-1, 24, 47), (1, 50, 58)]))
    # 同一组假想的两两边际。保留各格已报的应答数和未应答数下界。
    for k in range(30):
        x, y, z, u = 78-k, 31+k, 66+k, 69-k
        assert x+y == 109 and z+u == 135 and x+z == 144 and y+u == 100
        assert 24 <= x <= 81 and 31 <= y <= 88 and 50 <= z <= 95 and 23 <= u <= 69
        d = F(y, 100)-F(u, 91)-F(x, 104)+F(z, 103)
        assert (d > 0) == (k >= 14) and d != 0
        if k in (13, 14):
            print("同边际反例", x, y, z, u, d, round(float(d)*100, 4))


if __name__ == "__main__":
    trial()
    secondary()
