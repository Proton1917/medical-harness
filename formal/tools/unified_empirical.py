"""以发表的汇总计数和百分比复核配对一致性。运行时不联网，不读取病历。"""
from fractions import Fraction

# 每个数为原表一致百分比的百分之一，按原表顺序录入。
# Ko et al. 2013, doi:10.1089/acm.2011.0612, Table 1
# Lee et al. 2014, doi:10.1155/2014/465471, Table 2
ITEMS = ("Floating", "Sunken", "Slow", "Rapid", "Strong", "Weak",
         "String-like", "Slippery", "Fine", "Rough", "Surging")
TABLES = (
    ("Ko 2013", 628, (7766, 8267, 9043, 8085, 7903, 8419, 7843, 6900, 8514, 9329, 9119)),
    ("Lee 2014", 168, (8802, 8502, 9041, 8083, 8192, 8614, None, 7784, 7365, None, 9036)),
)


def fractions_for(p, limit, truncate):
    """在每种报告约定下，给出各可能分母和唯一相容的分子。"""
    out = {}
    for n in range(1, limit + 1):
        # n < 10000，故仅需比较 p*n/10000 相邻两个整数。
        base = p * n // 10000
        for a in (base, base + 1):
            d = 10000 * a - p * n
            compatible = 0 <= d < n if truncate else -n <= 2 * d < n
            if compatible:
                assert 0 <= a <= n and n not in out
                out[n] = a
    return out


def report(title, limit, rows):
    print(title, "人数上限", limit)
    modes = [{name: fractions_for(p, limit, trunc)
              for name, p in zip(ITEMS, rows) if p is not None}
             for trunc in (False, True)]
    print("原项 一致% 分歧% 四舍五入候选数 截断候选数 最少分歧对数")
    for name, p in zip(ITEMS, rows):
        if p is None:
            continue
        a, b = (m[name] for m in modes)
        assert limit not in a and limit not in b
        least = min(n - k for n, k in {**a, **b}.items())
        print(name, f"{p / 100:.2f} {(10000-p) / 100:.2f}", len(a), len(b), least)
    # 条件分析，两项使用同一批有效配对，显示规则也一致。
    for label, m in zip(("四舍五入", "截断"), modes):
        f, r = m["Floating"], m["Rapid"]
        common = sorted(f.keys() & r.keys())
        print(label, "浮、数同一批有效配对的可能分母", common)
        for n in common:
            lo, hi = max(0, f[n] + r[n] - n), min(f[n], r[n])
            print("  分母、浮一致、数一致、同时一致率界",
                  n, f[n], r[n], Fraction(lo, n), Fraction(hi, n))


def main():
    for table in TABLES:
        report(*table)
    # Ko 等 Methods 和图 1 周围正文。排除的 30 例不计为分歧。
    pairs, agree = 658 - 30, 147 + 158 + 80 + 66 + 1
    assert agree == 452
    print("五类辨证的配对率、命中率、分歧数、全中所需平均宽度下界",
          f"{pairs/658:.4%}", f"{agree/pairs:.4%}", pairs - agree,
          f"{(2*pairs-agree)/pairs:.6f}")
    # Xu 等 2018，doi:10.1002/14651858.CD003317.pub3，Summary of findings 1。
    print("针刺组报告不良事件、停治比例", f"{64/1037:.4%}", f"{14/1037:.4%}")


if __name__ == "__main__":
    main()
