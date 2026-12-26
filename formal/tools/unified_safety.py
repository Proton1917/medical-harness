"""离线重算毒性、制法与用法的交叉表，以及 Lee 等表 1 的差值。"""
from collections import Counter
from fractions import Fraction

from global_ledger import require
from lookup import drugs, read_document
from unified_herb_action import profile, records


def catalogue():
    doc = read_document()
    raw = drugs(doc)
    fields = records(doc, raw)
    by_scope = Counter()
    preparation = Counter()
    by_grade = Counter()
    missing, crossed = [], []
    for (n, scope, bearer), items in fields.items():
        _, _, flags, degrees, grade, _ = profile(items)
        require(len(flags) <= 1, (n, bearer))
        flag = flags[0] if flags else None
        if scope == "main":
            require(raw[n]["main"]["toxicity"] is flag, n)
            if flag is None:
                missing.append(n)
        elif flags and raw[n]["main"]["toxicity"] is not flag:
            crossed.append(n)
        mark = (degrees[0] or True) if flag else flag
        by_scope[grade if scope == "main" else scope, mark] += 1
        count = sum(f["relation"] == "制法与用法" for _, f in items)
        if count:
            preparation[scope, flag] += 1
            preparation[scope, "items"] += count
            if scope == "main":
                by_grade[grade] += 1
    require(missing == [28,304,318,324,326,331] and crossed == [215,230], (missing,crossed))
    expected = {1:(0,0,0,119,1), 2:(7,7,0,106,0), 3:(51,9,8,52,5),
                "part":(0,0,0,3,41), "associated":(0,0,0,6,25),
                "state":(0,0,0,1,3), "collective":(0,0,0,0,2)}
    for group, row in expected.items():
        actual = tuple(by_scope[group, m] for m in (True,"slight","high",False,None))
        require(row == actual, (group,actual))
        print(group, actual)
    require(preparation == {("main",True):6, ("main",False):16, ("main","items"):22,
                            ("associated",None):1, ("associated","items"):2,
                            ("part",None):7, ("part","items"):8,
                            ("collective",None):1, ("collective","items"):2}, preparation)
    require(by_grade == {1:8, 2:3, 3:11}, by_grade)
    print("制法与用法", preparation, "按主药三品", by_grade)


def review():
    # 按原综述各试验偏倚表转录的比较位置。交叉试验两列有重叠。
    sizes = [(30,30),(37,27),(24,23),(19,9),(30,30),(35,34),(45,45)]
    left, right = map(sum, zip(*sizes))
    require((left,right) == (220,198), sizes)
    # 只在直接相除假设下反推整数。表中两个端点和点估计按显示数换算。
    feasible = [k for k in range(right+1) if 7700*right <= 91*1000*k
                and 89*1000*k <= 7900*right]
    require(feasible == [17], feasible)
    for k, n, row in [(17,right,(86,39,-27,174)), (9,right,(45,20,-14,92)),
                      (86,1000,(86,39,-27,175)), (19,1000,(19,9,-6,39))]:
        values = [Fraction(10*k*j,n) for j in (100,45,-31,203)]
        require(all(abs(a-b) < Fraction(1,2) for a,b in zip(values,row)), (k,n))
        print(f"{k}/{n}", row)


if __name__ == "__main__":
    catalogue()
    review()
