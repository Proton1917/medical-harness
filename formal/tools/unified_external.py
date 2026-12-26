"""复算 Wong 等表 4、10、11、13 与 Wu 等表 2。只用发表的汇总数。"""
from fractions import Fraction
from itertools import product

# Wong et al. 2013, doi:10.1155/2013/481491。依该文九项顺序。
LABELS = ("平和", "气虚", "阳虚", "阴虚", "痰湿", "湿热", "血瘀", "气郁", "特禀")
# 四格统一为首项与对照的 是是、是否、否是、否否。重测表按表头重新排序。
CMP = ((34,170,28,813), (69,524,64,391), (65,347,69,564),
       (101,328,126,491), (82,350,107,507), (45,362,60,581),
       (49,372,62,563), (40,400,25,580), (15,345,5,681))
SHORT = ((47,11,64,96), (59,47,4,112), (33,37,6,142),
         (24,46,7,141), (32,46,8,133), (25,44,10,139),
         (32,40,11,135), (30,49,7,133), (26,42,9,142))
LONG = ((54,14,91,239), (109,123,8,163), (94,62,25,217),
        (80,79,18,222), (72,108,10,209), (70,84,16,229),
        (86,82,20,211), (75,103,12,211), (55,90,13,241))
BASE_COUNTS = (15,364,120,103,98,91,90,102,97)
BASE_LABELS = (215,607,420,439,444,411,432,451,371)

# Wu et al. 2025, doi:10.1186/s13020-025-01268-x。各行主型数、兼夹数、另有倾向数。
PRIMARY = (("气虚",1425,692,927), ("痰湿",957,417,595), ("阳虚",813,505,562),
           ("阴虚",527,278,381), ("湿热",395,231,292), ("气郁",216,156,166),
           ("特禀",98,62,64), ("血瘀",69,47,51))


def paired(title, rows, total):
    print(title, "四格 有效数 一致率% κ 对照是时同判% 对照否时同判% 两率均值% 首项是时同判% 最少单值错误 复制相对全否的错误增量界")
    for name, (a,b,c,d) in zip(LABELS, rows):
        n = a + b + c + d
        assert min(a,b,c,d) > 0 and n <= total
        chance = (a+b)*(a+c) + (c+d)*(b+d)
        kappa = Fraction(n*(a+d) - chance, n*n - chance)
        gap, missing = b-a, total-n
        print(name, (a,b,c,d), n, f"{100*(a+d)/n:.2f}", f"{float(kappa):.3f}",
              f"{100*a/(a+c):.1f}", f"{100*d/(b+d):.1f}", f"{50*(a/(a+c)+d/(b+d)):.2f}",
              f"{100*a/(a+b):.2f}", min(a,b)+min(c,d),
              (gap-missing, gap+missing))


def hangzhou():
    assert 10268 - 1119 - 9 - 16 - 459 == 8665
    total, composite, tendency = [sum(col) for col in list(zip(*PRIMARY))[1:]]
    assert (total, composite, tendency) == (4500,2388,3038)
    print("杭州，若把倾向也判入，集合改变、至少一项判入新增")
    print(tendency+2234, f"{(tendency+2234)/8665:.2%}", 2234, f"{2234/8665:.2%}")
    # 每行只有“报全”和“取多数”需要保留。独立用三选一完整枚举复核。
    rules = []
    for answers in product(("是", "否", "两者"), repeat=len(PRIMARY)):
        extra, misses = 0, 0
        for (_, n, y, _), ans in zip(PRIMARY, answers):
            if ans == "两者":
                extra += n
            elif ans == "是":
                misses += n-y
            else:
                misses += y
        rules.append((misses,extra,answers))
    assert len(rules) == 6561
    print("杭州，额外宽度上限 最少漏报 实用额外宽度 按表 2 顺序给出的集合")
    for cap in (0,1125,2250,3375,4499,4500):
        print(cap, *min(x for x in rules if x[1] <= cap))


def main():
    assert sum(BASE_COUNTS) == 1080
    assert sum(i*n for i,n in enumerate(BASE_COUNTS)) == sum(BASE_LABELS) == 3790
    print("香港，至少两型人数、单取一型至少漏掉的标签数",
          sum(BASE_COUNTS[2:]), sum(BASE_LABELS)-sum(BASE_COUNTS[1:]))
    paired("表 11 医师", CMP, 1084)
    paired("表 10 两周", SHORT, 225)
    paired("表 13 三至六个月", LONG, 1084)
    hangzhou()


if __name__ == "__main__":
    main()
