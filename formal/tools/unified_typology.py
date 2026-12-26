"""离线重读《灵枢》原表，核查全部选项及香港两表的有限覆盖。"""
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import re

from unified_external import BASE_COUNTS, BASE_LABELS, CMP, LABELS, LONG, PRIMARY, SHORT

ROOT = Path(__file__).resolve().parents[2]
LEAN = (ROOT / "formal/MedicalHarness/Unified/Typology.lean").read_text(encoding="utf-8")


def source():
    corpus = (ROOT / "corpus/黄帝内经.txt").read_text(encoding="utf-8").splitlines()
    lines = {}
    for row in (ROOT / "formal/outline.tsv").read_text(encoding="utf-8").splitlines():
        key, book, num, _, _, _, head = row.split("\t")
        if book in ("LS47", "LS50", "LS64", "LS71"):
            lines[key] = corpus[int(num) - 1]
            assert lines[key].startswith(head)
    for key in ("LS64.2", "LS71.12"):
        assert "不與焉" in lines[key]
    for key, words in (
        ("LS71.10", ["動而後之", "乃反慍怒", "好言大事", "好為外交", "居處安靜"]),
        ("LS71.11", ["多陰而無陽", "多陰少陽", "多陽而少陰", "多陽少陰", "其陰陽之氣和"]),
        ("LS71.12", ["黮黮然黑色", "行而似伏", "反身折膕", "立則好仰", "委委然"]),
        ("LS64.8", ["七歲", "十六歲", "二十五歲", "三十四歲", "四十三歲", "五十二歲", "六十一歲"]),
        ("LS50.18", ["六十歲，心氣始衰，善憂悲", "七十歲，脾氣虛"]),
    ):
        offsets = [lines[key].index(word) for word in words]
        assert sorted(offsets) == offsets and len(set(offsets)) == len(words)
    for i, (colour, organ) in enumerate(zip("赤白青黃黑", "心肺肝脾腎")):
        line = lines[f"LS47.{8+i}"]
        assert f"{colour}色小理者，{organ}小。粗理者，{organ}大。" in line
        assert all(organ+x in lines[f"LS47.{3+i}"] for x in ("小","大","高","下","堅","脆","端正","偏傾"))
    assert "𩩲𩨗長者，心下堅" in lines["LS47.8"]
    assert "五藏皆小者" in lines["LS47.13"] and "五藏皆大者" in lines["LS47.13"]

    # 各形首名和四个实际部位。只核篇内明列的色、头、能时和两个字词。
    locations = {}
    for i, (shape, hue) in enumerate(zip("木火土金水", "蒼赤黃白黑")):
        s = lines[f"LS64.{i+3}"].split(shape + "形之人，")[1]
        root = re.search(r"比於?(上.)，", s)[1]
        limb, channel = re.search(r"([手足])(厥陰|太陰|少陰)", s).groups()
        assert hue + "色" in s and (("小頭" in s) != ("大頭" in s))
        assert ("能秋冬，不能春夏" in s) != ("能春夏，不能秋冬" in s)
        common = ("大頭" in s, "能秋冬，不能春夏" in s, "急心" in s, "搖" in s)
        locations[root] = (None, None, channel, limb, *common, i)
        subs = re.findall(r"([^，。]{1,2})之(?:人|為人)，比於([左右])([手足])(..)，..之([上下])", s)
        assert len(subs) == 4
        for name, side, arm, group, vertical in subs:
            locations[name] = (side, vertical, group, arm, *common, i)
    assert len(locations) == 25
    addresses = [k[:4] for k in locations.values()]
    assert len(set(addresses)) == 25
    order = sorted(locations, key=lambda name: (
        locations[name][-1], (None,"左","右").index(locations[name][0]),
        (None,"上","下").index(locations[name][1])))
    lean_order = re.findall(r'"([^"]+)"', LEAN.split("ordered = (")[1].split("].map some")[0])
    assert order == lean_order
    print("按列出的经位复原", *order)
    return locations


def all_menus(rows):
    # 两条原文可能拥有同一实见色，当且仅当相应色集有交。
    fields = "侧位经肢头时急摇色"
    minimal = {}
    covered = 0
    for offset_mask in range(1, 32):
        D = [d for d in range(5) if offset_mask >> d & 1]
        colours = [{(s+d) % 5 for d in D} for s in range(5)]
        u, v = (colours[0].isdisjoint(colours[i]) for i in (1, 2))
        differences = {}
        for (n, g), (m, h) in combinations(rows.items(), 2):
            delta = sum(1 << i for i in range(8) if g[i] != h[i])
            if colours[g[-1]].isdisjoint(colours[h[-1]]):
                delta |= 1 << 8
            differences[delta] = (n, m)
        okay = []
        for mask in range(1 << len(fields)):
            l, r, x, arm, b, t, eager, y, hue = (bool(mask >> i & 1) for i in range(9))
            a = arm or eager
            f, g = hue and u, hue and v
            criterion = l and r and any((x and a, x and b, f and g, x and t and f,
                  a and b and y, a and b and g, a and t and y, a and t and g,
                  a and y and g, b and t and y, b and y and g, t and y and f))
            observed = all(mask & delta for delta in differences)
            assert criterion == observed
            covered += 1
            if observed:
                okay.append(mask)
        keys = [m for m in okay if all(m ^ (1 << j) not in okay for j in range(9) if m >> j & 1)]
        for m in keys:
            for j in range(9):
                if m >> j & 1:
                    assert any(m & delta == 1 << j for delta in differences)
        sig = (len(okay), ["".join(f for j, f in enumerate(fields) if m >> j & 1) for m in keys])
        assert minimal.setdefault((u, v), sig) == sig
    for uv, sig in minimal.items():
        print("相邻与隔位分色", uv, "充分组数、极小组", *sig)
    assert covered == 31*512
    print("逐对核对", covered, "组")


def pairs():
    # 两次分别给独立记录，原始五态只强制对应特征为真。
    # 在多阴、多阳两个组内各试一对互斥。和平行已由三组读数单独分开。
    pairings = ((0, 1), (2, 3))
    panels = {}
    for seen, ex in product(range(16), range(4)):
        admissible = [r for r in range(32)
                      if all(not (ex >> j & 1 and r >> a & 1 and r >> b & 1)
                             for j, (a, b) in enumerate(pairings))]
        readings = [{r & seen for r in admissible if r >> i & 1} for i in range(5)]
        assert all(readings)
        panels[seen, ex] = [readings[a].isdisjoint(readings[b]) for a, b in pairings]
    n = sufficient = 0
    for (s, a), (t, b), z in product(panels, panels, (0, 1)):
        f = (z or (a & 1 and s & 3) or (b & 1 and t & 3))
        g = (a & 2 and s & 12) or (b & 2 and t & 12)
        i, j = panels[s, a]
        k, l = panels[t, b]
        assert bool(f and g) == bool((z or i or k) and (j or l))
        sufficient += bool(f and g)
        n += 1
    print("五态，姿态与行事面板", n, "组，充分", sufficient)


def paired_tables():
    # 按旧表重算九项，另查 Lean 七组见证的每一列。
    source_counts = LEAN.split("def counts :")[1].split("def need")[0]
    assert tuple(int(x) for x in re.findall(r"\d+", source_counts)) == sum(CMP, ())
    rows = [(int(n), tuple(map(int, parts.split(","))))
            for n, parts in re.findall(r"group (\d+) \[([0-3,]+)\]", LEAN)]
    assert len(rows) == 7 and sum(n for n, _ in rows) == 1084
    for i, (name, lower) in enumerate(zip(LABELS, CMP)):
        counts = tuple(sum(n for n, vals in rows if vals[i] == j) for j in range(4))
        assert all(x <= y for x, y in zip(lower, counts))
        print(name, "七组补表", counts, "三张表各自分歧数",
              *(items[i][1] + items[i][2] for items in (CMP, SHORT, LONG)))
    # 小表穷尽全部古典阳性人数及两个容差，和直接逐人分配的格数比较。
    checks = 0
    for a,b,c,d in product(range(3), repeat=4):
        n = a+b+c+d
        exact = set()
        for x,y,z,w in product(*(range(t+1) for t in (a,b,c,d))):
            k = x+y+z+w
            exact.add((k,a+b+k-2*(x+y),a+c+k-2*(x+z)))
        for k,u,v in product(range(n+1), repeat=3):
            p = max(0, (a+b+k-u+1)//2)
            q = max(0, (a+c+k-v+1)//2)
            possible = p <= min(k,a+b) and q <= min(k,a+c) and p+q <= min(a,k)+min(a+b+c,k)
            assert possible == any(i == k and j <= u and l <= v for i,j,l in exact)
            checks += 1
    print("同一指标两规程容差复算", checks)


# 表 4。逐列为标签编号，按已转录的九项顺序从 0 起。
BASE = [(15,""),(364,"1"),(120,"48"),(98,"3457"),(91,"02678"),(102,"1234567"),
        (97,"02345678"),(51,"125"),(52,"236"),(27,"012346"),(63,"135678")]
EXCLUSIVE = [(15,""),(215,"0"),(97,"12345678"),(149,"1"),(91,"24567"),(90,"134678"),
             (102,"1235678"),(2,"56"),(118,"34"),(32,"238"),(71,"157"),(48,"1245"),(50,"1268")]
LINKED = [(15,""),(364,"1"),(120,"36"),(103,"457"),(102,"0234678"),(97,"12345678"),
          (46,"2578"),(52,"2345"),(23,"01568"),(68,"12378"),(35,"045678"),(55,"012456")]
LINKED_EXCLUSIVE = [(15,""),(34,"0"),(181,"0"),(97,"12345678"),(149,"1"),(120,"28"),
                    (91,"13567"),(90,"124567"),(25,"347"),(78,"134"),(46,"2357"),
                    (52,"2468"),(15,"1234678"),(87,"1345678")]


def check_base(rows, exclusive=False):
    assert all(set(tags).issubset("012345678") for _,tags in rows)
    assert all(n>0 and tags == "".join(sorted(set(tags))) for n,tags in rows)
    if exclusive:
        assert all("0" not in tags or tags == "0" for _,tags in rows)
    assert tuple(sum(n for n,r in rows if len(r)==k) for k in range(9)) == BASE_COUNTS
    assert tuple(sum(n for n,r in rows if str(i) in r) for i in range(9)) == BASE_LABELS


def possibilities(weights):
    # 第 t 个二进位表示能由若干整组凑出恰好 t 人。
    s = 1
    for n in weights:
        s |= s << n
    return s


def can_hit(weights, lo, hi):
    return possibilities(weights) >> lo & ((1 << (hi-lo+1))-1)


def candidates(n, extra):
    # 每个正的型数先占一组，枚举至多两次额外分拆。相同人数的组仍按位置区分。
    keys = tuple(n)
    for k in range(extra+1):
        for cells in combinations_with_replacement(keys,k):
            base = [(j,n[j]) for j in keys if j not in cells]
            if not cells:
                yield base
            elif k == 1:
                i, = cells
                for a in range(1,n[i]//2+1):
                    yield base+[(i,a),(i,n[i]-a)]
            elif cells[0] == cells[1]:
                i = cells[0]
                for a in range(1,n[i]//3+1):
                    for b in range(a,(n[i]-a)//2+1):
                        yield base+[(i,a),(i,b),(i,n[i]-a-b)]
            else:
                i,j = cells
                for a in range(1,n[i]//2+1):
                    for b in range(1,n[j]//2+1):
                        yield base+[(i,a),(i,n[i]-a),(j,b),(j,n[j]-b)]


def assign(rows, target, paired):
    # 每个类型在这些组上的位置必须给出该型的总人数。
    # 同时核表 11 时先宽放余下四人能任意填入任何一格。只用于证明下界。
    tag_bits = sum(1 << t for t in set(target))
    if tag_bits & ~possibilities(w for _,w in rows):
        return False
    totals = [0]
    for _,w in rows:
        totals += [x+w for x in totals]
    options = {t:[] for t in target}
    for bits,t in enumerate(totals):
        if t in options:
            options[t].append(bits)
    order = sorted(range(len(target)),key=lambda i:len(options[target[i]]))
    choices = []
    for i in order:
        q = target[i]
        masks = options[q]
        if paired:
            a,b,c,d = CMP[i]
            masks = [s for s in masks if
                can_hit([w for j,(_,w) in enumerate(rows) if s>>j&1],a-4,q-b+4) and
                can_hit([15]+[w for j,(_,w) in enumerate(rows) if not s>>j&1],c-4,1080-q-d+4)]
        if not masks:
            return False
        choices.append(masks)

    def finish(counts, j):
        if j == len(target):
            return not any(counts)
        must = sum(1 << k for k,v in enumerate(counts) if v == len(target)-j)
        forbidden = sum(1 << k for k,v in enumerate(counts) if v == 0)
        for bits in choices[j]:
            if must & ~bits or forbidden & bits:
                continue
            if finish([v-(bits>>k&1) for k,v in enumerate(counts)],j+1):
                return True
        return False

    return finish([k for k,_ in rows],0)


def lower(exclusive, paired):
    # 人数为零型的 15 人必同一量表答案。平和独占时另固定平和 215 人与全八型 97 人。
    n = dict(enumerate(BASE_COUNTS[1:],1))
    assert not (exclusive and paired)
    extra = 2 if exclusive or paired else 1
    target = BASE_LABELS
    if exclusive:
        n[1] -= BASE_LABELS[0]
        eight = n.pop(8)
        target = tuple(t-eight for t in BASE_LABELS[1:])
    num = 0
    for rows in candidates(n,extra):
        num += 1
        assert not assign(rows,target,paired), rows
    print("平和独占",exclusive,"约束配对",paired,"拒绝人数分拆",num)


def linked_witness(rows):
    # 一次性列出所有组、所有医师读数。1080 人内已经足够，余下四人可以一项都不配对。
    answer = [set() for _ in rows]
    for i,(a,b,c,d) in enumerate(CMP):
        for positive,lo,neg in ((True,a,b),(False,c,d)):
            eligible = [j for j,(_,s) in enumerate(rows) if (str(i) in s)==positive]
            upper = sum(rows[j][0] for j in eligible) - neg
            choice = next(group for r in range(len(eligible)+1) for group in combinations(eligible,r)
                          if lo <= sum(rows[j][0] for j in group) <= upper)
            for j in choice:
                answer[j].add(i)
    for i,lower in enumerate(CMP):
        outcome = [0]*4
        for (n,labels), answers in zip(rows,answer):
            outcome[2*(str(i) not in labels)+(i not in answers)] += n
        assert all(t<=s for t,s in zip(lower,outcome))
    assert len({(q,tuple(sorted(a))) for (_,q),a in zip(rows,answer)}) == len(rows)
    return [(n,q,"".join(map(str,sorted(a)))) for (n,q),a in zip(rows,answer)]


def hangzhou():
    # 平和与仅倾向另占两个非空输出。每行的兼夹型、倾向型可用不同的非主型。
    counts = {2}
    total, low, high = 0, 0, 0
    for name,n,a,b in PRIMARY:
        feasible = {}
        for x in range(n+1):
            cells = (x,a-x,b-x,n-a-b+x)
            if min(cells) >= 0:
                feasible[x] = sum(r>0 for r in cells)
        assert feasible == {x:3+int(a+b-n<x<a) for x in range(a+b-n,a+1)}
        counts = {c+d for c in counts for d in set(feasible.values())}
        total += n
        low += min(feasible)
        high += max(feasible)
        print(name, "兼夹且另有倾向", min(feasible), max(feasible))
    assert total+1931+2234 == 8665 and (low,high)==(926,2388)
    assert counts == set(range(26,35))
    print("杭州所有可达回答数",sorted(counts))


def main():
    all_menus(source())
    pairs()
    paired_tables()
    check_base(BASE)
    check_base(EXCLUSIVE,True)
    check_base(LINKED)
    check_base(LINKED_EXCLUSIVE,True)
    print("同人补表",linked_witness(LINKED))
    print("平和独占的同人补表",linked_witness(LINKED_EXCLUSIVE))
    assert min(CMP[0][:2]) > 1084-sum(BASE_COUNTS)
    lower(False,False)
    lower(True,False)
    lower(False,True)
    hangzhou()


if __name__ == "__main__":
    main()
