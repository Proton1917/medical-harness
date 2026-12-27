"""从底本复算五位函数、时日和病传。--library 另查工程内已有十书文本及补查三种难经注本，全程只读。"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from pathlib import Path
import re

import unified_calendar as calendar
from unified_courses import DAYS, NORMAL, count_maps, lingshu, nanjing, require, suwen

FORMAL = Path(__file__).resolve().parents[1]
CORPUS = FORMAL.parent / "corpus"
ORGANS = "肝心脾肺腎"
ELEMENTS = "木火土金水"
SIMPLE = "肝心脾肺肾"
SLOTS = range(5)


def lines(book):
    return (CORPUS / f"{book}.txt").read_text(encoding="utf8").splitlines()


def read_tables(sw, nj):
    control, generate = nanjing(nj[309])
    require(all(control[o] == SIMPLE[(i+2)%5] and generate[o] == SIMPLE[(i+1)%5]
                for i, o in enumerate(SIMPLE)), "五十三难")
    days = re.findall(r"([肝心脾肺腎])主(長夏|[春夏秋冬]).{0,14}其日(..)", "".join(sw[482:485]))
    require("".join(o for o, _, _ in days) == ORGANS and
            "".join(day for _, _, day in days) == calendar.STEMS, "日干")
    cold, hot = (dict(re.findall(rf"(.)移{t}於(.)", s)) for t, s in zip("寒熱", sw[784:786]))
    principal = {l: ELEMENTS.index(x) for b, x in re.findall(r"(..)之歲，(.)運統之", sw[1348]) for l in b}
    calendar_days = {o: d for d, o in re.findall(r"以((?:季夏|[春夏秋冬])..)[傷中]於.者，為(.)風", sw[884])}
    phases = re.findall(r"(.)受氣於(.)，傳之於(.)，氣舍於(.)，至(.)而死", sw[412])
    require(len(phases) == len(calendar_days) == len(days) == 5, "脏与季节")
    for i, (o, season, letters) in enumerate(days):
        child, target, incoming, mother = [(i+j)%5 for j in range(1, 5)]
        require(phases[i] == tuple(ORGANS[j] for j in [i, child, target, mother, incoming]), (i, phases))
        expected = tuple(days[j][1] for j in (child, incoming, mother, i))
        aliases = re.findall(r"[愈甚持起][在於](長夏|[春夏秋冬])", sw[485+i])
        require(tuple(aliases) == expected, ("愈甚持起", i))
        require(calendar_days[o] == season.replace("長夏", "季夏")+letters, calendar_days[o])
        row = nj[321+i]
        trio = re.search(r"(.)病傳於?(.)，\2當傳(.)", row).groups()
        require(trio == (ORGANS[incoming], o, ORGANS[target]) and
                f"以{calendar_days[trio[2]]}日得之" in row, row)
        severe, sweat, death = re.search(r"(..)甚，(..)大汗，氣逆則(..)死", sw[678+i]).groups()
        require((severe, sweat) == (days[incoming][2], letters) and
                death == ("戊已" if i == 4 else severe), (severe, sweat, death))
    columns = [tuple((i+d)%5 for i in SLOTS) for d in SLOTS]
    columns += [tuple(ORGANS.index(f[o]) for o in ORGANS) for f in (hot, cold)]
    columns += [tuple(principal[s[j]] for _, _, s in days) for j in (0, 1)]
    require(len(set(columns)) == 9, "九列不应重合")
    return columns, control


def maximal_sets(options):
    return {a for a in options if not any(a < b for b in options)}


def chart_search(columns):
    # 对每种排列，逐列按位移分组。每组选取任一单元时，整组都能一并取入。
    full, affine, partitions = set(), set(), set()
    for chart in permutations(SLOTS):
        groups, linear = [], []
        for j, f in enumerate(columns):
            parts = defaultdict(int)
            for i in SLOTS:
                parts[(chart[f[i]]-chart[i])%5] |= 1 << i
            groups.append(tuple(sorted(parts.values())))
            if any(len({(chart[f[i]]-a*chart[i])%5 for i in SLOTS}) == 1 for a in SLOTS):
                linear.append(j)
        full.add(frozenset(i for i, g in enumerate(groups) if len(g) == 1))
        affine.add(frozenset(linear))
        partitions.add(tuple(groups))
    require(maximal_sets(full) == {frozenset(SLOTS), frozenset((0, 5))}, full)
    require(maximal_sets(affine) == {frozenset((*SLOTS, 7, 8)), frozenset((0, 5, 8))}, affine)
    candidates = {v for groups in partitions for v in product(*groups)}
    # 每列原选非空。在另一排列下，若可加格，则每列必有且仅有一个包含它的组。
    def extensible(v, groups):
        larger = False
        for block, choices in zip(v, groups):
            for allowed in choices:
                if block & allowed == block:
                    larger |= block != allowed
                    break
            else:
                return False
        return larger

    maximal = [v for v in candidates if not any(extensible(v, g) for g in partitions)]
    sizes = Counter(sum(bin(b).count("1") for b in v) for v in maximal)
    require(len(partitions) == 6 and max(sizes) == 32 and sizes[32] == 50, sizes)
    require(all(v[:5] == (31,)*5 for v in maximal if sum(bin(b).count("1") for b in v) == 32),
            "最大方案遗漏主表")
    print(f"120 种重排，平移与仿射各两套极大整列族。逐格有 {len(partitions)} 套分组，"
          f"{len(candidates)} 个候选，{len(maximal)} 个极大方案。按保留格数分布为 {sorted(sizes.items())}。")


def year_search(sw):
    data = calendar.table(calendar.sources())
    # 只取所问的两个文本结果，不能按岁号直接填入天符。
    roots = dict(re.search(r"(..)司天，.淫所勝.*病本于(.)", s).groups() for s in sw[1865:1871])
    affected = {}
    for s in sw[1488:1493]:
        m, fragment = re.search(r"歲(.)太過，[^，]+，([^，。]+)", s).groups()
        affected[m] = next(o for o in ORGANS if o in fragment)
    adverse = dict(re.search(r"歲(.)不及，([^，]+)", s).groups() for s in sw[1494:1499])
    tagged, fallible, groups = [], [], defaultdict(set)
    weather = ["風迺大行", "炎火迺行", "濕迺大行", "燥迺大行", "寒迺大行"]
    for n in range(60):
        name = calendar.year(n)
        upper, middle, lower = data[name]["triple"]
        strong = middle.startswith("太")
        x = ORGANS.index(affected[middle[-1]]) if strong else weather.index(adverse[middle[-1]])
        y = ORGANS.index(roots[upper[:2]])
        earth = lower[-1] == middle[-1]
        groups[x, y].add(earth)
        if x == y:
            fallible.append(name)
        if x == (y if y in (1, 3) else (y+1)%5):
            tagged.append((name, "上臨"))
        if earth:
            tagged.append((name, "下加" if strong else "下加少"))
    explicit = [(a, tag + ("少" if tag == "下加" and scale == "少" else ""))
                for pair, scale, tag in re.findall(r"((?:..、)..)，([太少]).(上臨|下加)", sw[1693])
                for a in pair.split("、")]
    actual = {name for name, tag in explicit if tag == "上臨"}
    require(len(explicit) == 24 and sorted(explicit) == sorted(tagged), (tagged, explicit))
    require(len(actual & set(fallible)) == 6 and len(fallible) == 12, "未转向对照")
    require(len(groups) == 25 and {p for p in groups if len(groups[p]) > 1} == {(0, 3), (2, 3)}, groups)
    print("六十岁三种纪名逐岁吻合。直比相等漏取", sorted(actual - set(fallible)),
          "误取", sorted(set(fallible) - actual), "。")


def course_pairs(sw, signs, events):
    """按 X18 以起病处对读三段日数、末候和冬夏时称。肾组夏时保留两读。"""
    def timing(row):
        days = [DAYS[d] for d in re.findall(r"[。，]([一二三五六十])日", row)]
        end = re.search(r"死[。，]冬([^，]+)，夏([^。]+)。", row)
        require(len(days) == 4 and end, row)
        return days, end[1].translate(NORMAL), end[2]

    left = dict(zip(signs, map(timing, sw[1319:1326])))
    right = dict(zip(events, map(timing, sw[2545].split("病先發於")[1:])))
    original, adopted = set(), set()
    for source, (days, winter, summer) in left.items():
        gaps, cold, hot = right[source]
        require(days[:3] == gaps[:3], ("三段日数", source, days, gaps))
        if source == "胃":
            require((days[3], gaps[3], winter, cold) == (6, 2, "夜半后", "夜半"), "胃组末候与冬时")
        if hot == "蚤食":
            hot = "早食"
        require(summer == hot or (source, summer, hot) == ("肾", "晏晡", "早晡"), ("夏时", source))
        if days == gaps and winter == cold:
            adopted.add(source)
            if summer == hot:
                original.add(source)
    require(original == signs.keys() - {"胃", "肾"} and adopted == signs.keys() - {"胃"},
            ("两读合段", original, adopted))
    return original, adopted


def course_search(sw, law):
    _, signs = suwen(sw)
    _, events = lingshu(sw[2545])
    views = count_maps(events, law)
    require(len(views) == 8 and signs.keys() == events.keys(), "病传路径与归属")
    original, adopted = course_pairs(sw, signs, events)
    answers = {}
    for view in views:
        bits = view["胃"] == "肾", view["膂膀胱"] == "心", view["膀胱"] == "肾"
        cells, raw, meanings = [], [], {}
        for source, visits in events.items():
            now, path = 0, [(0, view[source])]
            for phrase, (delay, place) in zip(signs[source], visits):
                require(meanings.setdefault(phrase, view[place]) == view[place], ("候位不一", phrase))
                now += delay
                if path[-1][1] != view[place]:
                    path.append((now, view[place]))
            if source not in adopted:
                continue
            for (_, x), (t, y), (u, z) in zip(path, path[1:], path[2:]):
                require(law[x] == y and law[y] == z, path)
                cells.append((SIMPLE.index(y), u-t))
                if source in original:
                    raw.append(cells[-1])
        require(raw == cells, ("肾组夏时两读下的三脏日数", bits))
        require([d for i, d in cells if i == 0] == [5, 1], cells)
        answers[bits] = set(cells)
        a = (2, 5) in cells
        require((a, (4, 5 if a else 3) in cells, (4, 1) not in cells) == bits, "三问")
    keys = sorted(set.union(*answers.values()))
    feasible = [frozenset(ask) for n in range(len(keys)+1) for ask in combinations(keys, n)
                if len({tuple(k in a for k in ask) for a in answers.values()}) == 8]
    minimal = [x for x in feasible if not any(y < x for y in feasible)]
    require(set(minimal) == {frozenset(((2, d), (4, 1), (4, 3), (4, 5))) for d in (5, 8)}, minimal)
    print("625 种归属中 8 种符合路径。固定四问有两套极小解，依答复选择时三问足够。")


def library_search():
    library = FORMAL / ".lake" / "tmp" / "library"

    def text(title):
        return (library / f"{title}.txt").read_text(encoding="utf8")

    matches = []
    for title in ("溫熱論", "溫熱經緯", "溫熱逢源"):
        source = text(title)
        for pattern in (r"[肝心脾肺腎](?:傳|移|入)於?[肝心脾肺腎]", r"[木火土金水](?:克|剋|乘|勝)[木火土金水]"):
            matches.extend((title, m.group(1)) for m in re.finditer(f"(?=({pattern}))", source))
    require(matches == [("溫熱經緯", s) for s in ["火剋金", "火剋金", "木剋土", "水勝火", "水勝火"]], matches)
    for title, quote in (("溫熱經緯", "火本剋金，而肺邪反傳於心，故曰逆傳也。"),
                         ("溫熱經緯", "《難經》從所勝來者為微邪，章氏引為逆傳心包解，誤矣！"),
                         ("難經集註", "心病肺脈來乘。故云微邪。"),
                         ("難經本義", "傷寒為微邪，從所勝而來，火勝金也。"),
                         ("難經經釋", "臟氣既受制於我，則邪氣亦不能深入，故為微邪。"),
                         ("類經", "氣王之日，即所勝也。王則勝邪"),
                         ("素問識", "簡按今從高說。而存下文"),
                         ("素問吳註", "甲乙為木，肝當王也，故大汗"),
                         ("重廣補注黃帝內經素問", "氣王日為所勝，王則勝邪"),
                         ("金匱懸解", "肝木剋土，脾土剋水，腎水剋火，心火剋金，肺金剋木"),
                         ("金匱要略心典", "故治肝實者。先實脾土"),
                         ("金匱要略廣註", "通節皆治肝虛之法也")):
        require(quote in text(title), (title, quote))
    print("三书直连文句、七书短引及补查三种难经注本均已回查。", matches)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--library", action="store_true", help="复查工程中已有的十三种逐书资料")
    args = parser.parse_args()
    sw, nj = lines("黄帝内经"), lines("难经")
    columns, law = read_tables(sw, nj)
    chart_search(columns)
    year_search(sw)
    course_search(sw, law)
    if args.library:
        library_search()


if __name__ == "__main__":
    main()
