"""从本地原文重取干支、上下中位、漏刻及各步明文。只读，--detail 显示逐岁与逐步记录。"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[2]
STEMS = "甲乙丙丁戊己庚辛壬癸"
BRANCHES = "子丑寅卯辰巳午未申酉戌亥"
SKY = "少陰火 太陰土 少陽相火 陽明金 太陽水 厥陰木".split()
MIDDLE = "太宮土 少商金 太羽水 少角木 太徵火 少宮土 太商金 少羽水 太角木 少徵火".split()
STEPS = "初二三四五終"
HEADER = (41, 33, 25, 17, 8, 49)
PHASES = (47, 39, 31, 23, 14, 54)
YEAR = f"[{STEMS}][{BRANCHES}]"
NAMES = [a[:2] for a in SKY]


def require(ok, where):
    if not ok:
        raise ValueError(where)


def sources():
    corpus = {k: (ROOT / f"corpus/{f}.txt").read_text(encoding="utf-8").splitlines()
              for k, f in (("SW", "黄帝内经"), ("NJ", "难经"), ("SH", "伤寒杂病论"), ("WB", "温病条辨"))}
    corpus["LS"] = corpus["SW"]
    rows = {}
    for line in (ROOT / "formal/outline.tsv").read_text(encoding="utf-8").splitlines():
        key, _, start, _, _, _, prefix = line.split("\t", 6)
        if key[:2] in corpus:
            rows[key] = corpus[key[:2]][int(start)-1]
            require(rows[key].startswith(prefix), key)
    return rows


def year(n):
    return STEMS[n%10] + BRANCHES[n%12]


def table(rows):
    """前表不依赖补文。后表另取已有校读的高本两组，补文不领本地行键。"""
    early = {}
    for s, start in enumerate(HEADER):
        for k in range(start, start+5):
            key = f"SW71A.{k}"
            raw = rows[key].split("之紀也。")[-1]
            clean = re.sub("（[^）]*）", "", raw)
            years = re.findall(YEAR, clean)
            require(len(years) == 2 or key == "SW71A.21" and years == ["辛卯", "辛酉", "辛卯"], key)
            require(len(set(years)) == 2, key)
            for name in set(years):
                m = MIDDLE[STEMS.index(name[0])]
                require(name not in early and BRANCHES.index(name[1])%6 == s and
                        clean.startswith(f"{NAMES[s]}、{m[:2]}、{NAMES[(s+3)%6]}"), (key, name))
                early[name] = key
    require(set(early) == {year(k) for k in range(60)}, "六政岁名")
    reading = (ROOT / "docs/校读/素问.md").read_text(encoding="utf-8")
    add = re.findall(r"《黄帝素问直解》六元正纪.{4}岁\][^「\n]+「([^」]+)」", reading)
    require(len(add) == 2, "补读来源")
    entries = [(f"SW71B.{k}", rows[f"SW71B.{k}"]) for k in range(26, 54)]
    entries[22:22] = [(None, line) for line in add]
    matched = {}
    for i, (key, raw) in enumerate(entries):
        match = re.search(f"({YEAR})、?({YEAR})歲?[，。]上([^，。]+)，中([^，。]+)運，下([^，。]+)", raw)
        require(match is not None, (i, key))
        a, b, sky, mid, earth = match.groups()
        require((a, b) == (year(i), year(i+30)) and (sky, mid, earth) ==
                (SKY[i%6], MIDDLE[i%10], SKY[(i+3)%6]), (i, key))
        for name in (a, b):
            matched[name] = dict(ordinal=i, earlier=early[name], later=key,
                                 reading=None if key else "SWB.1727.a", triple=[sky, mid, earth])
    require(set(matched) == set(early), "前后两表")
    require({key for key, a in matched.items() if a["later"] is None} ==
            {"丙戌", "丙辰", "丁亥", "丁巳"}, "补入点")
    return matched


def number(v):
    nums = "〇一二三四五六七八九"
    if v == "百":
        return 100
    if "十" not in v:
        return nums.index(v)
    tens, ones = v.split("十")
    return 10 * nums.index(tens or "一") + nums.index(ones or "〇")


def clock(rows, years):
    """以末刻的半刻数核算，次格起刻按原书整刻或六分另验。"""
    for y in range(4):
        raw = rows[f"SW68.{40+y}"]
        require(year(y) in raw, ("起岁", y))
        marks = re.findall(r"始於(?:水下)?([一二三四五六七八九十]+)刻(六分)?，終於(?:水下)?([一二三四五六七八九十百]+)刻(半)?", raw)
        require(len(marks) == 6, ("每岁六步", y))
        for i, (begin, fraction, end, half) in enumerate(marks):
            t = (6*y+i)*12175
            require(2*number(end) + bool(half) == (t+12175-1)%200+1, ("终刻", y, i))
            require((number(begin), bool(fraction)) == (t%200//2 + (1-t%2), bool(t%2)), ("起刻", y, i))
    groups = re.findall(f"([{BRANCHES}]{{3}})歲氣會同", rows["SW68.45"])
    require(len(groups) == 4 and sorted("".join(groups)) == sorted(BRANCHES), "气会四组")
    require(all(len({BRANCHES.index(b)%4 for b in group}) == 1 for group in groups), "气会错位")
    require("次戊辰歲初之氣，復始於一刻" in rows["SW68.43"], "复位")
    support = defaultdict(set)
    for n in range(60):
        d = years[year(n)]
        d["first_ke"] = 1 + (n*25)%100
        support[tuple(d["triple"])].add(d["first_ke"])
    counts = Counter(tuple(sorted(a)) for a in support.values())
    require(counts == {(1, 51): 15, (26, 76): 15}, counts)
    code = {(v["ordinal"], (v["first_ke"]-1)//25) for v in years.values()}
    require(code == {(r,c) for r,c in product(range(30), range(4)) if r%2 == c%2}, "奇偶")
    require(len({(v["ordinal"], v["first_ke"] > 50) for v in years.values()}) == 60, "恢复岁次")
    return {"observed_steps": 24, "rows": len(support), "same_year_pairs": len(code),
            "all_pairs": 30*4, "blocks": len(counts)}


def fire_sites(rows):
    cells = {}
    for s, k in enumerate(PHASES):
        key = f"SW71A.{k}"
        raw = rows[key]
        require(re.findall(r"([初二三四五終])之氣，", raw) == list(STEPS), key)
        parts = re.split(r"[初二三四五終]之氣，", raw)[1:]
        require(parts[2].startswith("天政布"), key)
        for i, part in enumerate(parts):
            cells[s, i] = part
    named = {site for site, value in cells.items() if re.search("溫病|病，?溫|溫厲", value)}
    require(named == {(4,0), (2,0), (1,1), (3,5), (5,5), (0,4)}, named)
    cited = []
    for pair, label in re.findall(r"(?:(..)之歲，)?([初二三四五終])之氣，", rows["WB00B.2"]):
        if pair:
            token = "巳亥" if pair == "己亥" else pair
            s = BRANCHES.index(token[0])
            require(s < 6 and token[1] == BRANCHES[s+6], pair)
        cited.append((s, STEPS.index(label)))
    require(len(cited) == 7 and set(cited) == named | {(3,1)} and
            "厲大至，民善暴死" in cells[3,1] and "厲大至，民善暴死" in rows["WB00B.2"], cited)
    return cells, named, set(cited)


def placements(rows):
    cells, named, cited = fire_sites(rows)
    require("皆君相兩火加臨之候" in rows["WB06D.2"] and "少陽之上，相火主之" in rows["SW66.21"]
            and "子午者，君火司天" in rows["WB06D.2"], "两火")
    require(all(f"{q}之右，{NAMES[(s+1)%6]}治之" in rows["SW68.5"] and
                f"{q}在上，則{NAMES[(s+3)%6]}在下" in rows["SW66.32"]
                for s,q in enumerate(NAMES)), "正位次序")
    require("年雖交得甲子，厥陰猶尚治天，地已遷正，陽明在泉" in rows["SW73.17"], "遗编迟迁")
    choices = [p for p in permutations(range(6)) if p[2] == 0 and p[5] == 3]

    def compatible(sites):
        return [p for p in choices if all((s+p[i])%6 in {0,2} for s,i in sites)]

    literal = {k for k,v in cells.items() if "溫厲" in v}
    require(literal == {(1,1),(5,5)} and len(compatible(literal)) == 12, "仅取温厉")
    direct, extended = compatible(named), compatible(cited)
    expected = tuple((i-2)%6 for i in range(6))
    require(len(choices) == 24 and direct == [(4,1,0,5,2,3),expected] and extended == [expected],
            (direct, extended))
    require([p for p in direct if (p[1]+1)%6 == p[2]] == extended, "改用方位")
    comparisons = {
        "sky": lambda s,i: s in {0,2},
        "earth": lambda s,i: s in {3,5},
        "either": lambda s,i: s in {0,2,3,5},
        "fixed_host": lambda s,i: i in {1,2},
        "reverse": lambda s,i: (s+2-i)%6 in {0,2},
        "forward": lambda s,i: (s+i-2)%6 in {0,2},
    }
    hits = {k:[sum(f(s,i) for s,i in sites) for sites in (named, cited)]
            for k,f in comparisons.items()}
    require(list(hits.values()) == [[2,2],[2,3],[4,5],[1,2],[4,4],[6,7]], hits)
    # 从有司天、在泉锚点的格子读出大火、畏火的位置，分别比较其余同词所在步。
    for word, anchor in [("大火",(0,2)), ("畏火",(5,5))]:
        selected = {k for k,v in cells.items() if word in v}
        require(anchor in selected and
                [p for p in direct if len({(s+p[i])%6 for s,i in selected}) == 1] == extended, word)
    minimal = []
    for size in range(8):
        for trial in combinations(sorted(cited), size):
            if compatible(trial) == extended and not any(m <= set(trial) for m in minimal):
                minimal.append(set(trial))
    require(minimal == [{(0,4),(2,0),(3,1)}, {(0,4),(3,1),(4,0)}], minimal)
    details = [{"source":f"SW71A.{PHASES[s]}", "sky":NAMES[s], "step":i+1,
                "guest":NAMES[(s+expected[i])%6], "explicit":(s,i) in named,
                "cited":(s,i) in cited} for s,i in cells]
    return dict(anchored=len(choices), explicit=len(named), cited=len(cited),
                literal_layout_count=len(compatible(literal)), hits=hits,
                fire_positions=sum(d["guest"] in (NAMES[0],NAMES[2]) for d in details),
                layouts_by_explicit=[list(p) for p in direct], layouts_by_citation=[list(p) for p in extended],
                minimal=[sorted([list(k) for k in m]) for m in minimal]), details


def scales(rows):
    for key, text in (("SW08.19", "五日謂之候，三候謂之氣，六氣謂之時，四時謂之歲"),
                      ("SH03.8", "十五日得一氣，於四時之中，一時有六氣"),
                      ("WB04A.9", "於立春前十五日交大寒節"),
                      ("LS15.3", "二百七十息，氣行十六丈二尺，氣行交通於中一周於身，下水二刻"),
                      ("NJ01.4", "一萬三千五百息，脈行五十度周於身。漏水下百刻"),
                      ("WB00B.5", "上節統言司天之病，此下專言人受病之故"),
                      ("SW31.18", "先夏至日者為病溫，後夏至日者為病暑"),
                      ("WB00B.9", "先夏至日者為病溫；後夏至日者為病暑")):
        require(text in rows[key], key)
    stays = [number(x) for x in re.findall("居..(?:之宮)?(四十[五六])日", rows["LS77.9"])]
    require(stays == [46,46,46,45]*2, stays)
    years = [4*24*15, 24*12175//200, 4*sum(stays)]
    require(years == [1440,1461,1464] and 24*12175%200 == 0, years)
    periods = [next(n for n in range(1,25) if (n*12175*k)%m == 0) for k,m in [(135,2),(1,4),(1,200)]]
    require(periods == [2,4,8], periods)
    # 日法试设只看同年夏至。0 表示当天，不把另一边的明否补进来。
    limits = [sorted({(d>150)-(d<150) for d in range(i*60,(i+1)*60)}) for i in range(6)]
    require(limits == [[-1],[-1],[-1,0,1],[1],[1],[1]], limits)
    return dict(four_year_days=years, steps_to_return=periods, solstice_comparison=limits)


def check(detail=False):
    rows = sources()
    years = table(rows)
    times = clock(rows, years)
    layouts, cells = placements(rows)
    result = dict(years=len(years), clock=times, positions=layouts, scales=scales(rows))
    if detail:
        result.update(calendar={year(n): years[year(n)] for n in range(60)}, cells=cells)
    return result


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--detail", action="store_true")
    print(json.dumps(check(parser.parse_args().detail), ensure_ascii=False))
