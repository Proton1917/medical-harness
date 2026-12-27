"""在同诊观察上比较 32 种读法。--pages 另据张、王、吴三部原页核查给证边界。"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from itertools import combinations, product
from pathlib import Path
import re

from global_closure import accepted
from global_conflicts import legal
from global_ledger import require
from global_named import joined
from global_program import ordered_codes
from global_solver_trials import _audit, _solve
from lookup import read_document
from unified_external_cases import case_readings, records
from unified_reading import build
from unified_reading_cases import (PATIENT, FLOAT, RAPID_NAME, WIND_WARM, WARM, HEAT,
                                   SELF, COLD, SWEAT, PERMIT, BAN, EPIDEMIC, bind, load_cases)
from unified_reading_family import variant
from unified_tongue import source_rows


# 当诊正文可含书名、引句和旧时判断。按实际用法检查，不能只据同字补病名。
COLD_REFERENCES = {
    'F1': ('誤認傷寒少陽經之脅痛', '误认'),
    'F17': ('風溫誤認傷寒發表', '误认'),
    'W24': ('《傷寒大白》云', '书名'),
    'C88': ('仲景《傷寒論》謂', '书名'),
    'C82': ('按太陽中風，系傷寒門中第一關', '门内通说'),
    'C90': ('噦者傷寒門中之大忌也', '门内通说'),
}

YANGMING = {
    'Z26': '陽明熱勝則目赤顴紅',
    'Z63': '正合陽明病頻轉矢氣之條',
    'W6': '濕溫邪在太陰、陽明',
    'W16': '邪聚陽明，腸胃已實',
    'W19': '陽明火旺也',
    'W73': '少陽之邪傳及陽明，胃家將燥實矣',
    'W85': '陽明燥實復聚',
    'W92': '少陰不足，陽明有餘',
    'W95': '此陽明火勢熏蒸',
    'W132': '陽明邪火有餘',
    'W136': '仍擬救少陰，清陽明',
    'W160': '陽明之火方熾',
    'W165': '適當太陰、陽明養胎之候',
    'W174': '陽明邪火極熾',
    'W204': '陽明熱邪充盛',
    'F10': '然非正陽明實證大滿、大痞可比',
    'F13': '自覺飢甚，陽明熱也',
    'C29': '大意通補陽明之陽',
    'C31': '兼護陽明',
}

# 四门外按下列词式另查，保留作者、全书段号与判读。章案另作试验。
WORDS = re.compile("發汗|可汗|宜汗|當汗|汗法|禁汗|忌汗|發其汗")
PASSAGES = {
    ("張", 397): ("喻氏謂上焦之濕宜汗", "转述上焦湿的一般治法，本文在解释白㾦随汗。不同于本次主动发汗许可。"),
    ("張", 3933): ("所以產婦宜微汗，而不宜無汗，宜有汗而不宜多汗。", "文涵志按语，论产妇出汗程度。未判主动汗法。"),
    ("張", 4239): ("太陽病發汗太多，因致痙。", "病因通论和转引，过汗后果不能充当本诊通禁。"),
    ("王", 308): ("無汗者津液虧，徒發其汗無益也。", "徐案，只判单独发汗无益。"),
    ("王", 325): ("初病以苦辛芳淡為正軌，徒為發汗無益。", "仁渊论治，限初病和单用发汗。"),
    ("王", 929): ("發汗利水諸法，效而不愈。", "复诊追述前法。"),
    ("王", 956): ("此屬風水。當發汗。", "王姓患者案有当诊要求。另设当发汗足以许可才作许可肯定。"),
    ("王", 971): ("發汗而利小便，是兩大法門。", "孙案述两法，不据此取当次单一许可。"),
    ("王", 987): ("發汗而利小便，是其大法。", "杜案述一般治法，后已迁延化热。"),
    ("王", 1411): ("《金匱》云：病溢飲者，當發其汗，小青龍湯主之。然脈細陽衰，便難液涸，腎氣久虛，何堪更投發泄耗陰傷陽之劑！", "单姓患者案中，医者引一般治法后反对当下耗阴伤阳之剂，不能把转引当本诊立场，也不能把拒剂扩成一切禁汗。"),
    ("王", 1427): ("當時設遇明眼，用小青龍發汗散水", "方姓患者案，追述上年春季，反事实判断。"),
    ("王", 1573): ("猶云邪未盡達，再欲發汗。大言不慚，豈非癡人說夢耶！", "毕案，作者斥他医再汗提议。若将此读成明确否决，该否决只限此时再行汗法。"),
    ("吳", 193): ("溫熱自汗，脈浮，舌滿白，最忌足三陽表藥發汗。", "壬申年梁案，禁令限足三阳表药。"),
    ("吳", 303): ("章　丙寅年二月十一日　頭痛身熱，脈芤數，口渴，自汗，喉痛，舌苔重濁而尖赤甚，溫病也。勢甚重，法宜辛涼，最忌發汗。", "章案当诊明诊温病兼汗禁，芤数不能推断脉浮与否。"),
    ("吳", 1125): ("先與越婢湯發其汗", "福案追述上年已施药，与卷四水气第33段人名及服药数相近，年龄有别。"),
    ("吳", 1166): ("此病始於上腫，當發其汗", "陈案初五日当诊要求。另设当发汗足以许可才取许可肯定。"),
    ("吳", 1169): ("予明日再來發汗", "同案次日计划，禁汗淋漓仅限制程度。"),
    ("吳", 1170): ("用粥發胃家汗法", "同案初六日实施，不能倒填初五日实际许可。"),
    ("吳", 1438): ("相火用事，病民病溫，防發痘，先宜辛涼達表，切忌發汗。", "嵩女当诊禁汗。“病民病溫”有时气背景，未据此给个人温病诊断。"),
    ("吳", 1689): ("奈已為前醫發汗，麻黃未便再用", "朱案前医已汗，此次限麻黄再用。"),
    ("吳", 1718): ("議腰以上腫當發汗例", "兰女援例拟议。"),
    ("吳", 1750): ("先以越婢湯發汗。", "福案已往实施，与卷三便血9合看，不当两份独立表态。"),
    ("吳", 2466): ("兼用桂枝湯啜稀粥令微汗法。", "治法记载，限制微汗，未独立表述许可。"),
}


def _scope(cover, detail):
    def hits(term):
        return {k for k, text in cover.items() if term in text}

    require(hits("傷寒") == COLD_REFERENCES.keys() and sum(t.count("傷寒") for t in cover.values()) == 6,
            "伤寒所指须重核")
    require(hits("陽明") == YANGMING.keys() and hits("中焦") == {"W38"}, "阳明或中焦有变")
    require(not any(hits(t) for t in ("陽明溫病", "中焦陽明", "表實", "兼風", "脈浮而數")),
            "出现新的分型或脉证依据")
    require({k for k, t in cover.items() if WORDS.search(t)} == {"Z103", "W194"}, "汗法语句有变")
    for k, (quote, role) in COLD_REFERENCES.items():
        require(quote in cover[k], (k, quote))
        if detail:
            print("伤寒", k, role, quote)
    other = {"W38": "濕滯中焦", "C92": "病者畏而不服", "Z40": "並不表汗而汗自出。",
             "Z103": "此正發汗之義也。", "W194": "發汗太過，津液內奪。"}
    for k, quote in [*YANGMING.items(), *other.items()]:
        require(quote in cover[k], (k, quote))
        if detail:
            print(k, quote)
    print("伤寒六见均属误认、书名或通说。阳明19诊，中焦1诊，未见阳明温病原称。")
    print("四门含汗字", len(hits("汗")), "诊。Z103 说明汗法之义，W194 追述过汗，均未据此给当次许可。")


def _pages(pages, visits, detail):
    sections = ({"卷一/風溫": "Z"}, {"卷之一/溫邪門": "W"}, {"卷一/風溫": "F", "卷五/傷寒": "C"})
    cover, old, found = {}, set(), {}
    count = 0
    for author, path, titles in zip("張王吳", pages, sections):
        for i, (title, n, text) in enumerate(source_rows(path), 1):
            if title in titles:
                old.add(text)
                ref = titles[title] + str(n)
                if ref in visits:
                    cover[ref] = text
            elif title.startswith("卷"):
                count += 1
                if WORDS.search(text):
                    found[author, i] = title, n, text
                if author == "吳" and title == "卷一/溫疫" and n in EPIDEMIC:
                    require(text == EPIDEMIC[n], ("温疫原句改变", n))
    require(cover.keys() == visits.keys(), "四门未逐诊对应")
    _scope(cover, detail)
    require(count == 8712 and found.keys() == PASSAGES.keys() and
            len({text for _, _, text in found.values()} - old) == len(found), "探索性检索有变")
    for key, (title, n, text) in found.items():
        quote, reason = PASSAGES[key]
        require(quote in text, (key, quote))
        if detail:
            print(*key, title, n, quote, reason)
    print("四门外探索", count, "段，按", WORDS.pattern, "检出", len(found), "段。未并入预定留出。")


def _samples(reading, pages, detail):
    if pages is not None:
        require(len(pages) == 3, "原页须依次给张、王、吴三书")
        pages = tuple(map(Path, pages))
    visits, panels = bind(load_cases(), pages)
    if pages:
        _pages(pages, visits, detail)
    here = panels["按本诊"]
    panels["於案本诊"] = {"於176": {PATIENT, FLOAT}}
    panels["梁案探索"] = {"梁129": {PATIENT, FLOAT, SELF, HEAT}, "梁131": {PATIENT, FLOAT, SELF, WARM}}
    panels["另读"] = {"於176加温病": {PATIENT, FLOAT, WARM}, "W95咽干": here["W95"] | {36411},
                      "F47分读": here["F47"] | {26891, 33716}, "F1分读": here["F1"] | {26891, 33716}}
    # 五书48段仅取脉浮、浮数、浮紧原称及作者当诊禁令。J92 的两个段号不合并。
    obs = records()
    require(case_readings(obs)["P"] == {"S4", "S63"}, "许氏禁汗原称有变")
    flags = {"A": FLOAT, "B": RAPID_NAME, "C": 33806, "P": BAN}
    pulse = {(k if k != "J92" else f"{k}/{n}"): {PATIENT} | {x for key, x in flags.items() if key in mark}
             for k, n, _, mark in obs}
    # D25 的“寸關浮緊而數”没有给整部脉的浮紧原称。J15 合述三人，只保留段内共用原称。
    pulse["D25"].discard(33806)
    require(len(pulse) == len(obs) == 48 and {k for k, r in pulse.items() if BAN in r} == {"S4", "S63"},
            "脉语分组或医者立场改变")
    panels["另书脉语"] = pulse
    panels["章案探索"] = {"章239仅给温病自汗": {PATIENT, WARM, SELF},
                          "章239再给明禁": {PATIENT, WARM, SELF, BAN}}
    panels["脉语另读"] = {"S4拆同位浮数": pulse["S4"] | {26891, 33716},
                          "S63兼称入脉浮": pulse["S63"] | {FLOAT}, "J4另采曹评太阴": pulse["J4"] | {38066}}
    panels["逻辑对照"] = {"吴氏伤寒": {PATIENT, 48724}, "兼风自汗": {PATIENT, 48724, SELF, 63806},
                          "阳明温病": {PATIENT, 53140}, "脉浮加三限": {PATIENT, FLOAT, COLD, -SWEAT, reading["excess"]}}
    return {name: {k: frozenset(row) for k, row in cases.items()} for name, cases in panels.items()}


def _partial(panel):
    # 只从同一诊删证，受诊者不撤。不把不同段的事实并入一列。
    return {frozenset((PATIENT, *keep)) for row in set(panel.values())
            for n in range(len(row)) for keep in combinations(sorted(row - {PATIENT}), n)}


def _solve_all(g, reading, whole, domain):
    fixed, shared = reading["fixed"], reading["shared"]
    atoms = reading["table"]["program"]["atoms"]
    require(len(fixed) == 34 and len(reading["slots"]) == 9 and atoms[33806] == ["observed", "浮紧"]
            and atoms[38066] == ["class", "SH", "太阴"], "共同背景或脉名有变")
    questions = PERMIT, reading["indication"], reading["general"]
    values = {"".join(map(str, bits)): {x if b else -x for x, b in zip(questions, bits)}
              for bits in product((0, 1), repeat=3)}
    index = {}

    def column(row):
        key = ordered_codes(row | fixed)
        return index.setdefault(key, len(index))

    base = {row: column(row) for row in sorted(whole | domain, key=sorted)}
    tests = {row: {s: column(row | extra) for s, extra in values.items()} for row in base if row in whole}
    inputs = list(index)
    require(all(legal(atoms, set(r)) for r in inputs), "输入含正反或未对齐项")
    print(f"三位依次为本诊最终许可、仲景可汗指征、吴氏一般建议 {questions}。1 试给肯定，0 试给明否。")
    print(f"每种读法合批 {len(inputs)} 列。共 {len(base)} 种给证，其中 {len(tests)} 种各加试八个联合答案。")
    possible, answers, failed = {}, {}, 0
    for mask in range(32):
        p = variant(g, reading, mask)
        active = list(accepted(p["laws"], "joint"))
        plan = _solve(p, active, inputs)
        _audit(p, active, dict(plan, inputs=inputs))
        models = plan["model"]
        require(all(not m or (legal(atoms, set(m)) and {a for a in m if abs(a) in shared} == fixed)
                    for m in models), ("共同量改变", mask))
        failed += len(plan["bad"])
        possible[mask] = {row for row, i in base.items() if models[i]}
        answers[mask] = {row: tuple(s for s, i in trial.items() if models[i]) for row, trial in tests.items()}
        require(all(bool(v) == (row in possible[mask]) for row, v in answers[mask].items()),
                ("三位正反试验与基础可补性不符", mask))
    print("共核", 32*len(inputs), "计算列，其中无解", failed, "列，包含假设与正反试验。")
    return possible, answers


def _classes(panel, possible, answers, detail):
    by_model, by_answer = defaultdict(list), defaultdict(list)
    for m in possible:
        by_model[tuple(k for k, row in panel.items() if row not in possible[m])].append(m)
        by_answer[tuple(answers[m][row] for row in panel.values())].append(m)
    print(f"{len(panel)} 列，按各列可补性分 {len(by_model)} 类，按三位答集分 {len(by_answer)} 类，"
          f"全部可补 {len(by_model.get((), ()))} 种读法。")
    if detail:
        for misses, masks in by_model.items():
            print("  无解记录", misses, "读法", masks)
        for vector, masks in by_answer.items():
            print("  读法", masks, "逐答集条数", dict(Counter(vector)))
    return dict(by_model), dict(by_answer)


def _retest(source, possible):
    """同一诊反复撤证再加回。读法先固定，读码时也知道采用哪一种。"""
    require(source == {PATIENT, FLOAT, WIND_WARM}, "F51 不是所列两项同诊资料")
    cases = (frozenset({PATIENT}), frozenset({PATIENT, FLOAT}), frozenset({PATIENT, WIND_WARM}),
             frozenset(source))
    # 加回已给项不改变该项的身份。每张表在四个给证上的有解性均由原求解器取得。
    responses = {}
    for m, feasible in possible.items():
        allowed = {i for i, row in enumerate(cases) if row in feasible}
        require(allowed == ({0,1,2,3} if m & 3 else {0,1,2}), ("赵案删证", m, allowed))
        actual = tuple(frozenset(j for j, q in enumerate(cases) if (row | q) in feasible)
                       for row in cases)
        require(all(bool(actual[i]) == (i in allowed) for i in range(4)), "无解与空续答不同")
        responses[m] = actual
    variants = Counter(responses.values())
    require(len(variants)==2 and sorted(variants.values())==[8,24], "续答表的读法数改变")
    for r, count in variants.items():
        print("F51 读法数",count,"依次为空、脉浮、风温、两项的可加回集合",list(map(sorted,r)))

    def partitions(k):
        if len(k)==4:
            yield k
            return
        for cls in range(max(k, default=-1)+2):
            yield from partitions(k + (cls,))

    def valid(code, screen):
        return all(a == b or code[i] != code[j] or screen and (not a or not b)
                   for r in variants for (i,a),(j,b) in combinations(enumerate(r), 2))

    data = list(partitions(()))
    after = [k for k in data if valid(k,True)]
    direct = [k for k in data if valid(k,False)]
    require(len(data)==15 and after==[(0,1,2,j) for j in range(4)]
            and direct==[(0,1,2,3)], "赵案续答的分类边界改变")
    print("F51 四种删证，全部划分",len(data),"先判有解最少三类且有三种划分，连可补性一起恢复恰须四类。")


def observation_classes(g, reading, *, detail=False, pages=None):
    """每个读法只求解一批。复用同值输入，不改变逐诊的证据身份。"""
    panels = _samples(reading, pages, detail)
    whole = set().union(*(p.values() for p in panels.values()))
    scopes = (("按本诊",), ("按本诊", "於案本诊", "梁案探索"),
              ("按本诊", "旧摘录", "另续F17", "於案本诊", "梁案探索", "另读"))
    domains = [set().union(*(_partial(panels[name]) for name in group)) for group in scopes]
    possible, answers = _solve_all(g, reading, whole, domains[-1])
    _retest(panels["按本诊"]["F51"],possible)
    print("同诊可补性只查是否有解。三位答集是模型容许的联合取值，不能充当医案中的实测答案。")
    print("四门不补医者立场。另书48段属47个书面案组，J15合写三人，D25限寸关，S4、S63按当诊禁令读。")
    print("章案两列分指同诊给禁令之前、之后的试算。另读与逻辑对照均不计为独立医案。")
    classes = {}
    for name, panel in panels.items():
        print(name, end=" ")
        classes[name] = _classes(panel, possible, answers, detail)
    core = {m for m in possible if m & 3}
    # 每诊可以有自己的病情与答案，但整批只能选一次读法。
    live = set(possible)
    for name in ("按本诊", "於案本诊", "另书脉语", "梁案探索", "章案探索"):
        live.intersection_update(classes[name][0].get((), ()))
        if name in ("另书脉语", "章案探索"):
            require(live == core, ("共同容纳范围改变", name))
            print("四门、於案与另书同用一组开关" if name == "另书脉语" else "再纳梁案与章案探索",
                  "仍可补的读法", sorted(live))
    for name in ("按本诊", "另书脉语"):
        require(len(classes[name][1]) == 3, ("三位答集划分改变", name))
    for group, domain in zip(scopes, domains):
        counts = {r: {m for m in possible if r in possible[m]} for r in domain}
        splits = {r for r, ms in counts.items() if len(ms) != 32}
        require(all(counts[r] == core for r in splits) and panels["按本诊"]["F51"] in splits,
                ("不能由开关1或2刻画", group))
        print("、".join(group), "同诊含删项", len(domain), "种，能区分两类", len(splits),
              "种，有解", sum(map(len, counts.values())), "无解", 32*len(domain)-sum(map(len, counts.values())))
    print("F51 一诊足以区分开关1、2均关与至少一项开启。其余同诊给证及删项按可补性不能细分。")
    for r in sorted(splits, key=sorted):
        if not any(s < r for s in splits):
            print("极小给证", sorted(r), [(name, k) for name in scopes[-1]
                                       for k, row in panels[name].items() if r <= row])
    for name in ("按本诊", "另书脉语", "章案探索"):
        for k, row in panels[name].items():
            if k in ("F51", "C121", "S4", "S63") or name == "章案探索":
                groups = defaultdict(list)
                for m in answers:
                    groups[answers[m][row]].append(m)
                print(k, "给定", sorted(row), "三位答集及读法", dict(groups))
    return classes


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--detail", action="store_true", help="列出各组读法、分歧及原页短引")
    parser.add_argument("--pages", nargs=3, type=Path, metavar=("ZHANG_HTML", "WANG_HTML", "WU_HTML"))
    args = parser.parse_args()
    original = joined(read_document()["global"])
    observation_classes(original, build(original), detail=args.detail, pages=args.pages)
