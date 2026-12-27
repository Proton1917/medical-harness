"""四门医案逐诊试验。默认复算已核引句，--pages 可另对三部中医笈成原页核查。"""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
from typing import NamedTuple

from global_closure import consequences
from global_ledger import require
from global_named import joined
from global_program import ordered_codes
from global_replay import emit, invoke
from global_solver_options import _options, _structure
from global_solver_trials import _audit, _solve
from lookup import read_document
from unified_cases import check_lean, check_page, load_cases
from unified_reading import build
from unified_reading_models import _options_input
from unified_tongue import source_rows


EXCERPTS = {"F1": "風溫，脈浮數", "F33": "風溫自汗", "F38": "風溫發疹", "F51": "脈浮，風溫"}
SPONTANEOUS = {"Z2": "自汗渴飲", "F33": "風溫自汗"}
PATIENT, FLOAT, RAPID_NAME, WIND_WARM = 2503, 3289, 33816, 49490
SWEAT, SELF, COLD = 721, 35505, 33836
SITE, BAN, PERMIT, FORMULA = 35952, 33957, 34667, 35713
WARM, HEAT = 48727, 49219  # 吴氏温病、温热


class Note(NamedTuple):
    words: str  # 同诊不相连的短引以 / 分开。
    wind: str
    pulse: str
    scope: str


# 只认逐诊表中的正文。下列“浮”也收明否、限定部位和与脉无关者，便于查漏。
# 张、王所记风温均保留原书解释，不能只凭字同就接到吴氏风温。
NOTES = {
    "Z2": Note("風溫八日/脈數浮弦", "张", "兼称", "本诊。未按浮而数分读"),
    "Z6": Note("舌苔浮糙", "", "非脉", "舌苔"),
    "Z8": Note("濁隨氣火上浮", "", "非脉", "气火"),
    "Z18": Note("但風脈必浮，今脈不以浮應/風在表則浮，今風入腸胃，病既入里，則脈不以浮應矣",
                "", "明否", "引一般风脉说，本诊两次明言不以浮应"),
    "Z32": Note("病之初起，原屬風溫夾濕", "张", "", "追述起病"),
    "Z38": Note("風溫之邪化火劫津", "张", "", "述化火经过"),
    "Z55": Note("風溫襲於肺胃，症方七日", "张", "", "本诊"),
    "Z70": Note("風溫襲於肺胃，不能外達，三日正熾", "张", "", "本诊"),
    "Z76": Note("風溫夾濕化熱，由大腸還於肺胃", "张", "", "述化热与转归"),
    "Z78": Note("面色浮紅", "", "非脉", "面色"),
    "Z80": Note("風溫兩候，風化為火/火風漸平", "张", "", "追述化火后转轻"),
    "Z82": Note("風溫襲於外，肝火熾於內", "张", "", "本诊"),
    "Z86": Note("此風溫挾濕，鬱蒸肺胃", "张", "", "本诊兼湿"),
    "Z92": Note("病屬風溫，方在五日", "张", "", "本诊"),
    "Z101": Note("風溫大勢已解", "张", "", "大势已解"),
    "Z103": Note("壯熱無汗/脈數右部浮大", "", "分部", "本诊右部浮大，不把数补到同位"),
    "Z108": Note("風溫之後", "张", "", "病后"),
    "Z112": Note("風溫襲於肺胃，咳嗽壯熱神煩", "张", "", "本诊兼燥"),
    "Z115": Note("此風溫襲肺，化熱內灼", "张", "", "述化热"),
    "Z128": Note("風溫之邪，乘勢而發/症屬風溫挾痰", "张", "", "前述病起，后判本诊，计一诊"),
    "Z142": Note("刻下脈數，氣口雖屬帶浮", "", "分部", "本诊气口带浮"),
    "W1": Note("勞力更感風溫，而發時證，及今八日", "王", "", "述发病诱因"),
    "W95": Note("頻轉屎氣，咽喉乾燥，燥則語不出聲", "", "", "本诊咽候另试〔83〕"),
    "W110": Note("感受時令風溫，初起背微惡寒", "王", "", "追述初起"),
    "W160": Note("氣火盡浮於上", "", "非脉", "气火"),
    "F1": Note("初六日　風溫，脈浮數/誤認傷寒少陽經之脅痛", "当诊", "兼称", "浮数原称，他医所认伤寒不采"),
    "F4": Note("初七日　風溫誤汗，昨用芳香逐穢，雖見小效，究未能解。今日脈沉數",
               "当诊", "", "同案次日仍未解。误汗属既往，不沿用首诊浮数"),
    "F7": Note("初八日　大勢已解，余焰尚存，今日脈浮", "", "原称", "只取今日脉，不续给风温"),
    "F13": Note("初十日　昨服增液，黑糞已下/口渴，面赤，脈浮", "", "原称", "今日脉与昨服分开"),
    "F17": Note("風溫誤認傷寒發表/陽有汗，陰無汗，大便稀水不爽，現在脈浮",
                "另试", "原称", "现在脉浮。风温可追述误治前，阴阳分记，不给全身汗有无"),
    "F28": Note("溫病已解", "", "", "后诊已解，不倒填 F17"),
    "F33": Note("風溫自汗", "当诊", "", "本诊自汗不作实施汗法"),
    "F38": Note("風溫發疹，初起肢厥", "当诊", "", "本诊发疹，肢厥属初起"),
    "F44": Note("風溫，咳嗽黏痰/此風溫而誤以治風寒之辛溫法治之也", "当诊", "", "同诊两称，共计一次"),
    "F47": Note("趙　二十六歲　乙酉年四月初四日　六脈浮弦而數，弦則為風，浮為在表，數則為熱/本有溫病之明文",
                "", "兼称", "本句明拆特征，另试同位浮、数。引时气通说不补本诊风温"),
    "F51": Note("趙　四十二歲　丙戌年正月初九日　脈浮，風溫，咽痛", "当诊", "原称",
                "与 F47 分案。脈浮后逗号属今版，咽痛不代咽喉干燥"),
    "C51": Note("因而復中，脈緊無汗，用麻黃湯法", "", "", "复中后紧、无汗，未记浮，不倒推许可"),
    "C108": Note("十一月十二日　內熱外寒/惡寒，脈浮", "", "原称", "本诊内热外寒不补仲景伤寒"),
    "C111": Note("十四日　肺脈獨浮", "", "分部", "本诊限肺脉"),
    "C113": Note("十七日　脈浮，喉啞", "", "原称", "本诊喉哑不代咽喉干燥"),
    "C115": Note("二十三日　脈浮，喉啞/內飲招外風為病", "", "原称", "本诊外风不补吴氏风温"),
    "C121": Note("趙　十三歲　十一月二十九日　頭痛，脈浮，弦不甚緊，無汗，與杏蘇法",
                 "", "原称", "脉浮无汗同诊。门名不补伤寒，在表不补表实"),
}


# 留出检索只认同段的下列原字。另查梁案在见到全文之后，不能加入留出计数。
PULSE_WORDS = ("脈浮，", "脈浮。")
OTHER_WORDS = ("風溫", "溫病", "咽喉乾燥", "傷寒")
EPIDEMIC = {
    122: "梁　六十二歲　丙辰年六月二十三日　脈數急，身熱頭痛，思涼飲，暑傷手太陰，切忌誤認傷寒而用羌防柴葛。",
    129: "梁　二十二歲　壬申年六月初四日　溫熱自汗，脈浮，舌滿白，最忌足三陽表藥發汗。用辛涼法。",
    131: "初六日　溫病脈浮自汗，喘喝，舌苔白厚，思涼飲，用辛涼重劑。",
    173: "於　溫病誤表，面赤神昏譫語，肢掣肉瞤。先用牛黃丸清包絡之邪。",
    176: "十三日　今日脈浮，鼻息太粗，粗甚則為喘矣。溫病大忌喘促，恐化源絕也。再手指與臂，時時掣動，瘛瘲之象也。勉與玉女煎法。",
    184: "十七日　溫病誤治日久，上焦之熱未淨，下焦之液已虧，用清上實下法。",
}


def holdout(pages):
    """独立于四门诊次表。分母为各卷原段，包含方文。段号与全书序号同时保留。"""
    books = (("张", {"卷一/風溫"}), ("王", {"卷之一/溫邪門"}), ("吴", {"卷一/風溫", "卷五/傷寒"}))
    previous, held, episode = set(), [], {}
    print("四门外另查同段原字", *PULSE_WORDS, "并见下列任一项", *OTHER_WORDS)
    for (author, omit), page in zip(books, pages):
        source = source_rows(page)
        part = []
        for n, (title, number, text) in enumerate(source, 1):
            if title in omit:
                previous.add(text)
            elif title.startswith("卷"):
                held.append((author, title, number, n, text))
                part.append(text)
                if author == "吴" and title == "卷一/溫疫":
                    episode[number] = text
        print(author, "全书、留出正文、同文合计一次", len(source), len(part), len(set(part)),
              "逐词段数", [sum(word in t for t in part) for word in (*PULSE_WORDS, *OTHER_WORDS)],
              "后四词合计", sum(any(w in t for w in OTHER_WORDS) for t in part))
    seen = set(previous)
    matches = []
    for author, title, number, n, text in held:
        if text in seen:
            continue
        seen.add(text)
        if any(w in text for w in PULSE_WORDS) and any(w in text for w in OTHER_WORDS):
            matches.append((author, title, number))
            print("同段初筛", author, title, "门内", number, "全书", n, text)
    print("三书留出正文、去同文、再去旧四门同文", len(held), len({r[-1] for r in held}),
          len(seen - previous), "同段初筛", len(matches))
    require(matches == [("吴", "卷一/溫疫", 176)] and
            all(episode.get(n) == text for n, text in EPIDEMIC.items()), "留出原段有变，须重新判读")
    print("於案十三日仅明记本诊脉浮。“溫病大忌喘促”是通说，同段确证两项者为零。")
    print("前后诊仅供定位，不移入十三日。", EPIDEMIC[173], EPIDEMIC[184])
    print("以下两诊仅供探索，不计预定留出。丙辰梁案另列，误认之戒不能当伤寒诊断。", EPIDEMIC[122])
    print("壬申梁案初四", EPIDEMIC[129], "温热不在四词内。仅禁足三阳表药的原句不作通禁输入。")
    print("同案初六", EPIDEMIC[131], "脈浮后未断句，另试分读脉浮、自汗。两诊各用本段病名。")
    return {
        "留出於案十三日": frozenset((PATIENT, FLOAT)),
        "另假设十三日也诊为温病": frozenset((PATIENT, FLOAT, WARM)),
        "探索梁案初四": frozenset((PATIENT, FLOAT, SELF, HEAT)),
        "探索梁案初六": frozenset((PATIENT, FLOAT, SELF, WARM)),
        "撤病名仅留脉浮与自汗": frozenset((PATIENT, FLOAT, SELF)),
    }


def check_pages(pages, cases, terms, visits):
    original = {}
    for book, page in zip("ZWFC", (*pages, pages[-1])):
        records = check_page(book, page, cases, terms)
        refs = [k for k in visits if k[0] == book]
        require(len(records) == len(refs), ("正文诊数不符", book))
        original.update(zip(refs, records))
    for k, note in NOTES.items():
        start = 0
        for excerpt in note.words.split("/"):
            pos = original[k].find(excerpt, start)
            require(pos >= 0, ("原句或顺序不符", k, excerpt))
            start = pos + len(excerpt)
    for word in ("風溫", "浮", "咽喉乾燥"):
        for k, text in original.items():
            saved = NOTES[k].words.count(word) if k in NOTES else 0
            require(text.count(word) == saved, ("存在未核语句", k, word))
    for word, entries in (("自汗", SPONTANEOUS), ("表實", ()), ("兼風", ())):
        require({k for k, text in original.items() if word in text} == set(entries), ("须重核", word))
    require('丙戌年正月初九日　脈浮<span data-rev="今版">，</span>風溫' in pages[-1].read_text(encoding="utf-8"),
            "F51 的今版句读标记有变")
    print("三书四门正文已核对，风温、浮逐诊逐字计数及 F51 今版逗号一致。")


def bind(cases, pages=None):
    terms = check_lean(cases)
    floating = terms["floating"]
    visits = {v.ref: (key, v) for key, (_, vs) in cases.items() for v in vs}
    require(len(cases) == 72 and len(visits) == sum(len(vs) for _, vs in cases.values()) == 216,
            "复诊表的案数、段号或诊次改变")
    require(NOTES.keys() <= visits.keys() and floating == {k for k, n in NOTES.items() if n.pulse == "原称"},
            "原脉名、诊号或分部有变")
    if pages:
        check_pages(pages, cases, terms, visits)
    for word, selected in (("風溫", EXCERPTS), ("自汗", SPONTANEOUS)):
        found = [(ref, q) for ref, (_, v) in visits.items() for q in v.quotes if word in q]
        require(sorted(found) == sorted(selected.items()), ("须逐案重核当诊短引", word, found))
    rows = {}
    for ref, (_, v) in visits.items():
        facts = {PATIENT}
        if ref in floating:
            facts.add(FLOAT)
        if ref == "F1":
            facts.add(RAPID_NAME)  # “脈浮數”不自动拆成同位浮、数，更不补单称。
        if ref in EXCERPTS:
            facts.add(WIND_WARM)
        if ref in SPONTANEOUS:
            facts.add(SELF)
        # 两征表“有汗”含局部汗、战汗等，不一概转作自汗或主动汗法。
        if v.signs[1] == "-":
            facts.add(-SWEAT)
        rows[ref] = facts
    require({k for k, v in rows.items() if {FLOAT, -SWEAT} <= v} == {"C121"} and
            rows["F51"] == {PATIENT, FLOAT, WIND_WARM}, "脉浮与本诊其他所见未对齐")
    # 读法只影响同一诊上的输入。封存不同口径，不能用某一口径的冲突决定另一个口径。
    brief = {k: frozenset(row) for k, row in rows.items()}
    current = {k: row | {WIND_WARM} if k in NOTES and NOTES[k].wind == "当诊" else row
               for k, row in brief.items()}
    continued = dict(current, F17=current["F17"] | {WIND_WARM})
    require(all({SWEAT, -SWEAT}.isdisjoint(view["F17"]) for view in (brief, current, continued)),
            "阴阳分记的汗象不能作全身肯否")
    return visits, {"旧摘录": brief, "按本诊": current, "另续F17": continued}


def check_table(g, reading, views, candidate, lean, outside):
    program = g["program"]
    active = g["profiles"]["joint"]["active"]
    laws = program["laws"]
    for key, label in ((PATIENT, ["scope", "patient"]), (FLOAT, ["observed", "floating_pulse"]),
                       (RAPID_NAME, ["observed", "浮数"]), (WIND_WARM, ["class", "WB", "风温"]),
                       (SWEAT, ["observed", "perspiration"]), (SELF, ["observed", "自汗"]),
                       (COLD, ["class", "SH", "伤寒"]), (36411, ["observed", "咽喉干燥"]),
                       (26891, ["pulse_feature", "examined", "floating"]),
                       (33716, ["pulse_feature", "examined", "rapid"])):
        require(program["atoms"][key] == label, ("医案读数错位", key, label))
    # 同一份风温有两条禁汗依据。撤去其中一条推导不表示另一条也撤去。
    for j, key, body, head in ((35792, "WB01A.3@1", [WIND_WARM], 48727),
                               (36068, "WB01A.20@1", [48727], BAN),
                               (46415, "WB06C.6@10", [WIND_WARM], BAN)):
        require(j in active and laws[j][:2] == [body, head] and laws[j][3].get(key, 0) & 4,
                ("风温禁汗路径改变", j, key))
    if outside:
        require(program["atoms"][HEAT] == ["class", "WB", "温热"] and
                program["atoms"][WARM] == ["class", "WB", "温病"], "温热、温病分书归属有变")
        for j, key, head in ((35793, "WB01A.3@2", WARM), (44724, "WB04A.3@23", BAN)):
            require(j in active and laws[j][:2] == [[HEAT], head] and laws[j][3].get(key, 0) & 4,
                    ("温热的原表依据变化", j, key))
        require(53413 in active and laws[53413][:2] == [[SELF], SWEAT], "自汗到汗出的方向有变")

    fixed, shared = reading["fixed"], reading["shared"]
    tests = {}

    def add(facts):
        col = ordered_codes(fixed | facts)
        return tests.setdefault(col, len(tests))

    # 仅对完全相同的输入复用见证。计数和出处仍逐诊展开。
    rows = views["按本诊"]
    separate = {
        "F47 依本句分出同次浮、数": rows["F47"] | {26891, 33716},
        "F1 另假设浮数可拆": rows["F1"] | {26891, 33716},
        "W95 另按咽喉干燥接〔83〕": rows["W95"] | {36411},
    }
    base = {row: add(row) for view in views.values() for row in view.values()}
    observed = len(tests)
    base.update({row: add(row) for row in separate.values()})
    base.update({row: add(row) for row in outside.values()})
    targets = {"禁汗": BAN, "最终许可": PERMIT, "病在表": SITE, "宜麻黄汤": FORMULA}
    extra = {}
    if candidate:
        targets.update(可汗指征=reading["indication"], 吴氏一般建议=reading["general"])
        for xs in ({COLD}, {reading["excess"]}, {COLD, reading["excess"]}):
            extra[tuple(sorted(xs))] = add(rows["C121"] | xs)
        sweat = [add(rows["F51"] | {s}) for s in (SWEAT, -SWEAT)]
    else:
        removed = {a: add(rows["F51"] - {a}) for a in rows["F51"]}
    sides = {(row, label): (add(row | {q}), add(row | {-q}))
             for row in base for label, q in targets.items()}
    inputs = list(tests)
    plan = _solve(program, active, inputs)
    _audit(program, active, dict(plan, inputs=inputs))
    models = plan["model"]
    require(all(not m or {x for x in m if abs(x) in shared} == fixed for m in models),
            "同人检查改变了共同量")
    live, hits, _ = consequences(laws, active, inputs)
    print("合读" if candidate else "原表", len(active), "律")
    for title, view in views.items():
        require(all(inputs[base[row]] == ordered_codes(fixed | row) for row in view.values()),
                ("复用时改变了单诊观察", title))
        failed = [k for k, row in view.items() if not models[base[row]]]
        expected = [k for k, row in view.items() if {FLOAT, WIND_WARM} <= row]
        require(failed == ([] if candidate else expected), ("医案冲突变化", title, failed))
        bans = [k for k, row in view.items() if base[row] in live[BAN]]
        print(title, "有解", len(view)-len(failed), "/", len(view), "无解", failed,
              "禁汗前件齐备", len(bans), *bans)
    print("按本诊逐律核对，前件齐备仍须另查整列是否有解。")
    for j in (25167, 25168, 25169, 25170, 25171, 35792, 36068, 46415, 37041, 44723, 46450):
        refs = [k for k, row in rows.items() if base[row] in hits[j]]
        print("前件齐备", j, *laws[j][3], len(refs), *refs)
    result = {}
    for k, i in base.items():
        status = {}
        for label, q in targets.items():
            yes, no = sides[k, label]
            if not models[i]:
                status[label] = "基础矛盾"
                continue
            require(models[yes] or models[no], ("两侧均无见证", k, label))
            if not models[no]:
                require(i in live[q], ("不能由排除明否断言必然", k, label))
                status[label] = "必然"
            else:
                status[label] = "两可" if models[yes] else "排除"
        result[k] = status
    if not candidate:
        conflict, = (e for e in plan["bad"] if e["input"] == base[rows["F51"]])
        require(["denial", 53688] in conflict["reason"] and all(models[i] for i in removed.values()),
                "F51 反证或逐撤见证失败")
        print("F51 原表反证", conflict["derivation"], "触犯互斥律", 53688,
              "逐撤皆有解", sorted(removed))
    else:
        require(all(models[i] for i in sweat) and result[rows["F51"]]["禁汗"] == "必然" and
                result[rows["F51"]]["最终许可"] == "排除", "F51 的汗象或禁许失真")
        require(result[rows["C121"]]["禁汗"] == result[rows["C121"]]["最终许可"] == "两可",
                "未记伤寒、表实不能补作当诊许可或禁令")
        print("F51 汗有、汗无均有解。禁令与最终许可分别试给，不把两者同时补入。")
        for k in ("F51", "C121"):
            for label in ("禁汗", "最终许可"):
                yes, no = sides[rows[k], label]
                print(k, label, targets[label], "肯定、明否",
                      *("有解" if models[i] else "无解" for i in (yes, no)))
        for xs, i in extra.items():
            require(models[i], ("C121 补证无解", xs))
            applied = [j for j in (25168, 25169) if i in hits[j]]
            require(applied == ([25168, 25169] if len(xs) == 2 else []), ("补证条件改变", xs))
            print("C121 另作假设补入", *("仲景伤寒" if x == COLD else "表实" for x in xs),
                  "触发" if applied else "未触发两支", *applied)
    print("以下另试，不计入以上分母。")
    for name, facts in separate.items():
        i = base[facts]
        print(name, "触发", [j for j in (25170, 25543, 36068, 46415) if i in hits[j]],
              "有解" if models[i] else "无解")
    if outside:
        print("四门外独立同诊试验。35793 由温热入温病，36068 禁汗，44724 另由温热禁汗。")
        failures = {e["input"]: e for e in plan["bad"]}
        for name, facts in outside.items():
            i = base[facts]
            if SELF in facts:
                require(i in hits[53413] and i in live[SWEAT] and i not in live[-SWEAT],
                        ("漏记或反用自汗", name))
            if HEAT in facts:
                require(all(i in hits[j] for j in (35793, 36068, 44724)), "梁案温热依据未生效")
            fired = [j for j in (53413, 25167, 25168, 35793, 36068, 44724) if i in hits[j]]
            print(name, "给定", sorted(facts), "触发", fired)
            if i in failures:
                print("  反证", failures[i]["derivation"], "相斥", failures[i]["reason"])
            else:
                print(" ", "，".join(label + status for label, status in result[facts].items()))
    print("三种取证口径共", observed, "种不同输入。另加假设、逐撤及正反试验后",
          len(inputs), "列，含", len(plan["bad"]), "列反证。", flush=True)
    if lean:
        # 每张表一次。旧例、当诊、续读与各自的正反试验一并回放，不丢弃失败列。
        table = dict(program, inputs=inputs)
        run = dict(plan, inputs=inputs, active=active)
        data = emit([(table, run, None)])
        print(invoke(["-j1", "--run", "Replay.lean"], data, 1), flush=True)
        options, _, blocks = _options(table, "joint", active, None)
        domain, _ = _structure(table, active, options, blocks)
        triggers = {o["trigger"] for o in options.values()}
        chosen = [i for i, m in enumerate(models) if not triggers.isdisjoint(m)]
        payload = _options_input(table, run, options, domain, chosen)
        print(invoke(["-j1", "--run", "ReplayOptions.lean"], payload, 1), flush=True)
        for i in chosen:
            print("触发真析取的计算列", i, "扣除固定量", sorted(set(inputs[i]) - fixed),
                  "所据", *[o["source"] for o in options.values() if o["trigger"] in models[i]])
    return result


def replay(g, reading, detail=False, pages=None, lean=False):
    cases = load_cases()
    visits, views = bind(cases, pages)
    rows = views["按本诊"]
    counts = Counter(v.signs[1] for _, v in visits.values())
    print(len(cases), "案", len(visits), "诊，汗有、无、未定", *(counts[s] for s in "+-."))
    print("Z 张聿青风温，W 王旭高温邪门，F 吴鞠通风温，C 吴鞠通伤寒。段号逐门计，案号保留书面分组。")
    print("同一诊才合取观察。只复用给定值完全相同的计算列，分别保留案号和诊次，不合并病人。")
    for book in "ZWFC":
        selected = [k for k in visits if k[0] == book]
        print(book, "案、诊", len({visits[k][0] for k in selected}), len(selected))
    for word in ("風溫", "浮"):
        found = [k for k, n in NOTES.items() if word in n.words]
        print(word, "案组、诊、字词次数", len({visits[k][0] for k in found}), len(found),
              sum(NOTES[k].words.count(word) for k in found),
              "逐门诊次", {b: sum(k[0] == b for k in found) for b in "ZWFC"})
    for kind in ("原称", "兼称", "分部", "明否", "非脉"):
        found = [k for k, n in NOTES.items() if n.pulse == kind]
        print("浮字归属", kind, len(found), *found)
    print("张、王所记风温不直接换作吴氏风温。旧摘录、按本诊、另续 F17 分开重算。")
    print("只取受诊者、脉浮原称、浮数原称、明记无汗、自汗及各口径下的吴氏风温。")
    for atom, name in ((PATIENT, "受诊者"), (FLOAT, "脉浮原称"), (RAPID_NAME, "浮数原称"),
                       (-SWEAT, "无汗"), (SELF, "自汗"), (WIND_WARM, "吴氏当诊风温")):
        refs = [k for k, row in rows.items() if atom in row]
        print(name, atom, len(refs), *(refs if atom != PATIENT else []))
    print("脉浮原称按 CaseSeries.floating 的逐诊段号取证。其余未记的条件不作明否。")
    print("两征依次为身热、汗出，+ 有，- 无，. 未定。四门共用", len(reading["fixed"]), "项固定量。")
    outside = holdout(pages) if pages else {}
    old = check_table(g, reading, views, False, lean, outside)
    new = check_table(reading["table"], reading, views, True, lean, outside)
    for k, (case, v) in visits.items():
        if detail or k in ("F4", "F17", "F44", "F47", "F51", "C121"):
            n = NOTES.get(k)
            print(case, k, n.words if n else "／".join(v.quotes), "热汗", v.signs, "给定", sorted(rows[k]))
            if n:
                print(" ", n.wind, n.pulse, n.scope)
            for title, status in (("原表", old[rows[k]]), ("合读", new[rows[k]])):
                print(" ", title, "基础矛盾" if status["禁汗"] == "基础矛盾" else
                      "，".join(a + b for a, b in status.items()))
            if rows[k] != views["另续F17"][k]:
                extended = views["另续F17"][k]
                print("  另续风温，原表", old[extended]["禁汗"], "合读禁汗", new[extended]["禁汗"])
    print("同诊条件覆盖限于已转录的证据。未以书名、门名定病，未核实主动发汗的实施或疗效。")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--detail", action="store_true", help="逐诊列短引、给定原子及两表的判断")
    parser.add_argument("--lean", action="store_true", help="按原表、合读各一次回放受诊记录、补证、反证与正反试验")
    parser.add_argument("--pages", nargs=3, type=Path, metavar=("ZHANG_HTML", "WANG_HTML", "WU_HTML"),
                        help="用已有张、王、吴三书原页核验逐诊表，另查四门外留出与探索例")
    args = parser.parse_args()
    original = joined(read_document()["global"])
    replay(original, build(original), args.detail, args.pages, args.lean)
