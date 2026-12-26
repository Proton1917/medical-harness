"""按原书连续案次复算。默认离线。--pages 可用两部原书 HTML 核对段序和短引。

每行是一个书面案组。空格分诊，段号后两位依次是身热、汗出。
+ 表明载，- 表明确没有或已退，. 表当诊未定。斜线分隔不相连的原文。
计分函数只读前一诊两位记录。引文、书名、编次和按语不参与预测。
"""

import argparse
import html
import re
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path
from typing import NamedTuple


RECORDS = """
Z01 陳 2++身熱咳嗽/自汗渴飲 4..情神之迷昧較清 6..上升之氣 8..熱亦大減/卻不甚作渴 10..卻不燥渴 12..胸中痞滿 14..履夷出險
Z02 祝 16+-熱勢甚熾，纖毫無汗 18+-未得汗/熱仍不解 20.-未能得汗/熱勢得見退輕 22+.熱勢發揚於外，表熱稍甚 24..津傷熱熾 26..熱灼肺胃 28..脈象沉細軟弱 30..熱勢遞減 32..熱勢漸輕 34..肺胃熱勝 36..胸中瀰漫之熱 38..津液為熱所耗 40++兩次得汗/但熱仍未解 42+.咳嗽身熱 45..身熱漸輕 47.+胸背皆經得汗 49-+而從汗出/身熱亦退 51..久熱之下 53..多眠亦退
Z03 陸 55++發熱汗出不解 57+.輒仍凜熱 59.+每晨汗出/日晡仍然似瘧
Z04 恩 61++發熱有汗不解/煩渴而不欲飲 63++熱勢外揚，能得微汗 65+.熱勢遞減，仍然起伏 68..熱痰悉化
Z05 謝 70+.汗未暢達，熱仍不解 72++得汗甚暢/身熱尚未盡退
Z06 包 74+.發熱便泄 76+.熱勢雖不甚盛
Z07 左 78..始則發熱便泄
Z08 方 80..烙熱亦定
Z09 浦 82+.咳嗽頭脹發熱 84.-未能得汗
Z10 秦 86+.發熱煩渴 88..熱亦漸減
Z11 顧 90+.發熱咳嗽多痰
Z12 居 92..四日前忽然熱起 95.+汗出邪勢從外而泄 97..熱勢大為輕減
Z13 某 99..氣喘不定
Z14 某 101..痰熱未清
Z15 賈 103+-壯熱無汗 106++汗出/熱退未楚
Z16 某 108+.熱退不清/苔白不渴
Z17 鄒 110..其熱勢內蘊胸中
Z18 左 112+.咳嗽壯熱神煩/熱戀不解
Z19 徐 115+.咳劇身熱 117+.仍凜寒身熱，汗不多達
Z20 楊 119+.身熱頭疼腹痛 121-.身熱已退/脈象沉弦
Z21 錦 124++身熱不解，汗出不能透渥 126..熱勢大減
Z22 張 128..熱不外揚 130..內熱未楚 132..痰熱未化 134..舌乾轉潤 136..口渴已定
Z23 顧 138+-發熱懊煩無汗
Z24 某 140..煩熱火升顴紅
Z25 左 142..昨診並不口渴
Z26 邱 145..煩熱復盛 147..煩懊大減
Z27 馮 149..熱熾於內
Z28 周 151+.熱勢仍不見衰
Z29 左 153..邪勢不解熱，日以熾
Z30 左 155++咳嗽身熱/汗出發潤
W01 某 1+-壯熱煩躁，汗不能出
W02 宋 4..濕溫過候 6..脈沉小而數疾 9+.熱勢較盛於前 13..邪在營氣之交 16..頻轉屎氣 19..下後舌黑稍退 21..溫邪雖退
W03 胡 24+.七日汗解，八日復熱 29..服藥後大便一次
W04 秦 32..溫邪十二日 35..病勢無增無減 38..今轉白膩 41..瘀熱蓄於下焦 44-.脈沉小，舌白膩，身無熱，口不渴 47..腹中覺冷
W05 尤 49.+脈洪大而汗出 51..目張不語而神慧 54.+多汗脈大 56.+汗多稍收
W06 華 59.+膚冷汗出
W07 某 62++頭汗多，身熱不解
W08 高 64..勢防戰汗 66..戰汗不透，大熱雖減 68..今結胸症已具
W09 顧 71..溫邪得食則復
W10 楊 73++有汗而熱不解 76.+得汗得便 78..一劑頗安，二劑反劇 82+.身熱不揚 85..時覺矢氣 87..脈洪口渴 90..目能識人 92..燥火未退 95..頻轉屎氣 98..下後液未回 100..耳聾無聞 102..乃燥火未清耳 105.+每啜稀粥，必汗沾濡 107+.至夜發熱神昏
W11 範 110..初起背微惡寒/發熱不揚 113..病在氣營之交 116..熱處濕中 119..呃除 122..身熱已和 125..病已退
W12 孫 127..喘息痰嘶
W13 黃 130..舌乾而絳 132.+頭汗淋瀝 136.+汗稍收 140..氣火未平
W14 張 142..溫邪兩候不解
W15 許 145+-壯熱無汗
W16 吳 149+-壯熱無汗 153+-下後結胸之硬滿已消/壯熱無汗 154-+戰而得汗，脈靜身涼
W17 嚴 157..初起即便壯熱神糊
W18 孫 160..病起肢麻寒熱 163-+汗出甚多，熱勢亦退
W19 蔡 165..身未覺熱/始發寒熱 167..喉痛色赤 170..餘熱固未能淨
W20 鮑 174..陽明邪火極熾 177..便解三次
W21 沈 179..脈象漸沉 183..陰津大虧 185..症勢稍轉機 190..腑氣不通
W22 洪 192++發熱有汗
W23 秦 194+-汗雖未出/熱雖未退
W24 張 197++發熱口渴/額汗不止，遍體無汗
W25 幼 204..陽明熱邪充盛
F01 初六日 1..風溫，脈浮數 4..今日脈沉數 7..今日脈浮 10..脈沉數有力 13..昨服增液，黑糞已下 16..邪少虛多
F02 姚 17.+陽有汗，陰無汗/先渴今不渴 20..今日神識稍清 25..大熱已減 28..溫病已解 31..熱淫所遏
F03 湯 33.+風溫自汗
F04 王 38..風溫發疹
F05 李 41..三焦濁氣不宣
F06 陳氏 44..咳嗽黏痰
F07 趙 47..六脈浮弦而數 50-.身熱雖退
F08 趙 51..脈浮，風溫
F09 張 53..不渴者年老體虛 55.+身有微汗 58..邪退十分之七 60..熱退大半 61..脈靜便溏
C01 五十八歲 1..太陽中風 4..行經絡而和脾胃 7..左脈沉緊 9..經絡痛雖解而未盡除 11..昨服開肺與大腸痹法 14-.身熱已退 17-.寐後自覺身涼 20..營衛已和
C02 唐 23.+太陽中風漏汗 26..諸症悉退 29..脈緩濁陰久居 31..細詢病已十餘年 36..宣絡法兼兩和肝胃 37..寐仍不實 40..案仍前 43..絡瘀多年
C03 吳氏 46.+脈緩有汗 49..不解 51.-因而復中，脈緊無汗 54..身重疼痛
C04 唐 57..頭痛惡寒 64..諸證悉減 65..言蹇減食則汗頭行痛 68..表解後復中 74..諸證悉衰 75+.舌黃身熱胸痞
C05 先寒後熱 78+.先寒後熱 80+.寒退熱存
C06 張 82+.既身熱而又仍惡風寒 84+.不渴舌白而壯熱 86..惟自利不渴 88+.今日口不渴而利止/身猶熱而氣粗不寐 90..陰經熱陽經不熱 92..病者畏而不服/今日噦不止 94..今日噦減過半 96..脈亦漸平 99..病解後微有飲咳 101..胃陽已復 103..大小便已利 105..脈仍沉數
C07 吳 108..內熱外寒 111..肺脈獨浮 113..脈浮，喉啞 115..內飲招外風為病 118..病減者減其制 119..喉復啞
C08 趙 121.-弦不甚緊，無汗
"""

# 跨发作、日期或同案身份有疑的原书相邻段。先列原序，再列去疑后的结果。
DISPUTED = {"C9", "C11", "C14", "C49", "C65", "C78", "C92"}
NO_THIRST = {"Z108", "W44", "F17", "F53", "C84", "C86", "C88"}


class Visit(NamedTuple):
    book: str
    paragraph: int
    signs: str
    quotes: tuple

    @property
    def ref(self):
        return self.book + str(self.paragraph)


def load_cases():
    cases = {}
    for line in RECORDS.strip().splitlines():
        key, name, *entries = line.split()
        assert key not in cases
        visits = []
        for entry in entries:
            p, signs, words = re.fullmatch(r"(\d+)([.+-]{2})(.+)", entry).groups()
            visits.append(Visit(key[0], int(p), signs, tuple(words.split("/"))))
        assert visits
        cases[key] = (name, visits)
    return cases


def check_page(book, path, cases, terms):
    """仅核来源文本、分组与被引语句，不据关键词自动判病。"""
    title, chapter, stop, n = {
        "Z": ("張聿青醫案", "風溫", "卷二", 157),
        "W": ("王旭高臨證醫案", "溫邪門", "暑邪門", 206),
        "F": ("吳鞠通醫案", "風溫", "溫疫", 62),
        "C": ("吳鞠通醫案", "傷寒", "中燥", 123),
    }[book]
    raw = path.read_text(encoding="utf-8")
    assert title in raw
    block = raw.split(f">{chapter}</h2>", 1)[1].split(f">{stop}</h", 1)[0]
    paras = [html.unescape(re.sub(r"<[^>]+>", "", p))
             for p in re.findall(r'<div data-sec="p">(.*?)</div>', block, re.S)]
    assert len(paras) == n
    sequence, follow, quoted = [], [], 0
    for k, (name, visits) in cases.items():
        if k[0] != book:
            continue
        assert paras[visits[0].paragraph - 1].startswith(name)
        for j, v in enumerate(visits, 1):
            sequence.append(v.paragraph)
            if j > 1:
                follow.append(v.paragraph)
                if book in "ZW":
                    label = "又" if book == "W" else ("二三四五六七八九"[j-2] if j < 10 else
                            "十" + " 一二三四五六七八九"[j-10].strip()) + "診"
                    assert paras[v.paragraph - 1].startswith(label), v
            for quote in v.quotes:
                assert quote in paras[v.paragraph - 1], (v, quote)
                quoted += 1
    assert all(a < b for a, b in zip(sequence, sequence[1:]))
    if book == "Z":
        explicit = [i for i, p in enumerate(paras, 1) if re.match("[一二三四五六七八九十]+診", p)]
        assert [i for i, p in enumerate(paras, 1) if "白虎" in p] == []
    elif book == "W":
        # 这五个“又”段都只有改方、加药或外用等事项，未另记病候。
        explicit = [i for i, p in enumerate(paras, 1) if p.startswith("又　")
                    and i not in (15, 43, 121, 182, 188)]
        assert [i for i, p in enumerate(paras, 1) if "白虎" in p] == [87, 89]
    else:
        # 新开案可无日期。另核按日期开始的条目，明记前方调整而无新判断者不另作一诊。
        exceptions = {"F": (23, 36), "C": (60, 63, 71)}[book]
        dated = [i for i, p in enumerate(paras, 1) if re.match("[初一二三四五六七八九十]+日　", p)]
        assert all(i in sequence or i in exceptions for i in dated)
        assert all(i in dated for i in exceptions)
        assert all("白虎" not in p for p in paras)
        # F1 是开案。C37 在方末另起日期，C80、C99 无日期。
        explicit = sorted(i for i in dated if i not in exceptions and not (book == "F" and i == 1))
        if book == "C":
            explicit = sorted(explicit + [37, 80, 99])
    assert follow == explicit, (follow, explicit)
    # 仅查本次表中采用的原称和投影词串。不能把这些匹配当作别书的诊断算法。
    for label, pattern in (("thirstAbsent", "不渴"), ("floating", "脈浮，"),
                           ("sunken", r"(?<!左)脈象?沉[小數細弦]|仍沉數")):
        found = {book + str(i) for i in sequence if re.search(pattern, paras[i - 1])}
        assert found == {ref for ref in terms[label] if ref.startswith(book)}, (book, label, found)
    print(f"{book} {n} 段，{len(sequence)} 诊，{len(follow)} 续诊，{quoted} 处短引")
    return [paras[p - 1] for p in sequence]


def adjacent(cases):
    for key, (_, visits) in cases.items():
        for i, (v, w) in enumerate(zip(visits, visits[1:])):
            yield key, i, v, w


def predict(signs):
    """甲沿用，乙依汗，丙两可。丁、戊是首批事后选定，外推时冻结。"""
    fever, sweat = signs
    broad = signs in ("+-", "+.", ".+", "..")
    return fever, {"++": "-", "+-": "+"}.get(signs, "."), ".", "+", "." if broad else "+"


def counts(cases, omit=()):
    rows = [r for r in adjacent(cases) if r[2].ref not in omit]
    known = [r for r in rows if r[3].signs[0] != "."]
    print("案、诊、有保留诊对的案、诊对、下诊已知、贡献已知案数",
          len(cases), sum(len(vs) for _, vs in cases.values()), len({k for k, *_ in rows}), len(rows),
          len(known), len({k for k, *_ in known}))
    print("本诊给定、下诊有/无/未定")
    groups = defaultdict(Counter)
    for _, _, v, w in rows:
        groups[v.signs][w.signs[0]] += 1
    for signs, c in sorted(groups.items()):
        print(signs, *(c[y] for y in "+-."))
    for k, name in enumerate("甲乙丙丁戊"):
        singles = [(key, v, w) for key, _, v, w in rows if predict(v.signs)[k] != "."]
        verified = [(key, v, w) for key, v, w in singles if w.signs[0] != "."]
        miss = [(key, v.ref) for key, v, w in verified if predict(v.signs)[k] != w.signs[0]]
        print(name, "单值、可核、合、反、单值未核、总宽、可核总宽、集合含已知",
              len(singles), len(verified), len(verified) - len(miss), len(miss),
              len(singles) - len(verified), 2*len(rows) - len(singles),
              2*len(known) - len(verified), len(known) - len(miss))
        print("单值涉及案数、可核案数、出现相反案数", len({r[0] for r in singles}),
              len({r[0] for r in verified}), len({r[0] for r in miss}), miss)
    # 事后下界，不作为留出预测。按相同输入合并可核计数。
    print("最少单值错误、全中最少总宽、可核子集全中最少总宽",
          sum(min(c["+"], c["-"]) for c in groups.values()),
          *[sum((c["+"] + c["-"] + (c["."] if all_rows else 0)) *
                (2 if c["+"] and c["-"] else 1) for c in groups.values())
            for all_rows in (True, False)])
    print("实测有向对", " ".join(f"{v.ref}→{w.ref}{w.signs[0]}" for _, _, v, w in known))
    print("吴氏无汗或不渴", *[v.ref for _, vs in cases.values() for v in vs
          if v.signs[1] == "-" or v.ref in NO_THIRST])
    return groups


def check_lean(cases):
    """逐案核对证明输入的顺序、段号、两项观察，保留全部分组边界。"""
    lean = Path(__file__).resolve().parents[1] / "MedicalHarness" / "Unified" / "CaseSeries.lean"
    source = lean.read_text(encoding="utf-8")
    for letter, table in zip("ZWFC", ("zhang", "wang", "wind", "cold")):
        block = source.split("def " + table + " : List (List Row) := [", 1)[1].split("]]", 1)[0]
        saved = [[(int(n), s.translate(str.maketrans("pmx", "+-.")))
                  for n, s in re.findall(r"\b" + letter.lower() + r" (\d+) ([pmx]{2})\b", part)]
                 for part in block.split("],")]
        expected = [[(v.paragraph, v.signs) for v in vs]
                    for key, (_, vs) in cases.items() if key[0] == letter]
        assert saved == expected, table
    terms = {}
    for label in ("thirstAbsent", "floating", "sunken"):
        block = source.split(f"def {label} : List Address :=", 1)[1].split("]", 1)[0]
        terms[label] = {"ZWFC"[int(k)] + n for k, n in re.findall(r"\((\d),(\d+)\)", block)}
    assert terms["thirstAbsent"] == NO_THIRST
    removed = source.split("def alignedCold : List Link :=", 1)[1].split("theorem", 1)[0]
    assert {"C" + n for n in re.findall(r"\d+", re.search(r"\[(.*?)\]", removed)[1])} == DISPUTED
    return terms


def case_rows(cases):
    """核对报告所列每案的识别短句、段序、分组与相邻对数。"""
    titles = {"Z": "张", "W": "王", "F": "吴风温", "C": "吴伤寒"}
    for key, (name, series) in cases.items():
        first = series[0].quotes[0]
        data = " ".join(str(v.paragraph) + v.signs for v in series)
        known = sum(v.signs[0] != "." for v in series[1:])
        yield f"| {titles[key[0]]} {key[1:]} | {name} “{first}” | `{data}` | {len(series)-1} / {known} |"


def completions(signs):
    return [x for x in ("--", "-+", "+-", "++")
            if all(a == "." or a == b for a, b in zip(signs, x))]


def latent_cost(rule, visits):
    """最有利补全仍须前后共用同一诊。按末诊两征保留最少失配数。"""
    cost = dict.fromkeys(completions(visits[0].signs), 0)
    for nxt in visits[1:]:
        cost = {z: min(c + (rule[x] != z[0]) for x, c in cost.items())
                for z in completions(nxt.signs)}
    return min(cost.values())


def latent_bounds(cases):
    totals = Counter()
    feasible = []
    for signs in product("-+", repeat=4):
        rule = dict(zip(completions(".."), signs))
        errors = sum(latent_cost(rule, vs) for _, vs in cases.values())
        totals[errors] += 1
        feasible.append((errors, "".join(signs)))
    optimum = min(totals)
    print("完整状态全部16律，最少失配数及律数", sorted(totals.items()),
          "达到下界", [s for e, s in feasible if e == optimum])
    return optimum


def tradeoff(groups):
    """每种记录原样统一作答，遍历单报有、单报无或两值。"""
    best = {}
    for answers in product("+-.", repeat=len(groups)):
        errors, width = 0, 0
        for c, answer in zip(groups.values(), answers):
            width += sum(c.values()) * (1 + (answer == "."))
            errors += {"-": c["+"], "+": c["-"], ".": 0}[answer]
        best[errors] = min(best.get(errors, width), width)
    result = []
    for errors, width in sorted(best.items()):
        if not result or width < result[-1][1]:
            result.append((errors, width))
    return result


def alternatives(cases):
    """变读一律另报，不改动第一张表。"""
    for title, changes in (
        ("保守读身热、限身汗", {
            "Z22": "..", "Z57": "..", "Z63": "..", "Z76": "..", "Z151": "..",
            "W9": "..", "W24": "..", "W163": ".+", "Z47": "..", "W62": "+.",
            "W132": "..", "W136": "..", "W197": "+-"}),
        ("热减也算热仍在", {
            "Z8": "+.", "Z20": "+-", "Z30": "+.", "Z32": "+.", "Z45": "+.",
            "Z88": "+.", "Z97": "+.", "Z126": "+.", "W66": "+."}),
    ):
        other = {k: (n, [v._replace(signs=changes.get(v.ref, v.signs)) for v in vs])
                 for k, (n, vs) in cases.items()}
        pairs = list(adjacent(other))
        readings = defaultdict(Counter)
        for _, _, v, w in pairs:
            readings[v.signs][w.signs[0]] += 1
        print(title, "明记结局", sum(w.signs[0] != "." for _, _, _, w in pairs),
              "失配与总宽", tradeoff(readings))
        latent_bounds(other)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pages", nargs=3, type=Path, metavar=("ZHANG_HTML", "WANG_HTML", "WU_HTML"))
    args = parser.parse_args()
    cases = load_cases()
    terms = check_lean(cases)
    report = Path(__file__).resolve().parents[2] / "docs" / "统一理论" / "连续医案留出检验.md"
    assert "\n".join(case_rows(cases)) in report.read_text(encoding="utf-8")
    if args.pages:
        records = []
        for book, page in zip("ZWFC", [*args.pages, args.pages[-1]]):
            records.extend(check_page(book, page, cases, terms))
        assert all(a != b for i, a in enumerate(records) for b in records[:i])
    for book in ("Z", "W", "ZW", "F", "C"):
        print(book)
        selected = {key: pair for key, pair in cases.items() if key[0] in book}
        groups = counts(selected)
        if book in ("Z", "W", "ZW"):
            latent_bounds(selected)
        if book == "ZW":
            print("失配与总宽", tradeoff(groups))
            alternatives(selected)
        if book == "C":
            print("C 仅同案同时序有据的相邻对")
            counts(selected, DISPUTED)


if __name__ == "__main__":
    main()
