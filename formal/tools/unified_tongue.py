"""复算舌候与禁下。默认离线，--pages 读取指定目录中的九份中医笈成 HTML。
只核网页字串和分段。段落命中、同诊和适用判断分别见文稿。
"""
import argparse
import html
import re
from itertools import product
from pathlib import Path


def require(value, detail):
    if not value:
        raise ValueError(detail)


def finite_trials():
    bits = (False, True)
    profiles = (None, False, True)
    allowed = 0
    for c, y, w, s, n, show_float, show_deep in product(bits, repeat=7):
        visible = {False: show_float, True: show_deep}
        view = {p: {b for b in bits if visible[b] and p is b} for p in profiles}
        positive = {p for p in profiles if c and y or w and p is True}
        negative = {p for p in profiles if p is False or s and n and p is True}
        valid = []
        for mask in product(bits, repeat=3):
            q = {p for p, keep in zip(profiles, mask) if keep}
            if positive <= q and q.isdisjoint(negative) and all(
                z in q for x in q for z in profiles if view[x] <= view[z]
            ):
                valid.append(q)
        formula = not (c and y) and (not w or show_deep and not (s and n))
        require(bool(valid) == formula, (positive, negative, view))
        allowed += bool(valid)
        if valid:
            low = {z for z in profiles if any(view[x] <= view[z] for x in positive)}
            high = {x for x in profiles if not any(view[x] <= view[z] for z in negative)}
            require(low in valid and high in valid, (low, high, valid))
            require(all(low <= q <= high for q in valid), valid)
    returns = tuple(product(bits, repeat=2))
    feasible = []
    for subset in product(bits, repeat=4):
        domain = {p for p, keep in zip(returns, subset) if keep}
        for r, w, y, f in product(bits, repeat=4):
            def possible(very, strong):
                ban = (r == very) or not strong
                named = (w and strong) or (y and f)
                return any(
                    (not y or named_ok or other_ok)
                    and (not named or named_ok) and (not ban or not named_ok)
                    for named_ok, other_ok in returns
                )
            ok = all(possible(*p) for p in domain)
            formula = (not w or (r, True) not in domain) and (
                not (y and f) or all(strong and v != r for v, strong in domain)
            )
            require(ok == formula, (domain, r, w, y, f))
            if w and y and not f and ok:
                feasible.append(frozenset(domain))
    domains = set(feasible)
    maximal = {d for d in domains if not any(d < e for e in domains)}
    require(maximal == {frozenset(returns) - {(r, True)} for r in bits}, maximal)
    print(f"首诊 {allowed}/128 组可保留。复诊 256 组核对通过，"
          f"限定强读时 {len(domains)}/16 个域可固定版本，极大域 {len(maximal)} 个。")


def source_rows(path):
    body = path.read_text(encoding="utf8")
    head, number, rows = [], 0, []
    # CM072 的一段可能分布在多行，只按网页段落标签定位。
    blocks = re.compile(r'<(h[1-6]|div) data-sec="(h[1-6]|p)"[^>]*>(.*?)</\1>', re.S)
    for _, tag, line in blocks.findall(body):
        text = html.unescape(re.sub("<[^>]*>", "", line)).replace("\n", "").strip()
        if tag != "p":
            head = head[:int(tag[1])-1] + [text]
            number = 0
        else:
            number += 1
            rows.append(("/".join(head), number, text))
    require(len(rows) == body.count('data-sec="p"'), path)
    return rows


# 先按文中原字依序找候选，后看同段或紧邻下一段。各数均为段数。
CENTER = re.compile(r"中微黃|中黃邊白|邊白中黃")
AGED = re.compile(r"[舌苔胎].{0,8}老黃")
RETURN = re.compile(r"脈復[沈沉]|脈不甚[沈沉]|[沈沉]而無力|下後.{0,10}[二三]日")
RAPID = re.compile(r"脈[^。；]{0,12}數|數脈|[沉沈浮洪滑弦微]數")
DOWN = re.compile(r"承氣|下之|攻下|[不禁宜可當議應急須再更先通慎輕緩微妄重誤速早峻許]下|下法|下證|下利之|[勿莫忌]下|下奪")
SAMPLES = {
    "張聿青醫案": (4254, [163, 336, 422, 573, 1729]),
    "王旭高臨證醫案": (1981, [64, 162]),
    "吳鞠通醫案": (3037, [12, 141, 149, 398, 429, 663, 1646, 1658, 2666, 2668, 2670, 2672]),
}
WITNESSES = {
    "張聿青醫案": {163: "以丸藥緩下", 336: "同議急下存陰法", 422: "緩下痰積"},
    "王旭高臨證醫案": {64: "通下之藥，皆已服過", 162: "不得不先養其津"},
    "吳鞠通醫案": {
        12: "脈沉數有力，邪氣入里，舌老黃微黑，可下之。", 15: "昨服增液，黑糞已下。",
        130: "用大承氣減枳樸辛藥，加增液潤法。", 141: "議小承氣湯微和之。",
        149: "舌苔微黃，老年下虛，不可輕下。", 228: "當下之。但氣血久虛，恐不任承氣。",
        280: "滑而且數，舌苔老黃", 354: "舌苔老黃而中黑", 355: "大承氣，減枳樸分量",
        398: "亦可以調胃承氣小和之。", 457: "舌苔中黃邊白", 1636: "舌苔厚，中黃邊白",
    },
}


def cases(folder, show_hits):
    for name, (size, expected) in SAMPLES.items():
        rows = source_rows(folder / (name + ".html"))
        require(len(rows) == size, (name, len(rows)))
        for idx, phrase in WITNESSES[name].items():
            require(phrase in rows[idx-1][2], (name, idx, phrase))
        hits = []
        for pos, (h, k, text) in enumerate(rows):
            nearby = rows[pos+1] if pos+1 < len(rows) else None
            following = nearby[2] if nearby and h == nearby[0] else ""
            candidate = RAPID.search(text) and (DOWN.search(text) or DOWN.search(following))
            if candidate:
                hits.append(pos+1)
            if show_hits and (candidate or CENTER.search(text) or AGED.search(text) or RETURN.search(text)):
                print(name, pos+1, h, k, text)
        counts = [sum(bool(p.search(d)) for _, _, d in rows) for p in (CENTER, AGED, RETURN, RAPID)]
        print(name, size, counts, "数脉和下法候选", hits)
        require(hits == expected, (name, hits))


def epidemic(folder):
    for suffix in ("", "_1"):
        name = "溫疫論" + suffix
        rows = source_rows(folder / (name + ".html"))
        text = "".join(d for _, _, d in rows)
        letters = re.sub(r"[^一-鿿]", "", text)
        phrases = ["舌根先黃，漸至中央", "但見舌黃", "心腹痞滿", "宜更下之"]
        phrases += ["黃胎宜下", "或中黃而傍仍白色", "若但見舌上黃色薄胎"] if suffix else [
            "黃苔宜下", "舌上純黃色，兼之裡證", "應下之證，設引經論初硬後必溏不可攻之句"
        ]
        for phrase in phrases:
            require(phrase in text, (name, phrase))
        print(name, len(rows), {k: letters.count(k) for k in ("中微黃", "邊白", "即加大黃")})


def parallel_texts(folder):
    texts = {
        "溫疫論私評": ("舌根先黃。漸至中央。", "但見舌黃心腹痞滿。", "初頭硬。後必溏。不可攻之句。"),
        "廣瘟疫論": ("或兼微黃，或中黃邊白", "白苔而燥，疫邪在表", "不論何色皆屬裡證", "時疫下法有六"),
        "廣瘟疫論_1": ("或兼微黃，或中黃邊白", "白胎而燥，疫邪在表", "不論何色，皆屬裏症", "時疫下法有六"),
        "吳又可溫疫論歌括": ("隨現胸腹滿痛而煩躁", "里證煩滿用大黃"),
    }
    for name, phrases in texts.items():
        rows = source_rows(folder / (name + ".html"))
        anchors = []
        for phrase in phrases:
            hits = [k for k, (_, _, line) in enumerate(rows, 1) if phrase in line]
            require(hits, (name, phrase))
            anchors.append(hits)
        print(name, "对应原段", anchors)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pages", type=Path, help="九份 HTML 的本地目录，文件名用书名及版本后缀")
    parser.add_argument("--show-hits", action="store_true", help="列出电子本段号及候选原段")
    args = parser.parse_args()
    finite_trials()
    if args.pages:
        epidemic(args.pages)
        parallel_texts(args.pages)
        cases(args.pages, args.show_hits)
