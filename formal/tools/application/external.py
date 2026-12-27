"""按 H2 规程重放三方留出检验。只在 --archives 时核对本地电子页。"""
import argparse
import csv
import html
import json
import re
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import sqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
DATA = ROOT / "formal/application"
DOC = ROOT / "docs/统一理论"
G, Y, B = "桂枝汤", "银翘散", "白虎汤"
ALL = {G, Y, B}
NAMES = re.compile("桂枝[汤湯]|[银銀][翘翹]散|白虎[湯汤]")
SIZE = {"1087": 5415, "1089": 3404, "1093": 665}
PHASES = ("四诊", "给病类", "给治法", "去病类", "全列", "全拒")


def ensure(cond, problem):
    if not cond:
        raise ValueError(problem)


def read(table):
    with (DATA / f"external_{table}.tsv").open(encoding="utf8") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def indexed(table):
    rows = read(table)
    result = {r["案号"]: r for r in rows}
    ensure(len(rows) == len(result), table)
    return result


def words(s):
    return set(s.split()) - {"."}


def neg(s):
    return s[1:] if s.startswith("!") else "!" + s


def branches():
    # 病类及明排和其余前件分开，便于宽松对照仅撤去前一组。
    yield "伤寒12", G, "太阳中风", "阳浮 阴弱 啬啬恶寒 淅淅恶风 翕翕发热 鼻鸣 干呕"
    yield "伤寒13", G, "太阳病", "头痛 发热 汗出 恶风"
    for name in ("风温", "温热", "温疫", "冬温"):
        scope = f"手太阴 {name} !温毒 !暑温 !湿温 !温疟"
        yield "上四桂" + name, G, scope, "初起 恶风寒"
        yield "上四银" + name, Y, scope, "但热 !恶寒 口渴"
    yield "上七", B, "太阴温病", "脉浮洪 舌黄 渴甚 大汗 面赤 恶热"
    for symptom in ("脉浮弦而细", "脉沉", "!口渴", "!汗出"):
        yield "上九" + symptom, "禁白虎汤", "太阴温病", symptom


def predict(observed, diagnosis="", method="", relax=False):
    known = words(observed) | words(diagnosis)
    if {"自汗", "大汗"} & known:
        known.add("汗出")
    conflict = {k for k in known if neg(k) in known}
    paths = {}
    hit = set()
    for path, name, domain, other in branches():
        # 撤去病类的对照仅对主方生效，禁例仍查原文病类。
        needs = words(other) | (set() if relax and name in ALL else words(domain))
        opposed = {k for k in needs if neg(k) in known}
        if "!汗出" in known:
            opposed.update(needs & {"自汗", "大汗"})
        missing = needs - known - opposed
        if not missing and not opposed and not conflict:
            hit.add(name)
        paths[path] = {"结论": name, "已给": sorted(needs & known), "明反所需项": sorted(opposed),
                       "未给": sorted(missing)}
    if B in hit and "禁白虎汤" in hit:
        conflict.add("白虎汤建议与禁令")
    return {"输入": sorted(known), "治法": method, "各支": paths, "相抵": sorted(conflict),
            "禁白虎汤": "禁白虎汤" in hit, "候选": sorted(hit & ALL) if not conflict else []}


def stages(row):
    s, d = row["观察签名"], row["病类签名"]
    return dict(zip(PHASES, (predict(s), predict(s, d), predict(s, d, row["治法"]),
                             predict(s, relax=True), {"候选": sorted(ALL)}, {"候选": []})))


def wilson(hits, n):
    if n == 0:
        return None
    z = 1.959963984540054
    p = hits / n
    center = p + z*z/(2*n)
    width = z * sqrt(p*(1-p)/n + z*z/(4*n*n))
    return [round((center + sign*width)/(1+z*z/n), 6) for sign in (-1, 1)]


def scores(ids, answers, predictions, stage):
    group = [k for k in ids if answers[k]["取名"] != "排"]
    prs = {k: set(predictions[k][stage]["候选"]) for k in group}
    refs = {k: words(answers[k]["方名"]) for k in group}
    pairs = [(prs[k], refs[k]) for k in group if refs[k]]
    hits = sum(bool(p & y) for p, y in pairs)
    n, m = len(pairs), len(group)
    return {"案位": len(ids), "可用": m, "参照": n, "缺失": m-n,
            "宽度分布": Counter(map(len, prs.values())), "拒答": sum(not p for p in prs.values()),
            "单值": sum(len(p) == 1 for p in prs.values()), "相交": hits,
            "全覆盖": sum(y <= p for p, y in pairs),
            "非空且获支持": sum(bool(p) and p <= y for p, y in pairs),
            "有答不交": [k for k in group if refs[k] and prs[k] and not refs[k] & prs[k]],
            "可判且作答": sum(bool(p) for p, y in pairs), "相交Wilson95": wilson(hits, n),
            "未判全失至全中": [hits, hits+m-n, m] if m else None,
            "限定已有候选的相交界": [hits, hits+sum(bool(prs[k]) and not refs[k] for k in group), m]
            if m else None}


def summaries(answers, predictions):
    ids = [k for k, a in answers.items() if "C" in a["层"]]
    groups = {"全部": ids, "直称": [k for k in ids if answers[k]["取名"] == "直"],
              "原选含三方": [k for k in ids if words(answers[k]["方名"]) & ALL]}
    for field in ("书号", "医者"):
        for k in ids:
            groups.setdefault(answers[k][field], []).append(k)
    return {g: {s: scores(keys, answers, predictions, s) for s in PHASES} for g, keys in groups.items()}


# 分开保留原位名。单字只作表内位置索引。按位试算不能确立异名、部位或制品等同。
VERSIONS = {
    "SH195": (G, "桂芍草姜枣"), "JG2086": (G, "桂芍草姜枣"), "JG2700": (G, "桂芍草姜枣"),
    "WB100": (G, "桂芍草姜枣"), "WB103": (Y, "翘花桔荷竹草芥豉蒡"),
    "SH751": (B, "母膏草米"), "WB117": (B, "膏母草米")
}
RATIO = {G: "桂芍", Y: "翘花", B: "膏母"}
AMOUNT = re.compile(r"([一二三四五六七八九十]+)(斤|兩|錢|分|枚|個|片|合)(半?)")
SCALE = {"斤": 160, "兩": 10, "錢": 1, "分": Fraction(1, 10)}


def measure(raw, convert=False):
    """只合并本位连续的量词。不同单位须显式启用规程中的进率。"""
    # 逗号后的薄荷合包和调服用液属于另一对象。
    m = AMOUNT.search(raw)
    if not m:
        return (Fraction(3, 2), "錢") if "錢半" in raw else None
    terms = []
    digits = "〇一二三四五六七八九十"
    while m:
        value, unit, half = m.groups()
        ensure(len(value) == 1 or len(value) == 2 and value[0] == "十", raw)
        x = Fraction(sum(digits.index(t) for t in value)) + Fraction(bool(half), 2)
        terms.append((x, unit))
        m = AMOUNT.match(raw, m.end())
    first = terms[0][1]
    if all(unit == first for _, unit in terms):
        return sum(x for x, _ in terms), first
    if convert and all(unit in SCALE for _, unit in terms):
        return sum(x*SCALE[unit] for x, unit in terms)/SCALE[first], first
    return None


def ratio(x, y, convert):
    if not x or not y:
        return None
    a, u = x
    b, v = y
    if u == v:
        return a/b
    if convert and u in SCALE and v in SCALE:
        return (a*SCALE[u])/(b*SCALE[v])
    return None


def compare(drug, name, key, line):
    slots = VERSIONS[key][1]
    ensure(len(slots) == len(line.split("　")), key)
    refs = dict(zip(slots, line.split("　")))
    observed, more, uncertain = {}, [], []
    for token in words(drug["药位"]):
        raw, _, site = token.partition(":")
        if site:
            slot = site.strip("?")
            ensure(slot in slots and slot not in observed, token)
            observed[slot] = raw
            if site.startswith("?") or not raw.startswith(refs[slot].split("（")[0]):
                uncertain.append(slot)
        else:
            more.append(raw)
    pairs = {}
    for x, y in combinations(slots, 2):
        if y+x == RATIO[name]:
            x, y = y, x
        def read_pair(table, convert):
            result = ratio(measure(table.get(x, ""), convert), measure(table.get(y, ""), convert), convert)
            return str(result) if result is not None else None
        strict = [read_pair(t, False) for t in (observed, refs)]
        trial = [read_pair(t, True) for t in (observed, refs)]
        pairs[x+y] = {"同单位案与本": strict, "换算案与本": trial, "需药位试对": bool(set(x+y) & set(uncertain))}
    missing = sorted(set(slots) - set(observed)) if drug["明细"] == "列" else None
    return {"方文": line, "原位与案位": {k: [refs[k], observed.get(k)] for k in slots},
            "待核身份": sorted(uncertain), "列外或待核": sorted(more), "全列未见或待核": missing,
            "各对": pairs, "首查": pairs[RATIO[name]],
            "试对后量比不合": [k for k, v in pairs.items() if None not in v["换算案与本"] and
                          len(set(v["换算案与本"])) > 1]}


def audit(drugs, answers):
    books = {k: (ROOT / f"corpus/{v}.txt").read_text(encoding="utf8").splitlines()
             for k, v in (("SH", "伤寒杂病论"), ("WB", "温病条辨"))}
    books["JG"] = books["SH"]
    checked = {}
    for k, drug in drugs.items():
        name, = words(answers[k]["方名"]) & ALL
        checked[k] = {code: compare(drug, name, code, books[code[:2]][int(code[2:])-1])
                      for code, (base, _) in VERSIONS.items() if name == base}
    return checked


def windows(text):
    han = re.sub(r"[^\u3400-\u9fff]", "", text)
    return (han[j:j+20] for j in range(len(han)-19))


def pages(path):
    raw = path.read_text(encoding="utf8")
    stack, page = {}, {}
    for tag, sec, body in re.findall(r'<(div|h\d) data-sec="([^"]+)">(.*?)</\1>', raw, re.S):
        line = html.unescape(re.sub("<[^>]+>", "", body)).strip()
        if sec == "p":
            page[str(len(page)+1)] = ("·".join(stack.values()), line)
        else:
            ensure(not NAMES.search(line), line)
            level = int(tag[1])
            stack = {k: v for k, v in stack.items() if k < level}
            stack[level] = line
    ensure(len(page) == raw.count('data-sec="p"'), path)
    return page


def crosscheck(source, archive):
    index = defaultdict(set)
    for row in source:
        for w in windows(row["原段"]):
            index[w].add(row["案号"])
    overlap = set()
    for ids in index.values():
        if len(ids) > 1:
            overlap.add(tuple(sorted(ids)))
    old = {}
    for path, field in [(DATA / "holdout_source.tsv", "原段"),
                        (DOC / "同诊判读对照.tsv", "原文摘句（分摘处以…隔开）"),
                        (DOC / "四书追加核查.tsv", "原文摘句（分摘处以…隔开）")]:
        with path.open(encoding="utf8") as f:
            t = list(csv.DictReader(f, delimiter="\t"))
        hits = [(r["书号"], r["全书段"], k) for r in t
                for k in set(i for frag in r[field].split("…") for w in windows(frag)
                             for i in index.get(w, ()))]
        old[path.name] = [len(t), hits]
    if archive:
        for number, count in SIZE.items():
            page = pages(archive / f"{number}.html")
            ensure(len(page) == count, number)
            for r in source:
                if r["书号"] == number:
                    ensure(page[r["全书段"]] == (r["篇题"], r["原段"]), r["案号"])
            expected = {p: len(NAMES.findall(v)) for p, (c, v) in page.items() if NAMES.search(v)}
            seen = {r["全书段"]: int(r["次数"]) for r in read("screen") if r["书号"] == number}
            ensure(seen == expected, number)
            for r in read("screen"):
                if r["书号"] == number:
                    c, v = page[r["全书段"]]
                    ensure(c == r["篇题"] and all(f in v for f in r["摘句"].split("|")), r)
        for key in ("Wang", "Wu", "Zhang"):
            page = pages(ROOT / f"formal/.lake/unified/{key}.html")
            hits = [(p, k) for p, (_, t) in page.items()
                    for k in set(i for w in windows(t) for i in index.get(w, ()))]
            old[key] = [len(page), hits]
    return {"入样不同案同文": sorted(overlap), "旧表所查段数和命中": old}


def check(source, inputs, answers, drugs, results, report, audit_table, archive):
    ensure(inputs.keys() == answers.keys() and len(answers) == 49, "分表案号")
    ensure({k for k, a in answers.items() if "R" in a["层"]} == drugs.keys(), "审方案号")
    ensure(Counter(a["书号"] for a in answers.values() if "C" in a["层"]) ==
           {n: 12 for n in SIZE}, "连续取材")
    sampled = {(r["书号"], r["全书段"]): r["原段"] for r in source}
    ensure(len(sampled) == len(source) == 344, "原段")
    for k, row in inputs.items():
        a = answers[k]
        raw = {r["全书段"]: r["原段"] for r in source if r["案号"] == k and r["书号"] == a["书号"]}
        ensure(raw and not NAMES.search("".join(row.values())), k)
        for table, keys in ((row, ("当诊", "病类原词", "治法")), (a, ("选择原句", "实施摘句", "后文摘句"))):
            for key in keys:
                for phrase in table[key].split("|"):
                    ensure(phrase == "." or any(phrase in v for v in raw.values()), [k, key, phrase])
        if k in drugs:
            d = drugs[k]
            for entry in words(d["药位"]):
                ensure(entry.split(":")[0] in raw[d["全书段"]], entry)
            ensure(d["工序原词"] == "." or any(d["工序原词"] in v for v in raw.values()), k)
        ensure(all(not results[k][stage]["相抵"] for stage in PHASES[:4]), k)
    hits = read("screen")
    ensure(sum(int(r["次数"]) for r in hits) == 97, "命中字数")
    ensure({r["判读"] for r in hits if r["判读"] in answers} == drugs.keys(), "命中与入样")
    for r in hits:
        k = r["判读"]
        if k in drugs:
            ensure(answers[k]["书号"] == r["书号"] and any(q["案号"] == k and
                   q["全书段"] == r["全书段"] for q in source), k)
    for path, name, domain, other in branches():
        full = words(domain) | words(other)
        pos = predict(" ".join(full))
        ensure(name in pos["候选"] or name == "禁白虎汤" and pos["禁白虎汤"], path)
        for needed in full:
            rest = " ".join(full-{needed})
            ensure(needed in predict(rest)["各支"][path]["未给"], [path, needed])
            ensure(needed in predict(rest+" "+neg(needed))["各支"][path]["明反所需项"], path)
    ensure([k for k, r in results.items() if r["去病类"]["候选"]] == ["A03"], "宽松对照")
    ensure(all(not r[s]["候选"] for r in results.values() for s in PHASES[:3]), "三阶段")
    ensure(report["全部"]["给病类"]["参照"] == 18 and report["全部"]["去病类"]["相交"] == 1, "分母")
    ensure(audit_table["B13"]["WB103"]["各对"]["翘豉"]["换算案与本"] == ["1", "2"], "银翘散")
    ensure(audit_table["D13"]["SH195"]["首查"]["同单位案与本"] == ["3/2", "1"], "加重桂枝")
    ensure(audit_table["D12"]["WB117"]["首查"]["换算案与本"][0] is None, "第三诊量混入")
    for ref in audit_table["D14"].values():
        pair = ref["各对"]["桂姜"]
        ensure(pair["同单位案与本"][0] is None and pair["换算案与本"][0] == "2", "复合原量")
    for term in ("枳實（三錢五分，切）", "淡芩炭（三錢五分）"):
        ensure(term in drugs["B13"]["药位"] and measure(term) is None
               and measure(term, True) == (Fraction(7, 2), "錢"), "案列尾数")
    ensure(measure("飛滑石（四錢，薄荷七分合包）", True) == (4, "錢") and
           measure("紅靈丹（一分，用枇書露一兩調服）", True) == (1, "分") and
           measure("蘇薄荷（錢半）") == (Fraction(3, 2), "錢"), "合包、调服和半钱")
    full = [k for k, d in drugs.items() if d["明细"] == "列"]
    ensure(len(full) == 12 and all(v["试对后量比不合"] for k in full
                                  for v in audit_table[k].values()), "逐本比值")
    ensure(Counter(next(iter(words(answers[k]["方名"]) & ALL)) for k in drugs) ==
           {G: 5, Y: 5, B: 5}, "三方数")
    for k, data in audit_table.items():
        for version, comparison in data.items():
            ensure(comparison["首查"]["换算案与本"][1] ==
                   {"WB100": "2", "WB117": "2", "SH751": "8/3"}.get(version, "1"), version)
    return crosscheck(source, archive)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--archives", type=Path, help="本地三书网页目录，仅配合 --check")
    parser.add_argument("--case", help="案号")
    parser.add_argument("--stage", choices=PHASES, help="只读指定阶段，不加载参照")
    parser.add_argument("--audit", action="store_true")
    parser.add_argument("--group", default="全部", help="全部、直称、原选含三方、书号、医者或 all")
    args = parser.parse_args()
    inputs = indexed("input")
    if args.stage:
        rows = {}
        for k, row in inputs.items():
            if args.case and args.case != k:
                continue
            visible = {"案号": k, "当诊": row["当诊"], "观察签名": row["观察签名"]}
            if args.stage in ("给病类", "给治法"):
                visible.update({s: row[s] for s in ("病类原词", "病类签名")})
            if args.stage == "给治法":
                visible["治法"] = row["治法"]
            rows[k] = [visible, stages(defaultdict(str, visible))[args.stage]]
        ensure(rows, args.case)
        return rows
    results = {k: stages(r) for k, r in inputs.items()}
    source, answers, drugs = read("source"), indexed("answer"), indexed("drugs")
    report = summaries(answers, results)
    aud = audit(drugs, answers)
    if args.check:
        matches = check(source, inputs, answers, drugs, results, report, aud, args.archives)
        return {"案组": len(answers), "审方": len(aud), "主指标": report["全部"]["给病类"], **matches}
    if args.case:
        k = args.case
        return {"当诊": inputs[k], "各层": results[k], "参照": answers[k], "审方": drugs.get(k),
                "逐本": aud.get(k), "原段": [r for r in source if r["案号"] == k]}
    if args.audit:
        return aud
    return report if args.group == "all" else report[args.group]


if __name__ == "__main__":
    print(json.dumps(main(), ensure_ascii=False, indent=2))
