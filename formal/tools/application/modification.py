"""宋本《伤寒论》〔96〕〔97〕〔101〕。分项条件、加减终值与异读的有限检验。"""
import argparse
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "formal/tools"))
from global_context import bind_context
from global_ledger import require

CODES = "ABCDEFG"
BASE = dict(柴胡="半斤", 黄芩="三两", 人参="三两", 半夏="半升，洗", 甘草="三两，炙",
            生姜="三两，切", 大枣="十二枚，擘")
# 每一行独立作用于原方。None 是去，键不出现才是保留。
EDITS = dict(zip(CODES, (
    dict(半夏=None, 人参=None, 栝蒌实="一枚"),
    dict(半夏=None, 人参="四两半", 栝蒌根="四两"),
    dict(黄芩=None, 芍药="三两"),
    dict(大枣=None, 牡蛎="四两"),
    dict(黄芩=None, 茯苓="四两"),
    dict(人参=None, 桂枝="三两"),
    dict(人参=None, 大枣=None, 生姜=None, 五味子="半升", 干姜="二两"))))
METHOD = "以水一斗二升，煮取六升，去滓，再煎取三升，溫服一升，日三服。"
LINES = {481: 30, 482: 31, 483: 32, 484: 33, 486: 34, 488: 35, 497: 41}
ROWS = defaultdict(list)
for line in (ROOT / "formal/semantics/SH.tsv").read_text(encoding="utf-8").splitlines():
    row = line.split("\t")
    if int(row[0]) in LINES:
        ROWS[int(row[0])].append(row)
CORPUS = (ROOT / "corpus/伤寒杂病论.txt").read_text(encoding="utf-8").splitlines()
SIGNS = [r[7] for r in ROWS[481][:11]]
ENTRY = bind_context({"items": [{"object": s} for s in SIGNS]}, {"id": "SH06C.30@12"}, {})
GUARD = ENTRY["guard"]
PARTS = [tuple(x[1:]) if isinstance(x, list) else (x,) for x in GUARD[-1][2:]]
AFTER = [("不渴", "外微热") if p == ("不渴", "身微热") else p for p in PARTS]
# 腹痛限本条原词。正文及方后的两个微热读数默认分立。
AFTER[2] = ("腹中痛",)
CORE = tuple(SIGNS[:4])
TERMS = (*CORE, "胸中烦", "呕", "渴", "腹痛", "胁下痞硬", "心下悸", "小便不利", "身微热", "咳")
CASE97 = tuple(ROWS[486][9][9].split("&"))
POST = {"属阳明、以法治": ("服柴胡汤已", "服后渴"),
        "复与柴胡汤": ("柴胡汤病证", "下后", "柴胡证不罢"),
        "蒸蒸而振、复发热汗出而解": ("柴胡汤病证", "下后", "柴胡证不罢", "已复与柴胡汤"),
        "F支愈的附加条件": ("加减后温服", "微汗")}
ALIASES = {"不渴": ("渴", False), "不呕": ("呕", False), "腹中痛": ("腹痛", True)}
PRE = (*TERMS, "外微热", "伤寒五六日", "伤寒", "中风", "有柴胡证",
       *(k for k in CASE97 if k not in TERMS), "本渴", "饮水而呕")
LATE = tuple(dict.fromkeys(k for parts in POST.values() for k in parts))


def recorded(s, x):
    k, val = ALIASES.get(s, (s, True))
    return x.get(k) == val


def holds(parts, x):
    return all(recorded(s, x) for s in parts)


def sources():
    study = (ROOT / "formal/MedicalHarness/Studies/SH06C.lean").read_text(encoding="utf-8")
    outline = (ROOT / "formal/outline.tsv").read_text(encoding="utf-8").splitlines()
    for n, code in LINES.items():
        require(any(t.startswith(f"SH06C.{code}\tSH06C\t{n}\t") for t in outline)
                and f'⟨"SH06C", {n}, "{CORPUS[n-1]}"⟩' in study, ("原段与篇次", n))
    for n, rs in ROWS.items():
        for r in rs:
            require(CORPUS[n-1][int(r[1]):int(r[2])], ("空引文", n))
    require(CORPUS[480].endswith("或胸中煩而不嘔，或渴，或腹中痛，或脇下痞鞕，或心下悸、小便不利，或不渴、身有微熱，或欬者，小柴胡湯主之。")
            and CORPUS[481] == "小柴胡湯方" and CORPUS[483].startswith("右七味，" + METHOD)
            and CORPUS[485].endswith("服柴胡湯已，渴者屬陽明，以法治之。")
            and "本渴飲水而嘔者，柴胡不中與也" in CORPUS[487]
            and "有柴胡證，但見一證便是，不必悉具。" in CORPUS[496], "原句")
    require(CASE97 == ("血弱气尽", "腠理开", "邪入", "结于胁下", "往来寒热", "休作有时", "默默不欲饮食", "呕")
            and ROWS[486][10][9] == "服柴胡汤已&渴" and ROWS[497][0][9] == "有柴胡证"
            and ROWS[497][2][9].split("&") == list(POST["复与柴胡汤"])
            and ROWS[484][21][9] == "不渴&外微热&加减后温服&微汗", "承接")
    require([r[7] for r in ROWS[483] if r[6] == "列药"] == list(BASE), "七药")
    for k, v in BASE.items():
        require("，".join(r[7] for r in ROWS[483] if r[5] == k) == v, ("原方", k))
    require([r[7] for r in ROWS[484][:7]] ==
            ["七味", "一斗二升", "六升", "去滓", "三升", "一升", "日三服"], "工序")
    require(set(r[9] for r in ROWS[484][7:] if r[6] != "结果") ==
            {"&".join(p) for p in AFTER}, "七支")


def review(active, candidate, method=METHOD):
    """从分项重新投到各药位，逐条复查最终全方，不依赖执行顺序。"""
    touched, errors = set(), []
    if method != METHOD:
        errors.append("SH06C.33@2–7")
    for i, r in enumerate(ROWS[484], 1):
        if r[6] not in ("去药", "加药", "增量"):
            continue
        branch = CODES[AFTER.index(tuple(r[9].split("&")))]
        if branch not in active:
            continue
        s = r[7]
        if r[6] == "去药":
            k, good = s, s not in candidate
        elif r[6] == "增量":
            k, target = s.split("合前")
            good = candidate.get(k) == target
        else:
            k, good = s[:-2], candidate.get(s[:-2]) == s[-2:]
            require(s[-2:] in ("三两", "四两", "二两", "一枚", "半升"), s)
        touched.add(k)
        if not good:
            errors.append(f"SH06C.33@{i}")
    for k in (set(BASE) | set(candidate)) - touched:
        if k not in BASE or candidate.get(k) != BASE[k]:
            errors.append("原方药位：" + k)
    return sorted(errors)


def run(order, strict=False):
    out = BASE.copy()
    for code in order:
        for k, value in EDITS[code].items():
            if value is None:
                if strict and k not in out:
                    return None
                out.pop(k, None)
            else:
                out[k] = value
    return out


def clashes(active, strict=False):
    return [(i+j, k) for i, j in combinations(active, 2)
            for k in EDITS[i] if k in EDITS[j] and
            (EDITS[i][k] != EDITS[j][k] or (strict and EDITS[i][k] is None))]


def active_codes(parts, x):
    return "".join(i for i, p in zip(CODES, parts) if holds(p, x))


def assignments(keys, given):
    unknown = tuple(k for k in keys if k not in given)
    for bits in product((False, True), repeat=len(unknown)):
        yield dict(given, **dict(zip(unknown, bits)))


def single():
    """固定中风，枚举正文 13 项。柴胡证上下文另取有、无。"""
    totals = defaultdict(lambda: [0, 0, 0, 0])
    examples = {}
    for x in assignments(TERMS, {}):
        groups = [*(recorded(s, x) for s in CORE), *(holds(p, x) for p in PARTS)]
        case96 = all(groups[:3]) and any(groups[3:])
        case101 = any(groups[4:])
        atoms = [s for p in PARTS if len(p) > 1 for s in p]
        for name, seen in zip(SIGNS+atoms, groups + [recorded(s, x) for s in atoms]):
            if seen:
                a = totals[name]
                a[0] += 1
                a[1] += not case96
                a[2] += not case101
                a[3] += not all(groups[:4])
                if not case96:
                    examples.setdefault(name, [k for k in TERMS if x[k]])
    return {k: [*totals[k], examples[k]] for k in SIGNS+atoms}


def read(x, scope, roster):
    text, actions = active_codes(PARTS, x), active_codes(AFTER, x)
    head = [recorded(s, x) for s in CORE]
    tail = int(head[3]) + len(text)
    group = bool(text) if roster == "seven" else any(head) or bool(text)
    if roster == "four":
        group = any(head)
    context = recorded("中风", x) or recorded("伤寒五六日", x)
    context101 = context or recorded("伤寒", x)
    # 互斥属于方证读法，两个或支并见的病史仍留在解释域内。
    matches = all(head[:3]) and (tail == 1 if scope == "exclusive" else tail > 0)
    if scope == "fixed":
        matches = all(head)
    if scope == "loose":
        matches = any(head) or bool(text)
    return (context and matches, holds(CASE97, x), context101 and recorded("有柴胡证", x) and group,
            holds(("本渴", "饮水而呕"), x), actions)


def representatives(given, same):
    """每组先取联合读数的像，保留一份局部扩充。组间无共同坐标。"""
    groups = [
        (("伤寒五六日", "中风", "伤寒", "有柴胡证"),
         lambda x: (x["伤寒五六日"] or x["中风"], (x["中风"] or x["伤寒"]) and x["有柴胡证"])),
        ((*CORE[:3], "胸中烦", "呕", *(k for k in CASE97 if k not in TERMS)),
         lambda x: (all(x[k] for k in CORE[:3]), any(x[k] for k in CORE[:3]), holds(PARTS[0], x), holds(CASE97, x))),
        (("渴", "身微热", "外微热"), lambda x: (x["渴"], holds(PARTS[5], x), holds(AFTER[5], x))),
        (("心下悸", "小便不利"), lambda x: holds(PARTS[4], x)),
        (("本渴", "饮水而呕"), lambda x: x["本渴"] and x["饮水而呕"]),
        ((CORE[3], "腹痛", "胁下痞硬", "咳"), lambda x: tuple(x.values()))]
    require(sorted(k for keys, _ in groups for k in keys) == sorted(PRE), "输入分组")
    pools = []
    for keys, signature in groups:
        pool = {}
        for x in assignments(keys, {k: given[k] for k in keys if k in given}):
            if x.get("伤寒五六日") and not x["伤寒"]:
                continue
            if same and "身微热" in x and x["身微热"] != x["外微热"]:
                continue
            pool.setdefault(signature(x), x)
        pools.append(list(pool.values()))
    for cells in product(*pools):
        yield {k: v for c in cells for k, v in c.items()}


def alternatives(codes, mode):
    if mode == "split" and codes:
        return set(codes)
    return set() if clashes(codes, mode == "strict") else {codes or "原方"}


def verify(rows, given, scope, roster, same):
    """另取原文十四观察的完整赋值，与语境、病机、禁用条件逐一合查。"""
    def vectors(keys):
        return assignments(keys, {k: given[k] for k in keys if k in given})

    extra = ("血弱气尽", "腠理开", "邪入", "结于胁下", "休作有时")
    contexts = {(x["中风"] or x["伤寒五六日"], (x["中风"] or x["伤寒"]) and x["有柴胡证"])
                for x in vectors(("中风", "伤寒五六日", "伤寒", "有柴胡证"))
                if not x["伤寒五六日"] or x["伤寒"]}
    other = {all(x.values()) for x in vectors(extra)}
    bans = {all(x.values()) for x in vectors(("本渴", "饮水而呕"))}

    def values(x, ctx, has, mechanism, ban):
        a, b, c = x["胸中烦"] and not x["呕"], x["渴"], x["腹痛"]
        d, e = x["胁下痞硬"], x["心下悸"] and x["小便不利"]
        f, g = not b and x["身微热"], x["咳"]
        four = [x["往来寒热"], x["胸胁苦满"], x["默默不欲饮食"], x["心烦喜呕"]]
        seven = [a, b, c, d, e, f, g]
        main = all(four[:3]) and (four[3] or any(seven))
        if scope == "exclusive":
            main = all(four[:3]) and int(four[3]) + sum(seven) == 1
        elif scope == "fixed":
            main = all(four)
        elif scope == "loose":
            main = any(four + seven)
        one = any({"four": four, "seven": seven, "eleven": four + seven}[roster])
        signs = (a, b, c, d, e, not b and x["外微热"], g)
        acts = "".join(k for k, v in zip(CODES, signs) if v)
        return ctx and main, mechanism and x["呕"] and four[0] and four[2], has and one, ban, acts

    expected = set()
    for x in vectors((*TERMS, "外微热")):
        if same and x["身微热"] != x["外微热"]:
            continue
        for (ctx, has), mechanism, ban in product(contexts, other, bans):
            expected.add(values(x, ctx, has, mechanism, ban))
    require(set(rows) == expected, "前件投影未完整恢复")
    for key, x in rows.items():
        ctx, has = x["伤寒五六日"] or x["中风"], (x["伤寒"] or x["中风"]) and x["有柴胡证"]
        require(all(x[k] == v for k, v in given.items()) and set(x) == set(PRE)
                and (not same or x["身微热"] == x["外微热"]) and (not x["伤寒五六日"] or x["伤寒"])
                and values(x, ctx, has, all(x[k] for k in extra), x["本渴"] and x["饮水而呕"]) == key,
                ("病史证书不合", key))


def solve(given, scope="shared", mode="stack", roster="seven", same=False, bridge=False, attach=False):
    up = {k: v for k, v in given.items() if k in PRE}
    if same:
        for a, b in [("身微热", "外微热"), ("外微热", "身微热")]:
            if a in up:
                up.setdefault(b, up[a])
    rows = {}
    for x in representatives(up, same):
        key = read(x, scope, roster)
        rows.setdefault(key, x)
    verify(rows, up, scope, roster, same)
    if not rows:
        return {"无解": "同次读数不合，核伤寒五六日与伤寒、身微热与外微热", "输入": given}
    names = ["96方证", "97方证", "101一证", "98不中与", "方后条件"]
    direct = list(read(up, scope, roster))
    if scope == "exclusive" and direct[0]:
        # 只知有一支不能推出恰有一支。
        direct[0] = all(k[0] for k in rows)
    plans = {}
    records = []
    for (ok, alt, one, ban, codes), x in rows.items():
        options = set()
        reason = ""
        if not (ok or (attach and alt)):
            reason = "〔97〕仅到方名，未移用制本" if alt else "〔96〕〔97〕方证未触发"
        elif bridge and ban:
            reason = "同次同方试读，〔98〕禁用"
        else:
            options = alternatives(codes, mode)
            if not options:
                reason = clashes(codes, mode == "strict")
        for p in sorted(options):
            if p not in plans:
                edits = "" if p == "原方" else p
                out = run(edits)
                require(not review(edits, out), ("复查", p))
                plans[p] = out
        records.append({"读数": [ok, alt, one, ban, codes], "方案": sorted(options), "未通过": reason,
                        "见证中真项": sorted(k for k, v in x.items() if v)})
    late = {k: v for k, v in given.items() if k in LATE}
    post = {}
    for x in assignments(LATE, late):
        bits = tuple(holds(v, x) for v in POST.values())
        post.setdefault(bits, sorted(k for k, v in x.items() if v))
    return {"输入": given, "读法": [scope, mode, roster, same, bridge, attach], "服前列": list(PRE),
            "读数列": names, "明给触发": direct, "补全均触发": [all(row[i] for row in rows) for i in range(4)],
            "服前": records, "至少一解可取": plans, "各解共有": sorted(set.intersection(*(set(r["方案"]) for r in records))),
            "共用方后法": METHOD, "后诊列": list(LATE), "后诊读数列": list(POST),
            "后诊明给触发": [holds(p, late) for p in POST.values()],
            "后诊": [{"读数": list(k), "见证中真项": v} for k, v in post.items()]}


def check():
    """从原始药位和条件回代，检查所有重排、反向误加与服前后分离。"""
    feasible, strict, count = set(), set(), 0
    subsets = ["".join(xs) for n in range(8) for xs in combinations(CODES, n)]
    for codes in subsets:
        if "B" in codes and "F" in codes:
            continue
        answers, passes, repeated = set(), set(), set()
        for order in permutations(codes):
            count += 1
            candidate = run(order)
            answers.add(tuple(sorted(candidate.items())))
            passes.add(not review(codes, candidate))
            repeated.add(run(order, strict=True) is not None and not review(codes, candidate))
        valid = not clashes(codes)
        require(passes == {valid} and (len(answers) == 1) == valid and
                repeated == {not clashes(codes, True)}, ("次序或终值", codes))
        if valid:
            feasible.add(codes)
            out = run(codes)
            for k in out:
                require(review(codes, {s: a for s, a in out.items() if s != k}) and
                        review(codes, {**out, k: "异量"}), ("删味、改量未检出", codes, k))
            require(review(codes, {**out, "外加": "一两"}) and review(codes, out, METHOD.replace("去滓，", "")),
                    ("多味、工序未检出", codes))
        if not clashes(codes, True):
            strict.add(codes)
    records = set()
    scope_totals = defaultdict(int)
    for x in assignments((*TERMS, "外微热"), {"中风": True}):
        codes = active_codes(AFTER, x)
        records.add(codes)
        forms = [x[CORE[3]], *[holds(p, x) for p in PARTS]]
        require(("B" in codes) == x["渴"] and ("F" in codes) == (not x["渴"] and x["外微热"]), "渴否")
        for scope, guard in [("shared", all(x[t] for t in CORE[:3]) and any(forms)),
                             ("fixed", all(x[t] for t in CORE)),
                             ("loose", any(x[t] for t in CORE[:3]) or any(forms)),
                             ("exclusive", all(x[t] for t in CORE[:3]) and sum(forms) == 1)]:
            require(read(x, scope, "seven")[0] == guard, (scope, x))
            scope_totals[scope] += guard
    require(records == {s for s in subsets if not ("B" in s and "F" in s)}, "条件覆盖")
    require(len(feasible) == 72 and {"AB", "BG"}.isdisjoint(feasible) and {"A", "G", "B", "CE"} <= feasible,
            "最小冲突")
    require(Fraction(9, 2)-3 == Fraction(3, 2) and review("B", {**run("B"), "人参": "七两半"}), "合前量")
    probe = dict.fromkeys(["中风", *CORE[:3], "胸中烦", "渴", "有柴胡证"], True)
    probe["呕"] = False
    first = solve(probe)
    second = solve(dict(probe, 服柴胡汤已=True, 服后渴=True))
    require(first["服前"] == second["服前"] and first["后诊明给触发"][0] is False and
            second["后诊明给触发"][0] and not first["至少一解可取"] and
            solve(probe, mode="split")["各解共有"] == ["A", "B"] and
            not solve(probe, scope="exclusive")["至少一解可取"], "分支及后诊")
    require(not solve(dict(伤寒五六日=True, 伤寒=False)).get("服前") and
            not solve(dict(外微热=True, 身微热=False), same=True).get("服前"), "反向输入")
    full = {k: False for k in PRE}
    full.update(dict.fromkeys(CASE97, True))
    require(not solve(full)["至少一解可取"] and solve(full, attach=True)["各解共有"] == ["原方"],
            "〔97〕方名与制本")
    full.update(本渴=True, 饮水而呕=True)
    require(not solve(full, attach=True, bridge=True)["至少一解可取"], "〔98〕同次禁用")
    require(len(solve({})["至少一解可取"]) == len(feasible), "无预设输入整表")
    require([len(run(k)) for k in CODES] == [6, 7, 7, 7, 7, 7, 6] and
            len(run("CE")) == 8 and len(strict) == 27, "终方味数与去药前件")
    for k, group in POST.items():
        example = {s: True for s in group}
        require(holds(group, example) and all(not holds(group, {s: True for s in group if s != t})
                                              for t in group), ("后诊逐撤", k))
    for before, after in product((True, False), repeat=2):
        x = dict(渴=before, 服后渴=after, 服柴胡汤已=True)
        require(("B" in active_codes(AFTER, x)) == before and
                holds(POST["属阳明、以法治"], x) == after, "渴的时点")
    for p in PARTS:
        x = {ALIASES.get(s, (s, True))[0]: ALIASES.get(s, (s, True))[1] for s in p}
        x["中风"] = True
        require(not read(x, "shared", "seven")[2] and
                read(dict(x, 有柴胡证=True), "shared", "seven")[2], ("不得倒填柴胡证", p))
    return {"方后条件组": len(records), "全次序": count, "终值相容": len(feasible),
            "去药须在位": len(strict), "正文含外微热独立列": scope_totals, "逐候": single()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--yes", nargs="+", default=[])
    parser.add_argument("--no", nargs="+", default=[])
    parser.add_argument("--scope", choices=("shared", "exclusive", "fixed", "loose"), default="shared")
    parser.add_argument("--mode", choices=("stack", "split", "strict"), default="stack")
    parser.add_argument("--roster", choices=("seven", "four", "eleven"), default="seven")
    parser.add_argument("--same-fever", action="store_true")
    parser.add_argument("--bridge98", action="store_true")
    parser.add_argument("--attach97", action="store_true")
    args = parser.parse_args()
    sources()
    if args.check:
        print(json.dumps(check(), ensure_ascii=False))
        return
    given = {}
    for value, keys in [(True, args.yes), (False, args.no)]:
        for s in keys:
            k, positive = ALIASES.get(s, (s, True))
            if k not in PRE + LATE:
                parser.error("未收录的输入：" + s)
            val = value == positive
            if given.setdefault(k, val) != val:
                parser.error("同次相反记录：" + k)
    result = solve(given, args.scope, args.mode, args.roster, args.same_fever, args.bridge98, args.attach97)
    print(json.dumps(result, ensure_ascii=False))


if __name__ == "__main__":
    main()
