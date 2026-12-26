"""在同一组脉名、作用域和处置解释下接入脉书及不同部位、不同诊次的医案。
默认重取有据联合并逐型验算。只读本地底本、旧交付和已录医案，不联网。
"""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from itertools import product
from math import prod

from global_pulse_terms import CHI
import unified_external_cases as external
import unified_pulse as u
import unified_pulse_joint as j
import unified_pulse_tensor as tensor
import unified_tradition as tradition

check = u.check
A, B, C, F, N, T, D, E, I, P, X = (getattr(u, x) for x in u.COLUMNS)
ALL = u.ALL


def literature():
    lines = {key: (n, word, code) for key, n, word, code in external.records()}
    check(lines["S4"] == (6, "脈雖浮數無力", "BNP") and
          lines["S63"] == (97, "脈浮緊。身熱", "CTPR"), "许氏案变动")
    data = external.EVIDENCE
    for book, n, text in (("D", 25, "脈象尺弱，寸關浮緊而數。"), ("T", 303, "脈象浮緊而數。"),
                          ("T", 920, "脈浮緊而數。"), ("M", 230, "六脈浮緊而數"),
                          ("S", 6, "尺遲弱"), ("S", 6, "及六七日。尺脈方應。"),
                          ("S", 6, "未可發汗"), ("S", 97, "此證亦有不可汗者"),
                          ("J", 27, "脈浮而不緊"), ("J", 27, "實為太陰病"),
                          ("J", 98, "左三部不見浮象"), ("J", 106, "二人無汗，一人有汗"),
                          ("T", 72, "咽喉乾燥"), ("T", 716, "咽喉乾燥"),
                          ("T", 538, "咽痛乾燥")):
        check(any(text in q for q in data[book][n]), (book, n, text))


def external_columns(g, active, fixed, shared, roles, direct, pair):
    """把明否作字面输入。核对新增背景所有候选型都能在全表中扩充。
    反向包含由删去额外的事实、保留普通点或太阴点得到。"""
    mode, second = pair
    p, ids, _, _ = j.change(g, "direct" if direct else j.BINDINGS[pair])
    fields = dict(zip("ABCFNTIPX", [ids[k] for k in j.FIELDS + [j.BAN]]))
    person, tai = ids[j.TOPIC], ids["class", "SH", "太阴"]
    sweat = ids["observed", "perspiration"]
    k = {ids["class", "SH", "伤寒"], -sweat, ids["observed", "表实"]}
    if not direct:
        for n in range(25167, 25172):
            old, *rest = p["laws"][n]
            terms = ({"F" if mode == "F" else "A"} if n < 25170 else set(second))
            body = {person, *(fields[c] for c in terms)}
            if mode == "K":
                body |= k
            check(set(old) == body or mode == "F" or (mode, second) == ("K", "B"), n)
            p["laws"][n] = [sorted(body, key=abs), *rest]
    common = roles["ordinary"]
    off = ~(D | E) if mode == "K" else ALL
    jobs = (
        (roles["taiyin"] & A & ~T, [tai, -fields["T"]]),
        (common & ~F & T, [-fields["F"]]),
        (common & T & ~N, [-fields["N"]]),
        (common & off & (A | B & F & N), [sweat]),
        (common & B & F & N, [-sweat]),
        (roles["chi"] & ~N, [ids[CHI], -fields["N"]]),
    )
    inputs, reads = [], []
    for pool, claims in jobs:
        for z in u.index(pool):
            facts = {atom for ch, atom in fields.items() if z >> u.COLUMNS.index(ch) & 1}
            for within in ((False, True) if mode == "K" else (True,)):
                if j.encode(facts, fields, within, mode, second) != z:
                    continue
                if mode == "K" and within and sweat in claims:
                    continue
                guard = k if mode == "K" and within else set()
                inputs.append(sorted(fixed | {person} | set(claims) | facts | guard))
                reads.append((z, within))
    result = j.audit(p, active, inputs, fixed, shared)
    check(not result["bad"], "明否及汗出反向扩充失败")
    for model, (z, within) in zip(result["model"], reads):
        check(mode != "K" or within == (set(model) >= k), "限域错位")
        check(j.encode(set(model), fields, within, mode, second) == z, (z, "额外给证改变投影"))
    return len(inputs)


def global_tables():
    g = j.joined(j.load(j.DATA)["global"])
    active = g["profiles"]["joint"]["active"]
    fixed = set(g["joint_witness"]["profiles"]["joint"]["common_model"]["common"])
    shared = set(g["instantiation"]["shared_atoms"])
    required = j.expand(g, "joint")
    check((len(active), len(fixed), len(shared), len(required[0])) == (53382,34,40,10134),
          "本版联合表变化")
    out = {}
    for pair, direct in product(j.BINDINGS, (True, False)):
        r = j.projection(g, pair, direct, active, required, fixed, shared)
        j.exact_phase_masks(pair, direct, r)
        out[pair, direct] = r
        print("明否及汗出回填", pair, direct, external_columns(g, active, fixed, shared, r, direct, pair))
    return out


# 取法、部位未明时，穷举已肯定字项分配到诊位的全部等价关系。
# 组内同槽的项目一定同时，分到异槽的项目仍可在补全中再次同时出现。
def partitions(word):
    if not word:
        yield ()
        return
    for p in partitions(word[1:]):
        yield (word[0], *p)
        for i, y in enumerate(p):
            yield (word[0] + y, *p[:i], *p[i+1:])


def letters(word):
    z = ALL
    for c in word:
        z &= getattr(u, c)
    return z


WORDS = ("FNT", "CN", "CFNT")
GROUPS = {w: tuple(partitions(w)) for w in WORDS}
WIDTHS = ((2, 4), tuple(range(1, 7)), tuple(range(1, 7)), (6,))
PHASES = tuple(product((False, True), u.POST, (False, True)))
SETTLE = {"raw": ALL, "II": ALL, "PI": P | ~D, "IP": P | ~E, "PP": P | ~(D | E)}
GATES = (ALL, *tradition.common_masks().values(), ALL & ~(B & ~N | C & ~T |
         (F | B | C) & (N & ~B | T & ~C)))
# 顺序为不另求共同判据、允许任意、A⊆G⊆F、F⊆G。后两项并不等价。
BOOKS = (
    (ALL, F & N & T, B & T, B & F & N & T),
    (ALL, F & N & T, C & N, C & F & N & T),
    (ALL, C & ~A, C & F & T & ~A),
    (ALL, C & F & T, C & T & ~F),
)
EXAM4 = tuple(product(("", "B", "FN", "BFN"), (0, 1), (0, 1), range(3)))
EXAM63 = tuple(product(("", "C", "FT", "CFT"), (0, 1), (0, 1)))
EXAMJ = tuple(product((0, 1), repeat=2))


def xu4(word, align, apply, chi):
    # χ=0 只留原语，1 对齐尺迟，2 另取同息同位且数迟相斥。
    observed = letters(word) & (~N if chi == 2 else ALL)
    decision = (X if apply else ALL) & (~C | X if chi else ALL)
    return (observed & decision,) if align else (observed, decision)


def xu63(word, align, apply):
    observed, decision = letters(word), X if apply else ALL
    return (observed & decision,) if align else (observed, decision)


def jiang(cao, pattern):
    # “麻黄证”是本比较中的另一个判断。只在采用曹评时有明否。
    return (A & (~T & P if cao else ALL) & (~D if cao and pattern else ALL),)


GROUP_GATES = {w: tuple(tuple(letters(y) for y in p) for p in GROUPS[w]) for w in WORDS}
OPTIONS = (tuple(xu4(*e) for e in EXAM4), tuple(xu63(*e) for e in EXAM63),
           tuple(jiang(*e) for e in EXAMJ), ((F & N,), (F & N & X,)),
           *(tuple((y,) for y in choices) for choices in BOOKS))
PHASE_NEEDS = tuple((X & u.POST[p], X & (C if align else ALL), X & (A if dry else ALL))
                    for align, p, dry in PHASES)


def availability(pool, options):
    return u.mask(i for i, part in enumerate(options) if all(pool & y for y in part))


def slots(w, mask, widths):
    return sum(1 for l in widths for i in u.index(mask) if len(GROUPS[w][i]) <= l)


@lru_cache(None)
def group_total(masks):
    # 四案须选同一脉语读法。只计各位的相等型，左右可置换时不重复计数。
    return sum(prod(slots(w, m, widths) for widths in WIDTHS) for w, m in zip(WORDS, masks))


def check_groups():
    # 用所有带位置编号的给证重建分组，并和无标号分割逐一比对。
    for w, family in GROUPS.items():
        encoded = {tuple(next(j for j, block in enumerate(p) if a in block) for a in w)
                   for p in family}
        check(len(family) == len(encoded), w)
        for l in range(1, 7):
            anchored = set()
            for raw in product(range(l), repeat=len(w)):
                seen = list(dict.fromkeys(raw))
                anchored.add(tuple(seen.index(a) for a in raw))
            check(anchored == {p for p in encoded if max(p) < l}, (w, l))
    for z in range(64):
        a,b,c,f,n,t = (bool(z >> j & 1) for j in range(6))
        by_hand = any((not f or g) and b == (g and n) and c == (g and t) for g in (0, 1))
        check(by_hand == bool(GATES[3] >> z & 1), "浮域上界")


def survey():
    # 其余阳性段只试当次脉语，功效、用方、他人评论均不作为许可。
    # J92 两个时点保留各自段号。D25 只在四案中加入一次。
    result = {}
    for name, n, _, code in external.records():
        if name in ("S4","S63","J4","J14","J15","D25"):
            continue
        word = "".join(c for c in "ABCNT" if c in code)
        result[name + "/" + str(n)] = F & letters(word)
    check(len(result) == 42 and all(any(t & ~v == 0 for t in (A & F, B & F & N, C & F & T))
                                    for v in result.values()), "其余脉语须另求见证")
    return result


def mandatory(mode):
    off = ~(D | E) if mode == "K" else ALL
    # 同诊左右只投各自特征。共用 I、P、X 的扩充由 site_pool 核对。
    return {"紧而不数": T & ~N, "J14右": F & T, "J14左": T & ~F, "J15汗出": B & F & N & off,
            "J15无汗": B & F & N, "S12及J18": A & off, "T72及716": N & X}


@lru_cache(32768)
def site_pool(pool, qualified):
    # 同一位的原称、特征先配对。四案未给可汗或禁汗，另外找一份
    # 所有位置均能共用的判断。这个补全只作存在见证。
    marked = pool & I & P & ~X & (~(D | E) if qualified else ALL)
    check({z & 63 for z in u.index(pool)} == {z & 63 for z in u.index(marked)},
          "共同决定不能逐位补回")
    return marked


@lru_cache(32768)
def spectrum(pool, qualified):
    phases = availability(pool, PHASE_NEEDS)
    opts = tuple(availability(pool, v) for v in OPTIONS)
    marked = site_pool(pool, qualified)
    groups = tuple(availability(marked, GROUP_GATES[w]) for w in WORDS)
    return phases, opts, groups


def classic(panel, tables):
    mode, second, fwd, settle, gate = panel
    case = (mode, second, fwd if fwd != 4 else 1, False, "none", False)
    valid, req = tradition.projected(case, tables[(mode, second), settle == "raw"])
    valid &= SETTLE[settle] & GATES[gate]
    if fwd == 4:
        valid &= ~C | T
    return case, valid, req


def rows(panel, tables):
    case, valid, req = classic(panel, tables)
    for h, hits in u.exact_table(case, (valid, req)):
        signed, needs = u.signed(valid, req, u.FULL[h])
        for r in u.index(hits):
            shape = u.SHAPES[r]
            allow, zones = u.relation(shape)
            pool = signed & allow
            want = {**needs, **zones}
            trial = u.choose(pool, want)
            u.validate(case, u.FULL[h], shape, trial)
            check(all(m & pool & 1 << trial[k] for k,m in want.items()), "全表见证失配")
            yield h, r, pool, want


# 各行只对独立记录作交。直接把正、反要求代回相同的可用型集，另验全集的乘积编码。
def targets(mode, position):
    return {
        **mandatory(mode),
        "初诊": B & F & N, "S4": B & F & N & X,
        "S63": C & F & T & X, "J4": A & ~T & P,
        "T538": F & N, "周学海": B & F & N & T, "周学霆": C & F & N & T,
        "李氏": C & F & T & ~A, "沉位": C & T & (~F if position else F),
        **{tag: C & F & N & T for tag in ("D25", "T303", "T920", "M230")},
    }


def all_strong(opts, groups, pos):
    return (all(mask >> i & 1 for mask, i in zip(opts, (
        EXAM4.index(("BFN",1,1,1)), EXAM63.index(("CFT",1,1)), EXAMJ.index((1,0)),
        0, 3, 3, 2, 2 if pos else 1))) and
        bool(groups[2] >> GROUPS["CFNT"].index(("CFNT",)) & 1))


def maximal(values):
    return sorted(u.FULL[x] for x in values if not any(x != y and x & y == x for y in values))


def predicted(panel):
    """只从全称关系、诊次和脉位要求预测强给证的全部投影，另与逐型求解对照。"""
    mode, _, fwd, settle, gate = panel
    pos = fwd == 4
    phases = u.mask(i for i, (_, _, dry) in enumerate(PHASES)
                    if not (mode == "A" and settle == "PI" and dry))
    out = {}
    for h in u.TRUTHS:
        b,c,sep,left,right,wide,_,identical = (bool(h>>i & 1) for i in range(8))
        if c or (pos and (right or gate == 2)):
            continue
        if sep and (left or right or gate):
            continue
        if gate == 3 and not (left and (right or pos)):
            continue
        if wide != (mode == "F"):
            continue
        if settle == "raw" or (mode != "K" and (identical or settle[1] == "P")):
            continue
        if mode != "K" and settle == "PI" and (b or mode == "F"):
            continue
        for r,_,_ in u.GROUPS[h & 7]:
            bc,_,ac = u.SHAPES[r]
            if ac not in (3,4) or (pos and bc in (0,2)):
                continue
            out[h,r] = phases
    return out


def large_table(tables, dump=False):
    check_groups()
    survey()
    result = Counter()
    summary = Counter()
    signatures = set()
    frontier = {}
    classes = Counter()
    for panel in product(("A","K","F"), ("FN","B"), range(5), SETTLE, range(4)):
        mode, second, fwd, settle, gate = panel
        pos = fwd == 4
        fixed = mandatory(mode)
        strong = targets(mode, pos)
        classic_phases, full_phases, joint = {}, {}, {}
        for h,r,pool,need in rows(panel,tables):
            phases, opts, groups = spectrum(pool, mode == "K")
            size = u.count(phases)
            result["经典"] += size
            classic_phases[h] = classic_phases.get(h,0) | phases
            if fwd < 4 and gate == 0:
                result[settle, "原576"] += size
            test = all(pool & y for y in fixed.values())
            full = test and all_strong(opts, groups, pos)
            check(full == all(pool & y for y in strong.values()), "分组候选未覆盖直接法")
            if dump:
                print("记录", *panel, h, r, phases, int(test), *opts, *groups)
            if test:
                signatures.add((phases, opts, groups))
                result["各读法"] += size * prod(u.count(m) for m in opts) * group_total(groups)
            if full:
                joint[h,r] = phases
                check(pool & P and pool & ~P & ~X, "未记的后诊许可只剩一侧")
                if mode == "K" and (settle[1] == "P" or h & 128):
                    check(not pool & B & F & N & X & E, "S4 入域后未见冲突")
                full_phases[h] = full_phases.get(h,0) | phases
                result["强给证"] += size
                frontier.setdefault((fwd,gate,mode,settle),set()).add(h)
                if fwd in (3,4):
                    classes[fwd,gate,settle,"关系"] += size
                    summary[fwd, gate, mode, settle] += size
        hc = sum(map(u.count,classic_phases.values()))
        hf = sum(map(u.count,full_phases.values()))
        result["经典真值"] += hc
        result["强给证真值"] += hf
        if fwd < 4 and gate == 0:
            result[settle, "原576真值"] += hc
        if fwd in (3,4):
            check(joint == predicted(panel), ("条件还未穷尽", panel))
            classes[fwd,gate,settle,"真值"] += hf
            classes[fwd,gate,settle,"有解"] += u.count(0 if not full_phases else
                union(full_phases.values()))
    check(result["raw","原576真值"] == 7086 and result["II","原576真值"] == 29094,
          "未对回原联合表")
    space = prod(map(len,OPTIONS)) * group_total(tuple((1 << len(GROUPS[w]))-1 for w in WORDS))
    print("每背景外部选项数", space, "给证整组投影种类", len(signatures), "统计", dict(result))
    print("群组分割", GROUPS, "每个选项位数", list(map(len,OPTIONS)))
    print("各读法总格", space * 5 * 5 * 4 * 6 * len(PHASES) * 256 * 125)
    for fwd, gate in product((3,4), range(4)):
        print("强给证",fwd,gate, {s: tuple(classes[fwd,gate,s,z] for z in ("有解","真值","关系"))
              for s in SETTLE})
        print("按D关系数", [[summary[fwd,gate,y,s] for y in ("A","K","F")] for s in SETTLE])
    for fwd, gate in product((3,4), (0,1)):
        for mode in ("A","K","F"):
            print("极大", fwd, gate, mode, {s: maximal(frontier.get((fwd,gate,mode,s),set()))
                  for s in SETTLE})


def union(masks):
    bits = 0
    for v in masks:
        bits |= v
    return bits


def examples(tables, show=False):
    for mode, settle in (("A", "II"), ("K", "PP")):
        for fwd, sep in product((3,4), (True, False)):
            panel = (mode, "FN", fwd, settle, 0)
            post = ("BFN", 1)
            case, _, _ = classic(panel, tables)
            signs = ("+-+---+" if sep else "+--++-+" if fwd == 3 else "+--+--+") + (
                "+" if mode == "K" else "-")
            shape = (4 if sep else 3, 2, 3)
            pool, req = next((p, q) for h,r,p,q in rows(panel,tables)
                             if u.FULL[h] == signs and u.SHAPES[r] == shape)
            extra = targets(mode, fwd == 4)
            req.update(extra)
            req.update(survey())
            req.update({"49": X & B & F & N, "50": X & C, "83": X & A})
            req["S4后诊取许可"] = P
            req["S4后诊未取许可"] = ~P & ~X
            # 四组均取每个已定位置三项齐有，强于至少一处同见的试验。
            marked = site_pool(pool, mode == "K")
            for k in ("J14右", "J14左", "D25", "T303", "T920", "M230"):
                req[k] &= marked
            selected = u.choose(pool, req)
            check(all(v >= 0 and (1 << v) & pool & req[k] for k,v in selected.items()),
                  "联合见证不全")
            u.validate((*case[:3], True, *post), signs, shape, selected)
            # 四案同位读法下，两个相反候选对该点是不是 B 有必然相反的答案。
            q = pool & C & F & N & T
            check(q and not q & (B if sep else ~B), "原称不辨")
            cost = tensor.measure(pool)
            check(cost[0] == (8 if sep else 6) and cost[1] == 6 - int(sep) -
                  int(mode == "K" and fwd == 3), ("盒数变动", panel, cost))
            print("单一解释",panel,signs,shape,"普通型",u.count(pool),"保留域、隐域及切割",cost)
            if show:
                print("各项型编号", selected)
                check(selected["J92/803"] in u.index(pool) and selected["J92/805"] in u.index(pool),
                      "两诊未落实")
                for z in sorted(set(selected.values())):
                    print(z, "".join(c if z >> i & 1 else "." for i,c in enumerate(u.COLUMNS)))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rows", action="store_true", help="输出每一可行行的全部选项位集")
    parser.add_argument("--show", action="store_true", help="逐项输出八个完整实例和两种后诊补全")
    a = parser.parse_args()
    literature()
    tables = global_tables()
    large_table(tables, a.rows)
    examples(tables, a.show)


if __name__ == "__main__":
    main()
