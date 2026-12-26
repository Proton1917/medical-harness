"""只读重验。分开规范互斥、析取可选性和有向规则本身的肯否冲突。"""
from collections import Counter, defaultdict
from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path

from global_clinical import _eligible
from global_closure import accepted, consequences
from global_conflicts import legal, relevant
from global_document import load
from global_ledger import require
from global_math import BOOKS, CONFIGS
from global_named import joined
from global_solver_labels import _profile, _trace, _verify_profile, rows
from global_solver_options import _options, _structure
from global_solver_trials import _audit, _solve
from unified_readings import COORDS

DATA = Path(__file__).resolve().parents[2] / "data" / "medical-harness.json"
PERSON = 2503
WET = {55434, 55435, 55438}
OUTCOME = {721, PERSON, 33237, 33262, 33265, 33266, 35651, 39584}
MODAL = {"advised", "permitted", "forbidden", "required"}


def schema(p, name):
    """核对 NormFree.Scope 的实参。撤互斥时必须同步识别每个析取成员的同一阻挡项。"""
    laws, atoms = p["laws"], p["atoms"]
    active = list(accepted(laws, name))
    choices, _, blocks = _options(p, name, active, None)
    _, guards = _structure(p, active, choices, blocks)
    pairs = {}
    for j in active:
        body, h, kind, sources = laws[j]
        if "norms" not in sources:
            continue
        x, y = body
        if atoms[x][0] == "forbidden":
            x, y = y, x
        require(not h and kind == "integrity" and sources == {"norms": 15} and
                atoms[x][0] in ("advised", "permitted") and atoms[y] == ["forbidden", *atoms[x][1:]]
                and (x, y) not in pairs, ("互斥与语气错位", j))
        pairs[x, y] = j
    table = dict(blocks)
    for (x, y) in pairs:
        require(table.setdefault(x, y) == y and y not in blocks, "增补会改变另一项的阻挡条件")
    require(all(j in pairs.values() for j, _, _ in guards), "候选出现在独立前件中")
    grouped = {}
    for o in choices.values():
        if any(y > 0 for x, y in o["members"]):
            grouped[o["denial"]] = {pairs[x, y] for x, y in o["members"]}
        else:
            require(all(y == -x for x, y in o["members"]), "明否不符")
    require(len(pairs) == 70 and len(grouped) == (9 if name == "original" else 10), name)
    require(not any(a in blocks for a in (PERSON, -PERSON)), "受诊者是析取成员")
    return set(pairs.values()), grouped


def reduced(g, name, off, sync=None):
    """保留原编号。只把有不会被阻挡的候选的析取暂时移出，模型随后真补一项。"""
    p = g["program"]
    laws = p["laws"]
    ids = g["profiles"][name]["active"]
    norms, groups = schema(p, name)
    release = {j for j, js in groups.items() if (sync is None or j in sync) and js & off}
    require(off <= norms and ids == list(accepted(laws, name)), "更动越界")
    remove = off | release
    rules = laws.copy()
    for j in remove:
        rules[j] = [*laws[j][:3], {}]
    active = [j for j in ids if j not in remove]
    opts = [o for o in p["options"] if o["denial"] not in release]
    q = dict(p, laws=rules, options=opts)
    prof = dict(g["profiles"][name], active=active)
    scoped = dict(program=q, profiles={name: prof}, instantiation=g["instantiation"])
    rec = _profile(scoped, q, name)
    summary = _verify_profile(scoped, q, name, rec)
    domain = relevant(laws, ids)[0]
    require(domain == relevant(rules, active)[0], "外给域有变")
    sensitive = {"before", "time", "formulation"}
    shared = set(g["instantiation"]["shared_atoms"])
    sealed = set(rec["fixed"])
    for j in active:
        body, h = laws[j][:2]
        if h and p["atoms"][abs(h)][0] in sensitive:
            require(j == 53446 and p["atoms"][h] == ["before", "病", "中满"] and
                    ["before", "中满", "病"] not in p["atoms"], "补值改变时间或方本合法性")
        if summary["shared"]:
            if abs(h) in shared:
                require(h in sealed, ("闭包改变公共量", j))
            if any(abs(x) in shared for x in body):
                require(all(abs(x) in shared for x in body) and
                        (not sealed.issuperset(body) or h in sealed), "共用量有局部后继")
    require(all(abs(x) not in shared for x in domain), "外给触及公共量")
    for x in _options(p, name, ids, None)[2]:
        require(x not in shared and -x not in sealed and p["atoms"][x][0] not in sensitive,
                "析取补值干扰公共量、方本或时间")
    # 重建被释放的选择，逐模型回验全部未撤有向律、全部肯否及原量词。
    choices = _options(p, name, ids, None)[0].values()
    disabled = {frozenset(laws[j][0]) for j in off}
    lifted = []
    for model in rec["model"]:
        v = set(model)
        for o in choices:
            if o["trigger"] not in v:
                continue
            def usable(x, y):
                return y not in v or (o["denial"] in release and frozenset((x, y)) in disabled)
            if o["denial"] in release:
                x = next(x for x, y in o["members"] if frozenset((x, y)) in disabled)
                require(x not in shared, "改变共享量")
                v.add(x)
            require(any(x in v and usable(x, y) for x, y in o["members"]), "漏验析取成员")
        require(legal(p["atoms"], v), "时间、方本或明否不符")
        lifted.append(sorted(v))
    _audit(q, active, dict(inputs=rec["model"], model=lifted, bad=[]), name)
    print(name, "撤二元", len(off), "同步放开析取", len(release), summary, flush=True)
    return rec, q


def keys(rec, patient=False):
    keep = set(rec["patient"]) if patient else None
    return {tuple(x for x in xs if not patient or x != PERSON)
            for i, (xs, _, _) in enumerate(rows(rec)) if not patient or i in keep}


def columns(laws, cone, signed, seeds):
    """同一批所有输入同时求最小有向闭包。只在最后检查空结论和正反项，可见多条并行反证。"""
    n = len(seeds)
    init = defaultdict(lambda: bytearray((n+7)//8))
    for i, xs in enumerate(seeds):
        for x in xs:
            init[x][i//8] |= 1 << (i % 8)
    live = defaultdict(int, {x: int.from_bytes(col, "little") for x, col in init.items()})
    def hit(body):
        bits = live[body[0]]
        for x in body[1:]:
            bits &= live[x]
        return bits
    changed = True
    while changed:
        changed = False
        for j in cone:
            need, head = laws[j][:2]
            if head:
                new = hit(need) & ~live[head]
                if new:
                    live[head] |= new
                    changed = True
    reasons = {("对反", x): live[x] & live[-x] for x in signed}
    reasons.update({("拒绝", j): hit(laws[j][0]) for j in cone if not laws[j][1]})
    return {k: v for k, v in reasons.items() if v}


def audit_prior(g, pure, middle, show, list_signed=False):
    p = g["program"]
    laws = p["laws"]
    active = set(accepted(laws, "joint"))
    domain, signed, _, cone = relevant(laws, sorted(active))
    old = g["label_boundaries"]["profiles"]["joint"]
    norms, groups = schema(p, "joint")
    require((len(active), len(domain), len(rows(old)), len(old["patient"])) ==
            (53382, 20456, 208983, 67682), "旧表口径有变")
    smallest = {}
    for patient in (False, True):
        take = set(old["patient"]) if patient else None
        hard = keys(pure, patient)
        weak = keys(middle, patient)
        found, visible = set(), set()
        batches = []
        categories, overlaps, signatures = Counter(), Counter(), Counter()
        def scan():
            given = [(*xs, PERSON) if patient else xs for _, xs in batches]
            why = columns(laws, cone, signed, given)
            pos = [(k, bits.to_bytes((len(batches)+7)//8, "little")) for k, bits in why.items()]
            for k, (i, xs) in enumerate(batches):
                hits = [j for (mode, j), col in pos if mode == "拒绝" and col[k//8] >> (k%8) & 1]
                signed_hits = [x for (mode, x), col in pos if mode == "对反" and col[k//8] >> (k%8) & 1]
                pairs = norms.intersection(hits)
                alt = groups.keys() & set(hits)
                require((pairs or alt or signed_hits) and set(hits) == pairs | alt and
                        alt <= {11759} and bool(signed_hits) == (xs in hard) and
                        bool(alt or signed_hits) == (xs in weak), ("重算错位", i))
                if signed_hits:
                    found.add(xs)
                if signed_hits or alt:
                    visible.add(xs)
                elif not patient:
                    for j in pairs:
                        if j not in smallest or len(xs) < len(smallest[j][1]):
                            smallest[j] = (i, xs)
                require(len(pairs) <= 1 and not (alt and (signed_hits or pairs)), "原域有联合阻挡")
                category = "肯否" if signed_hits else "析取" if alt else "仅二元"
                categories[category] += 1
                overlaps[bool(signed_hits), bool(alt), bool(pairs)] += 1
                if not signed_hits:
                    signatures[tuple(sorted(pairs)), tuple(sorted(alt))] += 1
                if list_signed and signed_hits and not patient:
                    print("肯否原号", i, ",".join(map(str, xs)), ",".join(map(str, signed_hits)), sep="\t")
                if show == i or (signed_hits and pairs) or set(xs) in (WET, OUTCOME):
                    print("原号", i, "固定受诊者", patient, "输入", xs, "类别", category,
                          "同项肯否", signed_hits, "二元", sorted(pairs), "析取", sorted(alt))
            batches.clear()
        for i, (xs, path, _) in enumerate(rows(old)):
            if take is not None and i not in take:
                continue
            if not patient:
                require(set(xs) <= domain and legal(p["atoms"], set(xs)), ("旧输入越界", i))
                _trace(laws, active, xs, path)
            batches.append((i, tuple(x for x in xs if not patient or x != PERSON)))
            if len(batches) == 8192:
                scan()
        if batches:
            scan()
        require((len(signatures) == 49 and set(spec[0][0] for spec in signatures if spec[0]) ==
                 set(smallest)), "受诊者改变了可判别规范")
        if not patient:
            hidden = hard - found
            require((3289, -26891, 36412) in hidden and
                    rows(old)[79617][0] == [3289, 36412], "淋家示例改变")
            print("新显肯否按身份来源", {a: sum(a in xs for xs in hidden) for a in (36412,36414,36417)})
        print("原号分层 固定受诊者", patient, categories, "肯否、析取、二元并发", overlaps,
              "新显肯否", len(hard-found), "新显含析取", len(weak-visible),
              "规范阻断组合", len(signatures), "最多同时二元", max(len(v) for v, _ in signatures), flush=True)
    require(rows(old)[208791][1][-1] == 53711, "肠痈例旧路径改变")
    return smallest


def compare_books(p, core, fixed, original):
    """原分书筛选的并集；分开外给范围受限和单纯使用不同来源的推理律。"""
    laws = p["laws"]
    active = list(accepted(laws, "joint"))
    domain, signed, _, cone = relevant(laws, active)
    singles = {book: set(accepted(laws, "joint", {book})) for book in BOOKS}
    cover = set.union(*singles.values())
    require(cover <= set(active), "出现分书专用律")
    local = {book: relevant(laws, js)[0] for book, js in singles.items()}
    inputs = [tuple(xs) for xs, _, _ in rows(core)]
    relevant_ids = set().union(*map(set, inputs))
    seen = {x: sum(1 << i for i, xs in enumerate(inputs) if x in xs) for x in relevant_ids}
    require(relevant_ids <= domain, "分书对照含域外输入")
    whole = (1 << len(inputs)) - 1
    def bits(ids):
        why = columns(laws, [j for j in cone if j in ids], signed, inputs)
        out = 0
        for value in why.values():
            out |= value
        return out
    require(bits(set(active)) == whole, "残余反证重算不全")
    def count(x):
        return bin(x).count("1")
    first, raw = 0, 0
    for n in range(1, len(BOOKS)+1):
        have, given = 0, 0
        for names in combinations(BOOKS, n):
            js = set.union(*(singles[k] for k in names))
            ext = set.union(*(local[k] for k in names))
            hit = bits(js)
            counted = hit
            for x in relevant_ids - ext:
                counted &= ~seen[x]
            if n == 1:
                print("单书", names[0], "同域", count(hit), "限本书外给", count(counted))
            have |= counted
            given |= hit
        require(first & ~have == raw & ~given == 0, "增加来源丢失反证")
        print("最少分书数", n, "同域", count(given ^ raw),
              "限合并外给", count(have ^ first))
        first, raw = have, given
    print("七书筛选外", count(whole ^ raw), count(whole ^ first),
          "涉及的联合对应", [(j, list(laws[j][3])) for j in cone if j not in cover])
    def unions(vs):
        z = 0
        for x in vs:
            z |= x
        return z
    residual = sorted(set(cone) - cover)
    require(len(residual) == 6, "联合对应分母改变")
    masks = {}
    for n in range(len(residual) + 1):
        for chosen in combinations(residual, n):
            hit = bits(cover | set(chosen))
            require(all(masks[frozenset(chosen)-{x}] & ~hit == 0 for x in chosen), "逆转")
            masks[frozenset(chosen)] = hit
    signatures = {tuple(sorted(group)): count(hit & ~unions(masks[group-{x}] for x in group))
                  for group, hit in masks.items()}
    signatures = {key: n for key, n in signatures.items() if n}
    require(sum(signatures.values()) == len(inputs), "同一反证有多组极小对应，须去重")
    print("联合对应中各组首次阻断数", signatures, "合计", sum(signatures.values()))
    # 仍给完整原输入，不因分书而删去外来观察。单书的见证检验原表所有语气。
    p, laws = original, original["laws"]
    for book, target in (("NJ", 33264), ("SH", -33264)):
        singles[book] = set(accepted(laws, "joint", {book}))
        own = [j for j in singles[book] if laws[j][1]]
        # 仅考查受影响的例。其闭包不触发析取，故直接回代所有相关律即可。
        inputs0 = [sorted(OUTCOME | fixed)]
        facts = {v for v, indices in consequences(laws, own, inputs0)[0].items() if 0 in indices}
        require(target in facts and all(-x not in facts for x in facts)
                and legal(p["atoms"], facts), ("未实现分书判断", book))
        require(not any(set(laws[j][0]) <= facts and laws[j][1] not in facts for j in singles[book]),
                "分书律未全满足")
        require(all(o["trigger"] not in facts for o in p["options"] if o["source"].startswith(book)),
                "分书另有析取")
        print("预后分书", book, "强制", target, "见证大小", len(facts))


def check_examples(g):
    p = g["program"]
    a, laws = p["atoms"], p["laws"]
    fixed = set(g["clinical"]["profiles"]["joint"]["common"])
    for xs, ids, out in ((WET, (40020, 40018), 55436), (OUTCOME, (23322, 28030), 33264)):
        require(xs == set().union(*(laws[j][0] for j in ids)) and
                [laws[j][1] for j in ids] == [out, -out] and legal(a, xs), "原文前件或肯否改变")
        for nm in CONFIGS:
            active = list(accepted(laws, nm))
            require(set(ids) <= set(active) and xs <= relevant(laws, active)[0], "对照越界")
            common = set(g["label_boundaries"]["profiles"][nm]["fixed"])
            if nm == "joint":
                require(fixed == common and len(common) == 34, "共同量有变")
            def test(on, inputs):
                seeds = [sorted(v | common) for v in inputs]
                z = _solve(p, on, seeds, nm)
                _audit(p, on, dict(z, inputs=seeds), nm)
                require(all(not v or legal(a, set(v)) for v in z["model"]), "撤项见证不合法")
                return z["model"]
            m = test(active, [xs]+[xs-{z} for z in sorted(xs)])
            require(not m[0] and all(m[1:]), ("输入不极小", nm, xs))
            for j in ids:
                witness, = test([i for i in active if i != j], [xs])
                require(-laws[j][1] in witness, ("撤一律仍无解", nm, j))
        print("四配置逐一撤输入及任一推论", sorted(xs), ids, "通过")
    # 预后两条的对照。“虽发热”另给发热，分称仅按有据方向归入《难经》总称。
    active = list(accepted(laws, "joint"))
    domain = relevant(laws, active)[0]
    tests = [OUTCOME | {34120}, OUTCOME - {33237} | {33239},
             OUTCOME - {33262}, OUTCOME - {721}, OUTCOME - {39584}, WET - {55438}]
    require(a[34120] == ["observed", "fever"] and a[33239] == ["class", "NJ", "伤寒分称"] and
            all(s <= domain and legal(a, s) for s in tests), "预后设例改变")
    inputs = [sorted(fixed | s) for s in tests]
    z = _solve(p, active, inputs)
    _audit(p, active, dict(z, inputs=inputs))
    require([b["input"] for b in z["bad"]] == [0, 1] and
            all(["opposite", 33264] in b["reason"] for b in z["bad"]) and
            all(x in m for x, m in zip((-33264, -33264, 33264, -55436), z["model"][2:])),
            "预后加证或撤证变化")
    print("发热、伤寒分称的两项加证及四项撤证通过")
    require(a[55435] == ["observed", "中阳不虚"] and a[55438] == ["observed", "药伤"] and
            a[33262] == ["happened", "induced_sweating"], "时点或施术实参有误")
    return fixed


def sensitivity(g, core, q):
    p, laws = g["program"], g["program"]["laws"]
    ext, signed, targets, cone = relevant(q["laws"], list(accepted(q["laws"], "joint")))
    require(not any(p["atoms"][abs(x)][0] in MODAL for x in targets if x),
            "非规范冲突仍有规范前件，须另查")
    positions = set(cone)
    links = set(k.split("@")[0] for j in cone for k in laws[j][3])
    pending = g["open_models"]["cases"]
    scope = {x for key in COORDS for x in pending[key]["locations"]}
    refs = {j for k, record in g["citations"].items() if k.split("@")[0] in scope
            for j in record.get("laws", ())}
    require(not links.intersection(scope) and not any(k.endswith("."+src) or k.endswith("/"+src)
            for src in scope for k in links) and not refs & positions, "未决案与反证前提有牵连")
    require(not positions.intersection({27000, 27001, 37041, *range(25167, 25172)}), "后件依赖异读")
    from unified_joint_trials import Menu, ALL
    from unified_branches import variants
    menu = Menu(g)
    from unified_branches import BRIDGES
    require(len(BRIDGES) == 3 and len(ALL) == 16, "读法开关改变")
    for program in [menu.program(set()), menu.program(ALL)] + [
            variants(p, cheng, wu, pulse, mask)[0] for cheng in (0, 1) for wu in (0, 1) for pulse in range(3) for mask in (0, 7)]:
        on = list(accepted(program["laws"], "joint"))
        require(positions <= set(on) and all(program["laws"][j] == laws[j] for j in positions) and
                ext <= relevant(program["laws"], on)[0], "没有保持全部既有反证")
    print("肯否依赖", len(positions), "与十案位置、96组和16开关的改律均不相交。加律组核两端。")
    counts, joint = Counter(), []
    for i, (xs, path, _) in enumerate(rows(core)):
        known = set(xs) | {laws[j][1] for j in path}
        opposite = [a for a in signed if a in known and -a in known]
        require(len(opposite) == 1 and 0 not in known and set(path) <= positions, i)
        counts[opposite[0]] += 1
        if set(xs) in (WET, OUTCOME):
            joint.append((i, xs, path))
    print("每组取一条路径的有号冲突", sorted(counts.items()), "两例新号", joint)


def branches(g, groups, fixed):
    """规范律带来的原分支障碍能否在一个固定开关集下一并达到。"""
    p = g["program"]
    laws = p["laws"]
    active = list(accepted(laws, "joint"))
    cols, by_rule = _eligible(g, "joint")
    person = set.union(*by_rule.values())
    ids = {tuple(xs): i for i, xs in enumerate(p["inputs"])}
    fresh = {i: n+len(ids) for n, i in enumerate(cols)}
    seeds = [sorted(set(xs) | fixed) for xs in p["inputs"]]
    seeds.extend(sorted(set(p["inputs"][i]) | fixed | {PERSON}) for i in cols)
    paths = {j: ids[tuple(laws[j][0])] for j in active
             if laws[j][2] not in ("integrity", "detail", "bridge")}
    paths = {j: fresh[i] if j in person else i for j, i in paths.items()}
    required = {fresh.get(i, i) for i in g["profiles"]["joint"]["mandatory"].values()}
    switches = {53687, 53688}
    require((len(paths), len(required), len(person)) == (52456, 10134, 18364) and
            not any(js & switches for js in groups.values()), "分支范围或析取有变")
    shared = set(g["instantiation"]["shared_atoms"])
    for off in (set(), switches):
        kept = [j for j in active if j not in off]
        z = _solve(p, kept, seeds)
        _audit(p, kept, dict(z, inputs=seeds))
        models = z["model"]
        require(all(models[i] for i in required), "失去规定列")
        require(all(not v or {x for x in v if abs(x) in shared} == fixed for v in models), "变更共用量")
        for j, i in paths.items():
            if models[i]:
                require(set(laws[j][0]) <= set(models[i]) and laws[j][1] in models[i], j)
        dead = sorted(j for j, i in paths.items() if not models[i])
        require(dead == ([27001] if off else [27001, 38735, 46450]), "原支范围改变")
        for j, k in ((38735, 53688), (46450, 53687)):
            if off:
                require(set(laws[k][0]) <= set(models[paths[j]]), "不曾同真")
            else:
                reasons = next(b["reason"] for b in z["bad"] if b["input"] == paths[j])
                require(any(why == "denial" and rule == k for why, rule in reasons), "未触发所称互斥")
        print("规定列", len(required), "撤", sorted(off), "原支不可达", dead)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--row", type=int, help="按固定全部有据联合律的原号查三类，不用整组号")
    parser.add_argument("--list-signed", action="store_true", help="逐行列出完全不依赖规范互斥的原号、输入和肯否项")
    args = parser.parse_args()
    if args.row is not None:
        require(0 <= args.row < 208983, "原号越界")
    g = joined(load(DATA)["global"])
    p = g["program"]
    norms, groups = schema(p, "joint")
    require(groups[11759] == {53680, 53682}, "汗下可选项已变")
    pure, q = reduced(g, "joint", norms)
    mid, _ = reduced(g, "joint", norms, set())
    samples = audit_prior(g, pure, mid, args.row, args.list_signed)
    keep = norms - samples.keys()
    top, _ = reduced(g, "joint", set(samples))
    require(len(keep) == 22 and all(keys(top,t) == keys(pure,t) for t in (False, True)), "最大范围重算失败")
    free, _ = reduced(g, "joint", norms, {11759})
    require(all(keys(free,t) == keys(pure,t) for t in (False, True)) and
            groups[11759] <= set(samples), "其他析取存在独立阻挡")
    print("可保留", sorted(keep))
    print("其余每项的原输入证据", sorted((j, sample[0]) for j, sample in samples.items()))
    # 完整原表上的分书试验也保留原语气，避免结论只在撤项后才出现。
    fixed = check_examples(g)
    branches(g, groups, fixed)
    compare_books(q, pure, fixed, p)
    sensitivity(g, pure, q)
    hard = keys(pure)
    shared = hard.copy()
    for name in ("original", "adopted", "strict"):
        rec, _ = reduced(g, name, norms)
        other = keys(rec)
        print("与有据联合共用极小输入", name, len(hard & other))
        if name == "adopted":
            require(shared == other, "原读与采用的极小反证有差异")
        shared &= other
    print("四配置共有极小输入", len(shared))


if __name__ == "__main__":
    main()
