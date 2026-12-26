"""读取正式完整表。仅在内存中替换有出处的前件或后件，逐配置核验。"""
from collections import Counter
from argparse import ArgumentParser
from itertools import product
from pathlib import Path

from global_closure import accepted, consequences
from global_clinical import _eligible
from global_conflicts import legal, relevant
from global_document import load
from global_ledger import require
from global_named import joined
from global_pulse_terms import I
from global_solver_labels import rows, _profile, _verify_profile
from global_solver_trials import _solve, _audit

DATA = Path(__file__).resolve().parents[2] / "data" / "medical-harness.json"
CHANGED = {27000, 27001, 37041, 25168, 25169, 25170, 25171}
# 固定同次同法。三条转用只是假设，不把两书同名方或建议与履行相混。
BRIDGES = ((35713, 34667), (53626, 34667), (44776, 38356))
TRACK = (38356, 33854, 34667, 35713)
CORES = (
    ({37778, -6434}, (53384,)),
    ({48724, 35505, 63806}, (37041, 46450, 53687)),
    ({2503, 3289, 48727}, (25168, 36068, 53688)),
)


def reviewed(g, p, active, topic):
    """逐步读回旧反证。改写不触及的旧证明可复用，其余按原输入复算。"""
    old = g["label_boundaries"]["profiles"]["joint"]
    keep = set(old["patient"])
    external = relevant(p["laws"], active)[0]
    examples, counts = [], Counter()
    table = rows(old)
    require((len(table), len(keep), old["topic"]) == (208983, 67682, topic), "旧反证边界变化")
    for i, (facts, proof, _) in enumerate(table):
        known = set(facts)
        require(known <= external and legal(p["atoms"], known), ("域外", i))
        for j in proof:
            b, h = p["laws"][j][:2]
            require(j in active and known.issuperset(b), ("旧证明错位", i, j))
            known.add(h)
        require(0 in known or any(-x in known for x in known), ("旧结论未冲突", i))
        hit = CHANGED.intersection(proof)
        if hit:
            require(i in keep and len(hit) == 1, ("改写证书范围变化", i))
            counts.update(hit)
            examples.append((i, set(facts)))
    require(counts == {25168: 382, 25170: 382, 37041: 383}, counts)
    return examples


def check(p, active, given, shared, fixed):
    result = _solve(p, active, given)
    _audit(p, active, dict(result, inputs=given))
    for m in result["model"]:
        if m:
            require({x for x in m if abs(x) in shared} == fixed, "试算改变共用量")
    return result["model"]


def variants(p, cheng, wu, pulse, mask, prune=False):
    laws = p["laws"].copy()
    atoms = p["atoms"] + [list(I), ["observed", "表实"]]
    indicated, excess = len(atoms) - 2, len(atoms) - 1
    require(all(a not in p["atoms"] for a in atoms[-2:]), "重用了错误原子")
    for j in CHANGED:
        body, head, role, refs = laws[j]
        require(role == "direct" and len(refs) == 1, ("替换牵动其他来源", j))
        if cheng and j in (27000, 27001):
            body = sorted([*body, 34810, 35215], key=abs)
        if (wu and j == 37041) or (pulse == 1 and j in (25168, 25170)):
            head = indicated
        if pulse == 2 and j in (25168, 25169, 25170, 25171):
            body = sorted([*body, 33836, -721, excess], key=abs)
        laws[j] = [body, head, role, refs]
    for bit, (source, target) in enumerate(BRIDGES):
        if mask & (1 << bit):
            laws.append([[source], target, "bridge", {"trial/" + str(source): 4}])
    active = [j for j in accepted(laws, "joint") if not (prune and j == 27001)]
    return dict(p, atoms=atoms, laws=laws), active


def priority(p, required, observed, paths, rows0, shared, fixed):
    """提升有条件的最终判断。回代原表所有其余规则，另验观察未全时禁令的两侧。"""
    trial, on = variants(p, 0, 1, 1, 0)
    ban = 33957
    # 只有这三条的语气改变。其余所有独立路径继续给出原来的后件。
    rules = (37041, 25168, 25170)
    laws = trial["laws"]
    offers = [(set(laws[j][0]), p["laws"][j][1]) for j in rules]
    positive = {head for _, head in offers}
    terminals = positive | {-x for x in positive}
    require(positive == {33854, 34667} and not (terminals & shared), "建议与许可位置改变")
    for j in on:
        body, head = laws[j][:2]
        if j in (53687, 53688):
            require(not head and set(body) == {ban, 33854 if j == 53687 else 34667}, "相斥条件改变")
        else:
            require(not (terminals & set(body)) and -head not in positive, ("判断进入其他规则", j))
    for opt in trial["options"]:
        require(opt["trigger"] not in terminals and
                all(not (terminals & set(pair)) for pair in opt["members"]), "影响了独立析取")
    controls = [sorted(fixed | {2503, 3289, x}) for x in (36411, 36412, 36414, 36417, 36423)]
    given = rows0 + controls
    require(all(terminals.isdisjoint(x) for x in given), "输入直接给了判断")
    baseline = check(p, on, given, shared, fixed)
    result = _solve(trial, on, given)
    _audit(trial, on, dict(result, inputs=given))
    live, _, _ = consequences(laws, on, given)
    promoted, pairs = [], []
    for k, m in enumerate(result["model"]):
        vals = set(m)
        targets = {h for b, h in offers if b <= vals}
        require(not vals or ((k in live[ban]) == (ban in vals) and
                targets == {h for b, h in offers if all(k in live[x] for x in b)}),
                "析取补值影响了试验中的禁令或指征")
        if ban not in vals:
            vals |= targets
        else:
            require(positive.isdisjoint(vals), "禁令与独立正律已冲突")
        require(all(h in vals or ban in vals for b, h in offers if b <= vals), "默认判断漏用")
        if baseline[k]:
            require(vals - {len(p["atoms"])} == set(baseline[k]), ("旧相容见证变化", k))
        pairs.extend((k, h) for h in targets)
        promoted.append(sorted(vals))
    _audit(trial, on, dict(result, model=promoted, inputs=given))
    require(all(promoted[k] for k in required) and
            [j for j, k in paths.items() if not promoted[k]] == [27001], "同次规定列或可达性变化")
    for k in range(len(rows0), len(given)):
        require(not baseline[k] and ban in promoted[k] and 34667 not in promoted[k], "邻条禁汗对照失败")
    # 只有前件已齐时，最终判断才在完整解释上等价于该禁令不成立。
    probes = [given[k]+[x] for k, _ in pairs for x in (ban, -ban)]
    choices = check(trial, on, probes, shared, fixed)
    # 对每个旧强制结论会变成未定的点，再查能否只增加原典里的观察就得到真实禁令。
    # 不把禁令本身作为观察，也不改病人与诊次。
    external = relevant(p["laws"], on)[0]
    unresolved = [(k, h) for n, (k, h) in enumerate(pairs) if (k in observed or k in required)
                  and baseline[k] and choices[2*n] and choices[2*n+1]]
    additions = [{35505, 63806}, {36411}, {36412}, {36414}, {36417}, {36423}]
    supersets = [sorted(set(given[k]) | extra) for extra in additions for k, h in unresolved]
    require(all(a <= external for a in additions) and all(h in baseline[k] for k, h in unresolved),
            "补证或原判断错位")
    expanded = check(trial, on, supersets, shared, fixed)
    after = consequences(laws, on, supersets)[0]
    width = len(unresolved)
    witnesses = [{j % width for j in range(i*width, (i+1)*width) if expanded[j] and j in after[ban]
                  and positive.isdisjoint(expanded[j]) and legal(p["atoms"], set(supersets[j]))}
                 for i in range(len(additions))]
    require(set.union(*witnesses) == set(range(width)), "补入原始观察后不能保留禁汗例")
    print("各组补证成功数", [Counter(unresolved[j][1] for j in hits) for hits in witnesses])
    restored = []
    for label, selected in [("规定", required), ("原分支列", observed)]:
        totals = Counter()
        for n, (k, h) in enumerate(pairs):
            if k not in selected:
                continue
            yes, no = choices[2*n:2*n+2]
            require(yes or no, "相容前件无法二分")
            totals[h, "排除" if not no else "必然" if not yes else "未定", h in promoted[k]] += 1
        print(label, "后件、全补全结论、未见禁令时的选定见证", totals)
        print("其中有可实现的禁汗扩展", sum(k in selected for k, h in unresolved))
        for h in sorted(positive):
            original = {k for k in selected if h in baseline[k]}
            layered = original - live[h]
            lost = {k for k, ans in unresolved if k in selected and ans == h}
            require(lost <= layered and all((k, h) in pairs for k in layered), "未定结论不属于原强制支持")
            print(h, "原支持、分层后失据、优先后仍未定", len(original), len(layered), len(lost))
            if selected is observed and h == 34667:
                restored = sorted(layered - lost)
    require(len(restored) == 3 and all(k in live[33854] and k in live[len(p["atoms"])] for k in restored),
            "恢复许可缺少宜汗或指征依据")
    tests = [given[k] + [ban] for k in restored]
    for omit in (None, 32328, 32441, 53687):
        kept = [j for j in on if j != omit]
        outcomes = check(trial, kept, tests, shared, fixed)
        success = [bool(m) for m in outcomes]
        expected = [omit == 53687 or (omit in (32328, 32441) and
                    set(laws[omit][0]) <= set(given[k])) for k in restored]
        require(success == expected, ("跨书依据改变", omit, success))
        print("恢复许可各列另加禁令，撤", omit, "可补全", success)
    print("恢复许可的原输入", [sorted(set(given[k])-fixed) for k in restored])
    deletions = [(k, x) for k in restored for x in sorted(set(given[k])-fixed-{2503, 3289})]
    models = check(trial, on, [sorted((set(given[k])-{x}) | {ban}) for k, x in deletions], shared, fixed)
    still_forced = [(k, x) for (k, x), m in zip(deletions, models) if not m]
    require(still_forced == [(restored[0], 34927), (restored[0], 36008)], ("撤一项后仍必然", still_forced))
    print("保留同人脉浮后逐撤", len(deletions), "仍排除禁令", still_forced)
    for i in (0, 1):
        print("补证未触发禁令或已无解",
              [(sorted(set(given[k])-fixed), bool(expanded[i*width+j]))
               for j, (k, h) in enumerate(unresolved)
               if j not in witnesses[i] and (i == 1 or h == 33854)])
    print("可撤回见证", len(required), len(observed), "旧相容列逐项保留，五处补禁汗条件后转禁")


def main(with_priority=False):
    g = joined(load(DATA)["global"])
    p = g["program"]
    clinical = g["clinical"]["profiles"]["joint"]
    profile = g["profiles"]["joint"]
    active = profile["active"]
    laws = p["laws"]
    required = set(profile["mandatory"].values())
    fixed = set(clinical["common"])
    shared = set(g["instantiation"]["shared_atoms"])
    topic = clinical["topic"]
    personal = set(clinical["columns"])
    require(active == list(accepted(laws, "joint")) and
            (len(active), len(required), len(personal), len(fixed), topic) == (53382, 10134, 10563, 34, 2503),
            "有据联合范围变化")
    require(fixed == set(g["instantiation"]["profiles"]["joint"]["shared"]["forced_or_selected"]),
            "共同量不一致")
    index = {tuple(xs): i for i, xs in enumerate(p["inputs"])}
    paths = {j: index[tuple(laws[j][0])] for j in active if laws[j][2] not in ("integrity", "detail", "bridge")}
    columns, branches = _eligible(g, "joint")
    people = set().union(*branches.values())
    require(len(paths) == 52456 and set(columns) == personal and len(people) == 18364, "分支范围变化")
    # 同样的前件可同时用于有人实参及没有人实参的律。两种输入分别送验。
    seeds = [set(x) for x in p["inputs"]]
    mapped = {i: len(seeds)+n for n, i in enumerate(columns)}
    seeds.extend(seeds[i] | {topic} for i in columns)
    paths = {j: mapped[i] if j in people else i for j, i in paths.items()}
    required = {mapped.get(i, i) for i in required}
    observed = set(paths.values())
    rows0 = [sorted(fixed | s) for s in seeds]
    if with_priority:
        return priority(p, required, observed, paths, rows0, shared, fixed)
    old = reviewed(g, p, set(active), topic)
    probes = {
        "咽干脉浮": {topic, 36411, 3289},
        "太阴咽干脉浮": {topic, 36411, 3289, 38066},
        "仅太阴咽干": {topic, 36411, 38066},
        "仅太阴脉浮": {topic, 3289, 38066},
        "金匮同诊汗多": set(laws[32405][0]) | {topic, 38031, 35787},
        "吴氏卷四": set(laws[44723][0]) | {topic},
        "金鉴加足": set(laws[38735][0]) | {topic, 33836, len(p["atoms"]) + 1},
    }
    for base, rules in CORES:
        require(not check(p, active, [sorted(base | fixed)], shared, fixed)[0], "原反证失败")
        require(all(check(p, active, [sorted((base - {x}) | fixed) for x in base], shared, fixed)), "撤证失败")
        for j in rules:
            require(check(p, [r for r in active if r != j], [sorted(base | fixed)], shared, fixed)[0],
                    ("撤律后仍无解", j))
        print("逐撤通过", sorted(base), rules, flush=True)
    old0 = [sorted(fixed | x) for _, x in old]
    old1 = [sorted(fixed | {topic} | x) for _, x in old]
    oldtests = old0 + old1 + [sorted(fixed | x) for x in probes.values()]
    print("成注 吴指征 脉读 转用 受阻 旧分支原后件失据 旧反例转可补(原/同人) "
          "规定列失据及分支列失据(猪方/宜汗/可汗/麻方) 另验冲突(按probes次序)", flush=True)
    summary = Counter()
    for n, (cheng, wu, pulse, mask) in enumerate(product(range(2), range(2), range(3), range(8))):
        trial, on = variants(p, cheng, wu, pulse, mask)
        lt = trial["laws"]
        extra = {j: sorted(set(lt[j][0]) | fixed | {topic})
                 for j in sorted(CHANGED) if lt[j][0] != laws[j][0]}
        require(set(extra) <= people, "限读改变主体")
        models = check(trial, on, rows0 + oldtests + list(extra.values()), shared, fixed)
        at = dict(zip(extra, range(len(rows0) + len(oldtests), len(models))))
        blocked = []
        for j, i in paths.items():
            m = models[at.get(j, i)]
            if not m:
                blocked.append(j)
            else:
                require(set(lt[j][0]) <= set(m) and lt[j][1] in m, ("未实际命中", j))
        require(all(models[i] for i in required), ("规定列失去模型", n))
        if not n:
            require(blocked == [27001, 38735, 46450], "未复现初表")
            original = models[:len(seeds)]
        lost = [j for j in sorted(CHANGED) if original[paths[j]] and laws[j][1] not in models[paths[j]]]
        gain = [sum(bool(m) for m in models[k:k+len(old)]) for k in (len(seeds), len(seeds) + len(old))]
        changes = [[sum(bool(original[i] and models[i] and h in original[i] and h not in models[i])
                        for i in ids) for h in TRACK] for ids in (required, observed)]
        start = len(seeds) + 2 * len(old)
        flags = "".join("0" if m else "1" for m in models[start:start+len(probes)])
        require(flags[1:4] == "100" and (flags[4] == "1") == bool(mask & 4)
                and 33854 in models[start+5], ("反例或独立路径变化", n, flags))
        expected = sorted([27001] + ([] if wu else [46450]) +
            ([38735] if pulse == 0 or mask & 2 or (pulse == 1 and mask & 1) else []))
        require(blocked == expected, ("有额外受阻或遗漏", n, blocked, expected))
        summary[tuple(blocked)] += 1
        print(cheng, wu, pulse, mask, blocked, lost, gain, changes, flags, flush=True)
        if (cheng, wu, pulse, mask) == (0, 1, 2, 0):
            _, reduced = variants(p, cheng, wu, pulse, mask, prune=True)
            again = check(trial, reduced, rows0 + oldtests + list(extra.values()), shared, fixed)
            require(again == models, "删除空支竟改变结论")
    print("96 组分布", summary)


def coverage():
    """固定无强制转用。为两类候选独立生成极小组、覆盖上界和逐撤见证。"""
    g = joined(load(DATA)["global"])
    p = g["program"]
    active = g["profiles"]["joint"]["active"]
    old = g["label_boundaries"]["profiles"]["joint"]
    domain = relevant(p["laws"], active)[0]
    require(len(domain) == 20456, "旧输入域变化")
    first = {}
    for pulse in (1, 2):
        trial, on = variants(p, 0, 1, pulse, 0)
        extra = len(p["atoms"]) + 1
        require(on == active and relevant(trial["laws"], on)[0] == domain | ({extra} if pulse == 2 else set()),
                "除明确试给表实外，外给域必须相同")
        rec = _profile(g, trial, "joint")
        print("新表核验", pulse, _verify_profile(g, trial, "joint", rec), flush=True)
        for personal in (False, True):
            def keys(record):
                ids = set(record["patient"]) if personal else None
                topic = record["topic"]
                for i, (xs, _, _) in enumerate(rows(record)):
                    if not personal or i in ids:
                        yield tuple(x for x in xs if not personal or x != topic)
            prior = set(keys(old))
            new = set(keys(rec))
            added = new - prior
            if pulse == 1:
                first[personal] = (prior - new, added)
            else:
                require((prior - new, {xs for xs in added if extra not in xs}) == first[personal],
                        "两种语义在原域的极小边界不同")
            print("同人", personal, "旧保留", len(prior & new), "旧解除", len(prior-new),
                  "原域新增", sum(extra not in xs for xs in added),
                  "含表实新增", sum(extra in xs for xs in added), flush=True)
            if personal:
                require((3289, 36411, 38066) in added and (3289, 36411) in prior-new,
                        "太阴病脉浮新增极小反例缺失")
            del prior, new, added
        del rec


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--coverage", action="store_true", help="另验两组候选的全部固定规则极小输入")
    group.add_argument("--priority", action="store_true", help="区分完整状态的禁令优先与缺证时的可撤回判断")
    args = parser.parse_args()
    if args.coverage:
        coverage()
    else:
        main(args.priority)
