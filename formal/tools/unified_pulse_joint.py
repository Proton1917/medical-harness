"""脉候的十一列型接入含命名续表的有据联合。全程只读，允许 I 的控制另列。
每个完整型只注入真项。假项通过模型投影检验，绝不把缺记变成负文字。
"""
from argparse import ArgumentParser
from pathlib import Path

from global_closure import accepted, consequences
from global_document import load
from global_named import joined
from global_program import TOPIC
from global_pulse_terms import BAN, I, P
from global_regions import change, FIELDS
from global_solver_options import _options
from global_solver_trials import _audit, _solve
from global_witness import expand
import unified_pulse as u

DATA = Path(__file__).resolve().parents[2] / "data" / "medical-harness.json"
BINDINGS = {(d,e): "qualified" if d == "K" else "named" if e == "B" else "components"
            for d in ("A", "K", "F") for e in ("FN", "B")}
LABELS = ("ordinary", "after", "chi", "dry", "taiyin", "warm", "both")
check = u.check


def audit(p, active, inputs, fixed, shared):
    trial = _solve(p, active, inputs)
    _audit(p, active, dict(trial, inputs=inputs))
    for m in trial["model"]:
        if m:
            check({x for x in m if abs(x) in shared} == fixed, "共用参数被改动")
    return trial


def encode(m, fields, scope, first, antecedent):
    named = {letter for letter, atom in fields.items() if atom in m}
    if scope and ("F" if first == "F" else "A") in named:
        named.add("D")
    if scope and set(antecedent) <= named:
        named.add("E")
    return sum(1 << j for j, key in enumerate(u.COLUMNS) if key in named)


def projection(g, pair, direct, active, required, fixed, shared, qualifier=7):
    """原表控制一律保留第51、52条的最终许可。比较列 D、E 不改写该控制的原规则。"""
    mode, second = pair
    proposed = BINDINGS[pair]
    reading = "direct" if direct else proposed
    p, ids, ctx, meta = change(g, reading)
    check(active == list(accepted(p["laws"], "joint")), "生效规则变化")
    check(len(_options(p, "joint", active, None)[0]) == 111, "真析取变化")
    expected = {"direct": [], "components": [25168, 25170], "named": [25168, 25170, 25171],
                "qualified": list(range(25167, 25172))}
    check([edit[1] for edit in meta["edits"]] == expected[reading], "改写越界")
    check(all(p["laws"][j][1] == ids[P if direct else I] for j in (25168, 25170)),
          "第51、52条可的口径有误")
    fields = dict(zip("ABCFNTIPX", [ids[k] for k in FIELDS + [BAN]]))
    topic = ids[TOPIC]
    check(all(row[0] == topic for row in ctx[:4]), "脉候背景错位")
    k = {ids["class", "SH", "伤寒"], -ids["observed", "perspiration"], ids["observed", "表实"]}
    if not direct and mode == "F":
        # 试设 D=F，整体改写第51条三项的前件。原表控制不作改写。
        for j in (25167,25168,25169):
            body, *rest = p["laws"][j]
            check(set(body) == {topic, fields["A"]}, ("第51条范围",j))
            p["laws"][j] = [[topic, fields["F"]], *rest]
    if not direct and mode == "K" and second == "B":
        for j in (25170,25171):
            body, *rest = p["laws"][j]
            check(set(body) == k | {topic,fields["F"],fields["N"]}, ("第52条范围",j))
            p["laws"][j] = [sorted(k | {topic,fields["B"]}, key=abs), *rest]
    if qualifier != 7:
        check(mode == "K" and not direct and qualifier, "invalid scope")
        order = [ids["class","SH","伤寒"], -ids["observed","perspiration"], ids["observed","表实"]]
        remove = {a for j,a in enumerate(order) if not qualifier >> j & 1}
        for j in expected[reading]:
            row = p["laws"][j]
            check(k <= set(row[0]), "scope mismatch")
            p["laws"][j] = [[a for a in row[0] if a not in remove],*row[1:]]
        k -= remove
    tai, warm = ids["class", "SH", "太阴"], ids["class", "WB", "温病"]
    extra = {key: set(row) - (set(ctx[0]) - {topic}) for key, row in zip(LABELS, ctx[:4])}
    extra.update(taiyin={topic, tai}, warm={topic, warm}, both={topic, tai, warm})
    # 补齐原有规定列。所有旧规定均在同一套解释下求解，不能只核新设例。
    columns, select, old = required
    prior = [sorted(fixed | set(row)) for row in select["inputs"]]
    assigned = audit(p, active, prior, fixed, shared)
    check(not assigned["bad"], "规定列不相容")
    nontrivial = set()
    persons = 0
    for n, row, model, original in zip(columns, prior, assigned["model"], old["model"]):
        check((topic in row) == (topic in model) == (topic in original), ("人域变化", n))
        if topic not in row:
            continue
        persons += 1
        # 无脉名、无特征、无许可的点只可能多一项 X，所有全称及外延形状都不受影响。
        if not set(model).isdisjoint(set(fields.values()) - {ids[BAN]}):
            extra[str(n)] = set(row)
            nontrivial.add(str(n))
    check(persons == 3960 and len(nontrivial) == 4, ("规定点变动", persons, nontrivial))
    check({ids[FIELDS[3]], ids[FIELDS[5]], ids["observed","perspiration"], ids["observed","咽燥"]} <= extra["11669"]
          and ids["observed","咽喉干燥"] not in extra["11669"], "221")
    extra["dropF"] = extra["11669"] - {ids[FIELDS[3]]}
    extra["dropSweat"] = extra["11669"] - {ids["observed","perspiration"]}
    extra["221dry"] = extra["11669"] | extra["dry"]
    check(all(ids["observed", "表实"] != p["laws"][j][1] for j in active), "表实出现额外来源")
    # 每一点按所有与本次条件相符的完整型补全。表实是本轮新增的条件，K 未定可取两侧。
    signature = (mode, second, 0, True, "none", False)
    universe, _ = u.background(signature)
    inputs, lookup = [], {}
    records = []
    for name, facts in extra.items():
        for z in u.index(universe):
            for within in ((True, False) if mode == "K" else (True,)):
                true = {fields[key] for j, key in enumerate(u.COLUMNS) if key in fields and z >> j & 1}
                if encode(true, fields, within, mode, second) != z:
                    continue
                row = tuple(sorted(fixed | facts | true | (k if mode == "K" and within else set())))
                if row not in lookup:
                    lookup[row] = len(inputs)
                    inputs.append(list(row))
                records.append((name, z, within, lookup[row]))
    tests = audit(p, active, inputs, fixed, shared)
    # 真析取可以给附加事实。若其见证恰好改变目标型，只在无析取的有向闭包已
    # 强制改变时才排除，否则不能用任取的一项判不可能。
    closure, _, errors = consequences(p["laws"], active, inputs)
    check(set(errors) == {x["input"] for x in tests["bad"]}, "反证与闭包不一致")
    result = dict.fromkeys(extra, 0)
    for name, z, within, i in records:
        if i in errors:
            continue
        model = set(tests["model"][i])
        check(mode != "K" or (model >= k) == within, "限域读法变动")
        if encode(model, fields, within, mode, second) == z:
            result[name] |= 1 << z
        else:
            forced = {a for a in fields.values() if i in closure[a]}
            check(encode(forced, fields, within, mode, second) != z, "析取任取造成伪排除")
    check(result["221dry"] == (result["11669"] & u.X), "221 dry mismatch")
    print(pair, reading, qualifier, "规定列", len(prior), "送入", len(inputs),
          "可行型", {k: u.count(v) for k,v in result.items()})
    return result


def compare(pools, detailed):
    for name, (case, _, _) in u.PRIOR.items():
        answers = [dict(u.exact_table(case))]
        mode = case[:2]
        local, req = u.background(case)
        base = answers[0]
        for direct in (True, False):
            pools0 = pools[mode, direct]
            needs = dict(req)
            for role, phase in (("49","after"), ("50","chi"), ("83","dry")):
                needs[role] &= pools0[phase]
            needs.update((n, cells) for n, cells in pools0.items() if n.isdigit())
            table = u.exact_table(case, (local & pools0["ordinary"], needs))
            check(all(v & ~base[h] == 0 for h,v in table), ("联合表扩大局部可行域", name))
            if not direct:
                expected = tuple((h,hits) for h,hits in base.items() if mode[0] != "K" or (h & 64))
                check(expected == table, ("additional joint restriction", name))
            stats = u.summarize(table)
            answers.append(dict(table))
            print(name, "原表" if direct else "试读", "普通型/第49/50/83条见证型",
                  [u.count(local & cells) for cells in (pools0["ordinary"], needs["49"], needs["50"], needs["83"])],
                  "正空/联立/正反空/联立/全指定", stats[:5], "完全同表", table == tuple(base.items()))
            if detailed == name:
                for role, cells in needs.items():
                    print("要求",role,list(u.index(local & cells)))
                for role, cells in pools0.items():
                    print(role, list(u.index(local & cells)))


        earlier, actual, alternative = answers
        for label, origin, target in (("局部到全表试读", earlier, alternative),
                                      ("全表试读到原表", alternative, actual)):
            source = u.mask(origin)
            final = u.mask(target)
            losses = [s for s,m in u.TESTS.items() if source & m and not final & m]
            shortest = min((8-s.count(".") for s in losses), default=None)
            shortest_signs = [s for s in losses if 8-s.count(".") == shortest]
            for s in shortest_signs:
                for j, v in enumerate(s):
                    if v != ".":
                        check(final & u.TESTS[s[:j]+"."+s[j+1:]], ("撤项",s,j))
            print(name, label, "最少指定假设", shortest_signs)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--show", choices=list(u.PRIOR))
    args = parser.parse_args()
    g = joined(load(DATA)["global"])
    active = g["profiles"]["joint"]["active"]
    check(len(active) == 53382, "应为含命名续表的完整有据联合")
    fixed = set(g["joint_witness"]["profiles"]["joint"]["common_model"]["common"])
    shared = set(g["instantiation"]["shared_atoms"])
    required = expand(g, "joint")
    check((len(fixed), len(shared), len(required[0])) == (34,40,10134), "公共量或规定输入变化")
    pools = {(mode, direct): projection(g, mode, direct, active, required, fixed, shared)
             for mode in BINDINGS for direct in (True, False)}
    for (mode,direct), table in pools.items():
        exact_phase_masks(mode, direct, table)
    compare(pools, args.show)
    boundary(g, active, fixed, shared)
    cross_product(pools)
    qualified = u.PRIOR["qualified"][0]
    local, needs = u.background(qualified)
    baseline = u.exact_table(qualified)
    for mask in range(1, 8):
        q = pools[("K","FN"), False] if mask == 7 else projection(g, ("K","FN"), False, active, required, fixed, shared, mask)
        exact_phase_masks(("K","FN"), False, q)
        req = dict(needs)
        for n,cells in q.items():
            if n.isdigit():
                req[n] = cells
        restriction = u.exact_table(qualified, (local,req))
        check(restriction == tuple((h,r) for h,r in baseline if not mask & 2 or h & 64),
              ("scope restriction",mask))
        check(bool(q["11669"] & u.D) == (not mask & 2), ("221",mask))
        for drop in ("dropF","dropSweat"):
            withdrawn = u.exact_table(qualified, (local,dict(req, **{"11669":q[drop]})))
            check(any(h & 32 for h,_ in withdrawn), ("H6 withdrawal",mask,drop))
        print("限域条件组合", mask, u.summarize(restriction)[:5])


def exact_phase_masks(mode, direct, pools):
    signature = (*mode, 0, True, "none", False)
    local = u.background(signature)[0]
    raw = local & ~((u.A | u.F & u.N) & ~u.P) if direct else local
    check(pools["ordinary"] == raw, "全表尚有未解释的普通型差异")
    for key in ("after", "dry", "warm"):
        check(pools[key] == raw & u.X, ("禁令投影不同", key))
    check(pools["chi"] == raw & ~(u.C & ~u.X), "尺迟投影不同")
    check(pools["taiyin"] == raw & ~(u.A & ~u.P), "太阴许可投影不同")
    check(pools["both"] == pools["taiyin"] & u.X, "两家另有排除")


def boundary(g, active, fixed, shared):
    # 独立于 H 试验。固定受诊者，在三项输入上检查所有子集及反证的全部撤项。
    for reading in ("direct", "components", "named", "qualified"):
        p, ids, _, _ = change(g, reading)
        a, tai, warm = ids[FIELDS[0]], ids["class","SH","太阴"], ids["class","WB","温病"]
        topic, pr, ban = ids[TOPIC], ids[P], ids[BAN]
        check(p["laws"][27331][:2] == [[a,tai],pr] and
              p["laws"][36068][:2] == [[warm],ban] and
              p["laws"][53688][:2] == [[ban,pr],0], "三条出处不匹配")
        test = [sorted(fixed | {topic} | {v for j,v in enumerate((a,tai,warm)) if mask >> j & 1})
                for mask in range(8)]
        # 脉浮、仲景太阴两项兼有时，重验桂枝汤建议是否由两个输入强制。
        rx = ids["advised","prescribe","guizhi"]
        test.extend([sorted([*test[m],-rx]) for m in (1,3)])
        decision = audit(p, active, test, fixed, shared)
        failed = {row["input"] for row in decision["bad"]}
        check(failed == ({5,7,9} if reading == "direct" else {7,9}), (reading,failed))
        if reading == "direct":
            atoms = [ids[k] for k in FIELDS+[BAN]]
            models = [set(m) for m in decision["model"]]
            check(set(atoms).intersection(models[1]) == set(atoms).intersection(models[3]) and
                  rx not in models[1] and rx in models[3], "同型不能区分的处方对照失效")
        print("三项材料", reading, "无解掩码", sorted(failed - {9}))
    # 指征读法下，三条中的任何一条撤去都须可补全。
    p, ids, _, _ = change(g, "components")
    for drop in (27331,36068,53688):
        reduced = [j for j in active if j != drop]
        check(audit(p, reduced, [test[7]], fixed, shared)["model"][0], ("撤律未恢复", drop))


def cross_product(pools):
    for direct in (True,False):
        total = [0] * 5
        count = 0
        for case in u.CASES:
            mode = case[:2]
            roles = pools[mode,direct]
            local, req = u.background(case)
            current = local & roles["ordinary"]
            req.update((n,w) for n,w in roles.items() if n.isdigit())
            for k, name in (("49","after"),("50","chi"),("83","dry")):
                req[k] &= roles[name]
            table = u.exact_table(case,(current,req))
            baseline = u.exact_table(case)
            if not direct:
                check(table == tuple((h,w) for h,w in baseline if mode[0] != "K" or h & 64),
                      ("试读差异",case))
            else:
                expected = u.exact_table(case, (local & ~((u.A | u.F & u.N) & ~u.P),u.background(case)[1]))
                check(table == tuple((h,w) for h,w in expected if mode[0] != "K" or h & 64),
                      ("原表另有排除",case))
            for i,x in enumerate(u.summarize(table)[:5]):
                total[i] += x
            count += 1
        print("交叉背景", "原表" if direct else "试读", count, total)


if __name__ == "__main__":
    main()
