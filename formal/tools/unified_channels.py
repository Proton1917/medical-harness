"""从三篇的厥阴原句追到共存见证，分开检验篇内读数和跨篇同值。只读。"""
from argparse import ArgumentParser
from itertools import combinations, product
from pathlib import Path

from global_closure import accepted
from global_document import load
from global_ledger import require
from global_math import CONFIGS
from global_named import joined
from global_solver_trials import _audit, _solve
from global_witness import expand

ROOT = Path(__file__).resolve().parents[2]
ITEMS = {
    "SW21.51@6": ("血气形志", "厥陰常多血少氣", "多血少气"),
    "LS64.23@12": ("五音五味", "厥陰常多氣少血", "多气少血"),
    "LS78.8@9": ("九针论", "厥陰多血少氣", "多血"),
    "LS78.8@10": ("九针论", "厥陰多血少氣", "少气"),
}
FIELDS = ("blood_high", "qi_high")


def trace(g, research):
    """篇名限定义域。九针论两项各传一个分量，未传的位不能当作少。"""
    p = g["program"]
    atoms, laws = p["atoms"], p["laws"]
    trigger = atoms.index(["channel", "厥阴"])
    targets = [atoms.index(["common_amount", "厥阴", field]) for field in FIELDS]
    texts = (ROOT / "corpus" / "黄帝内经.txt").read_text(encoding="utf-8").splitlines()
    locs = {r["key"]: r for r in research["locations"]}
    heads, bridges, readings = set(), {}, {}
    for key, (chapter, raw, value) in ITEMS.items():
        loc = locs[key.split("@")[0]]
        item, = (x for x in loc["items"] if x["id"] == key)
        line = texts[loc["line"] - 1]
        require(loc["chapter"].startswith(chapter) and line == loc["text"]
                and item["quote"] == line[item["start"]:item["end"]]
                and raw in item["quote"] and item["subject"] == "厥阴" and item["object"] == value, key)
        ref = g["citations"][key]
        form = g["formulae"][ref["formula"]]
        args = form["args"]
        pair = [("多" + s in value) if s in value else None for s in "血气"]
        require(key not in g["parameters"] and form["predicate"] == "channel_amounts"
                and form["strength"] == "typical" and form["subject"] == atoms[trigger]
                and form["object"] == ["blood_qi", value] and args["context"] == chapter
                and args["channel"] == "厥阴" and [args.get(k) for k in FIELDS] == pair, key)
        direct, = ref["laws"]
        body, head, role, sites = laws[direct]
        require(body == [trigger] and role == "direct" and sites == {key: 15} and head > 0
                and atoms[head] == ["channel", chapter, "厥阴", *pair], (key, direct))
        heads.add(head)
        print(f"{key} “{raw}” 取{value}，{trigger} 经律 {direct} 得篇内原子 {head}")
        for field, target, high, term in zip(FIELDS, targets, pair, "血气"):
            if high is None:
                continue
            name = f"amount.厥阴.{chapter}.{field}"
            link = p["shared"][name]
            j = link["law"]
            signed = target if high else -target
            require(link["sites"] == [key] and link["configs"] == 1 << CONFIGS.index("strict")
                    and laws[j] == [[head], signed, "bridge", {"shared/" + name: link["configs"]}], name)
            readings[chapter] = readings.get(chapter, "") + ("多" if high else "少") + term
            bridges[j] = (chapter, signed)
            print(f"  仅强统一试验经律 {j} 推到共同量 {signed:+d}")
    require(len(heads) == 4 and len(bridges) == 6, "篇内记录或跨篇对应缺项")
    # 少阴另读只影响少阴，核对旧题两种读法中的厥阴行。
    for fid in ("X19.conflict", "X19.selection"):
        f, = (f for s in research["studies"] for f in s["findings"] if f["id"] == fid)
        row, = (r for r in f["data"]["常数"] if r["经名"] == "厥阴")
        require(row == {"经名": "厥阴", **readings}, fid)
    return trigger, targets, heads, bridges


def replay(g, trigger, targets, heads, bridges, reading, lean):
    witness = g["joint_witness"]["profiles"]["joint"]["common_model"]
    fixed, shared = set(witness["common"]), set(g["instantiation"]["shared_atoms"])
    if reading is None:
        label = "有据联合"
        ids, seeds, run = expand(g, "joint")
        inputs = seeds["inputs"]
        require(len(run["active"]) == witness["chosen_laws"] == 53382, "完整有据联合表")
    else:
        # 只沿用原表的共同量及规定列身份。候选的实例和模型按新表重新求解。
        label = "合读候选"
        g = reading["table"]
        ids, inputs = reading["required_ids"], reading["required"]
        active = g["profiles"]["joint"]["active"]
        require(reading["fixed"] == fixed and reading["shared"] == shared, "原共同量变化")
        run = dict(_solve(g["program"], active, inputs), active=active)
    p = g["program"]
    require(len(ids) == len(run["model"]) == len(inputs) == 10134 and ids == witness["columns"]
            and not run["bad"], ("规定列未全部实现", label))
    _audit(p, run["active"], dict(run, inputs=inputs))
    require(heads <= fixed and set(targets) <= shared and not any(abs(x) in targets for x in fixed)
            and all({a for a in row if abs(a) in shared} == fixed for row in run["model"]), "跨列共同量")
    col, = [i for i, seed in zip(ids, inputs) if trigger in seed]
    require(p["inputs"][col] == [trigger], "厥阴触发列")
    # 两种实际见于三篇的读数，另各取一次全表见证。共同量须同时补入每一列。
    blood, qi = targets
    blocks = [(dict(p, inputs=inputs), run, None)]
    for pair in ((blood, -qi), (-blood, qi)):
        rows = [sorted([*row, *pair]) for row in run["model"]]
        _audit(p, run["active"], dict(run, model=rows, inputs=inputs))
        if lean:
            blocks.append((dict(p, inputs=[[*row, *pair] for row in inputs]), dict(run, model=rows), None))
    print(f"{label} {len(run['active'])} 律、{len(ids)} 列全部回代。仅输入 {col} 直接给厥阴，"
          f"四项篇说在全部列共存，血、气共同量 {targets} 均未取值。")

    # 复算同一输入。补值只作模型试验，不当作可以直接给入的患者观察。
    values = [frozenset(k*x for k, x in zip(signs, targets) if k) for signs in product((0, 1, -1), repeat=2)]
    for cfg in (("joint", "strict") if reading is None else ("joint",)):
        profile = g["profiles"][cfg]
        active = list(accepted(p["laws"], cfg))
        require(active == profile["active"] and col in profile["mandatory"].values()
                and set(active).intersection(bridges) == (bridges.keys() if cfg == "strict" else set()), cfg)
        inputs = [[trigger, *sorted(v)] for v in values] if cfg == "joint" else [[trigger]]
        if cfg == "joint":
            inputs.extend([trigger, -x] for x in sorted(heads))
        trial = _solve(p, active, inputs, cfg)
        _audit(p, active, dict(trial, inputs=inputs), cfg)
        if cfg == "joint":
            require([r["reason"] for r in trial["bad"]] == [[["opposite", x]] for x in sorted(heads)]
                    and all(heads <= set(m) and {x for x in m if abs(x) in targets} == v
                    for m, v in zip(trial["model"], values)), "联合表中篇说与共同量混用")
            print("同列分别明否四个篇内原子，四次均冲突。")
            blocks.append((dict(p, inputs=inputs), dict(trial, active=active), None))
        else:
            bad, = trial["bad"]
            saved, = (r for r in profile["bad"] if r["input"] == col)
            expected = {("opposite", a) for a in targets}
            require(set(map(tuple, bad["reason"])) == set(map(tuple, saved["reason"])) == expected,
                    "强试验同列未复现血、气两项相反要求")
            print("强统一试验同列的血、气都同时要求多与少。")
    if lean:
        from unified_trees import replay as replay_blocks
        replay_blocks(blocks)
    return values


def selections(p, targets, bridges, values):
    """已验各列都有全部篇说。共同量若无其他读写，追加同一组值只需检查启用的桥。"""
    producers = set()
    for j, (body, head, *_) in enumerate(p["laws"]):
        require(all(abs(x) not in targets for x in body), ("共同量另有后继", j))
        if abs(head) in targets:
            producers.add(j)
    require(producers == bridges.keys(), "共同量另有来源")
    for opt in p["options"]:
        terms = [opt["trigger"], *(x for pair in opt["members"] for x in pair if x)]
        require(all(abs(x) not in targets for x in terms), "共同量涉及析取")
    # 各列的共同量同时替换。每项被选中的对应都必须保留其原书方向。
    ok, conflicts = {}, []
    for size in range(len(bridges)+1):
        for subset in combinations(sorted(bridges), size):
            required = {bridges[j][1] for j in subset}
            fits = [v for v in values if required <= v]
            if fits:
                ok[subset] = fits
            elif all(tuple(k for k in subset if k != j) in ok for j in subset):
                conflicts.append(subset)
    require(len(ok) == 25 and len(conflicts) == 4 and len(ok[()]) == 9
            and all(bridges[a][1] == -bridges[b][1] for a, b in conflicts), "逐桥撤项")
    print("不启用六条对应时，可跨全部列统一补多血少气、少血多气，也可两项均悬置。"
          "每项取正、取反或悬置共九种，悬置不等于少。")
    print(f"六条对应的 {2**len(bridges)} 个子集中可行 {len(ok)} 个。极小冲突律号", conflicts)
    print("仅在本表上加这六条也无解。")
    by_chapter = {}
    for j, (chapter, _) in bridges.items():
        by_chapter.setdefault(chapter, set()).add(j)
    whole = [k for k in ok if all(s.isdisjoint(k) or s.issubset(k) for s in by_chapter.values())]
    require(len(whole) == 5, "按篇成组")
    print(f"按篇同时启用血、气两项，共 {2**len(by_chapter)} 种选法，含空集可行 {len(whole)} 种。")
    for k in whole:
        if not k or any(set(k) < set(t) for t in whole):
            continue
        chapters = [name for name, group in by_chapter.items() if group.issubset(k)]
        v, = ok[k]
        reading = "".join(("多" if x in v else "少") + s for x, s in zip(targets, "血气"))
        print(f"按篇成组选取的极大范围　{'、'.join(chapters)}　{reading}")


def candidate(g, research, reading, *, lean=False):
    table = g if reading is None else reading["table"]
    trigger, targets, heads, bridges = trace(table, research)
    values = replay(g, trigger, targets, heads, bridges, reading, lean)
    selections(table["program"], targets, bridges, values)


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--lean", action="store_true", help="用 Lean 回放原共存列、两种补值和逐项反证")
    args = cli.parse_args()
    doc = load(ROOT / "data" / "medical-harness.json")
    candidate(joined(doc["global"]), doc["research"], None, lean=args.lean)


if __name__ == "__main__":
    main()
