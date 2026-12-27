"""核对合读表的共同赋值、分支与受诊者延拓。--glue 改查七分书的精确拼合。"""
from argparse import ArgumentParser
from collections import ChainMap
from io import StringIO
from itertools import chain
import os
import subprocess
from tempfile import TemporaryDirectory

from global_clinical import PRIMARY, _eligible
from global_closure import accepted
from global_ledger import require
from global_named import joined
from global_program import ordered_codes
from global_replay import emit
from global_solver_options import _options, _structure
from global_solver_trials import _solve, _audit
from lookup import read_document
from outline import FORMAL
from unified_reading import build


def _original_inputs(g, reading, laws):
    """按原分支出处重取证据，另保留非生效分支的旧输入和具名设例。"""
    p = g["program"]
    aligned = {}
    for j in reading["mapping"]:
        before, after = tuple(p["laws"][j][0]), laws[j][0]
        require(aligned.setdefault(before, after) == after, ("同一输入的所指不一", j))
    terms = {a for a, _ in reading["slots"]}
    rows = []
    for i, xs in enumerate(p["inputs"]):
        ys = aligned.get(tuple(xs), xs)
        if any(abs(a) in terms for a in ys):
            # 原读和按月设例都以脾旺、不受肝邪为条件，不引入心本脏的判断。
            require({5039, 40564, -40565} <= set(xs) and {40562, 40566} & set(map(abs, xs)),
                    ("无原分支可定所指", i, xs))
            ys = [-reading["slots"][40565, "脾受肝之邪"] if a == -40565 else a for a in xs]
        require(not terms.intersection(map(abs, ys)), ("旧受事漏换", i))
        rows.append(ys)
    return rows


def _columns(g, reading, laws, active):
    """先按原来源核对各规定列。只对证据完全相同的存在问题复用一份见证。"""
    profile = g["profiles"]["joint"]
    clinical = g["clinical"]["profiles"]["joint"]
    shared = g["instantiation"]["profiles"]["joint"]["shared"]
    fixed, topic = reading["fixed"], reading["topic"]
    require(shared["extension"] and fixed == set(shared["forced_or_selected"]) ==
            set(clinical["common"]) == set(g["joint_witness"]["profiles"]["joint"]["common_model"]["common"])
            and reading["shared"] == set(g["instantiation"]["shared_atoms"]), "原表的共同量不一致")
    cols, groups = _eligible(g, "joint")
    require(cols == clinical["columns"] and topic == clinical["topic"] and
            reading["people"] == set().union(*groups.values()), "受诊者作用范围改变")
    ids = sorted(set(profile["mandatory"].values()))
    require(ids == reading["required_ids"] and len(ids) == len(reading["required"]), "规定列未逐一重现")
    index = {}

    def add(values):
        key = tuple(sorted(fixed.union(values)))
        return index.setdefault(key, len(index))

    original = _original_inputs(g, reading, laws)
    inputs = {i: add(xs) for i, xs in enumerate(original)}
    visits = {i: add([topic, *original[i]]) for i in cols}
    required = {}
    for i, row in zip(ids, reading["required"]):
        need = fixed.union(original[i])
        if i in groups:
            need.add(topic)
        require(ordered_codes(need) == tuple(row), ("规定列遗漏或改题", i))
        required[i] = visits.get(i, inputs[i])

    # 逐律使用改写后的前件，另按原有分项实参取得须给同人条件的律。
    raw = {j: add(laws[j][0]) for j in active if laws[j][2] in PRIMARY}
    require(set(raw) == {j for j in profile["active"] if g["program"]["laws"][j][2] in PRIMARY}
            and len(raw) == profile["branches"], "原分支覆盖变化")
    personal = {j: add([*laws[j][0], topic]) for j in sorted(reading["people"])}
    bridges = {j: add([topic, *laws[j][0]]) for j in reading["added"]}
    extra = {name: add(clinical["extra"][i-len(cols)]) for name, i in clinical["named"].items()}
    require(set(clinical["named"].values()) == set(range(len(cols), len(cols)+len(clinical["extra"]))),
            "临床补例未列全")
    return list(index), inputs, required, raw, personal, visits, extra, bridges


def _options_input(p, plan, choices, domain, triggered):
    """与 ReplayOptions.lean 同一整数格式。只传实际触发病例，所有约束均保留。"""
    out = StringIO()

    def write(xs):
        out.write(" ".join(map(str, xs)) + "\n")

    positions = {j: i for i, j in enumerate(plan["active"])}
    write([1])
    write([len(positions), len(choices), len(triggered)])
    for j in positions:
        body, head = p["laws"][j][:2]
        write([head, *body])
    for opt in choices.values():
        write([opt["trigger"], positions[opt["denial"]], *(x for pair in opt["members"] for x in pair)])
    write(domain)
    for i in triggered:
        write(plan["inputs"][i])
        write(plan["model"][i])
    return out.getvalue()


def _run(entry, data, count=1):
    root = FORMAL / ".lake/unified"
    root.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=root, prefix="06models-") as folder:
        env = dict(os.environ, LEAN_PATH=".lake/build/lib/lean", LEAN_NUM_THREADS="1", TMPDIR=folder)
        run = subprocess.run(["lake", "env", "lean", "--run", entry], input=data,
                             env=env, cwd=FORMAL, text=True, capture_output=True)
    require(not run.returncode and run.stdout.count("已回放") == count,
            (entry, run.stderr[-1000:], run.stdout[-1000:]))
    print(entry, run.stdout.strip(), flush=True)


def replay(g, reading, *, lean=False):
    table = reading["table"]
    active = table["profiles"]["joint"]["active"]
    laws = table["program"]["laws"]
    require(active == list(accepted(laws, "joint")), "生效约束漏入或多入")
    given, inputs, required, raw, personal, visits, extra, bridges = _columns(g, reading, laws, active)
    p = dict(table["program"], inputs=given)
    plan = dict(_solve(p, active, given), inputs=given, active=active)
    _audit(p, active, plan)
    models = plan["model"]
    failed = {r["input"]: r for r in plan["bad"]}
    joint = raw | personal
    for j, i in chain(raw.items(), personal.items(), bridges.items()):
        if i not in failed:
            body, head = laws[j][:2]
            require(set(body).issubset(models[i]) and head in models[i], ("分支未命中", j))

    choices, _, blocks = _options(p, "joint", active, None)
    domain, _ = _structure(p, active, choices, blocks)
    triggers = {opt["trigger"] for opt in choices.values()}
    triggered = []
    for i, m in enumerate(models):
        if i in failed:
            continue
        require({x for x in m if abs(x) in reading["shared"]} == reading["fixed"], ("共同量变化", i))
        if triggers.intersection(m):
            triggered.append(i)

    def blocked(group):
        return [j for j, i in group.items() if i in failed]

    for label, group in (("规定列", required), ("原输入", inputs), ("只给合读前件", raw),
                         ("含人实参的分支补受诊者", personal), ("按各分支实参合计", joint), ("原临床列", visits),
                         ("临床补例", extra), ("新增对应", bridges)):
        dead = blocked(group)
        print(label, "有解", len(group)-len(dead), "/", len(group), "受阻", dead)
    old_failed = {row["input"] for row in g["profiles"]["joint"]["bad"]}
    print("与有据联合原输入对照，恢复列", sorted(old_failed-set(blocked(inputs))),
          "新增受阻列", sorted(set(blocked(inputs))-old_failed))
    prior = set(g["clinical"]["profiles"]["joint"]["summary"]["combined"])
    for j in sorted(prior - set(blocked(joint))):
        i = joint[j]
        print("原受阻分支", j, "现有模型，除共同量外的输入", sorted(set(given[i])-reading["fixed"]),
              "该模型另取", sorted(set(models[i])-set(given[i])))
    print("固定共同文字", sorted(reading["fixed"]), "共同原子", len(reading["shared"]))
    print("合并同证据后", len(given), "模型", len(models)-len(failed), "反证列", len(failed),
          "真析取", len(choices), "触发列", len(triggered))
    for i, row in failed.items():
        print("反证，合并后列号", i, "除共同量外的输入", sorted(set(given[i])-reading["fixed"]),
              "经过律", row["derivation"], "冲突", row["reason"])

    # 任一满足其余律的模型，若命中 27001 的前件，53384 必推出该列明否的渴。
    # 先在保留原号的全表查反证，再用同一批赋值和推导逐条核对去掉空支的表。
    body = laws[27001][0]
    premise, head = laws[53384][:2]
    require(27001 in raw and 53384 in active and set(premise) <= set(body) and -head in body
            and raw[27001] in failed, "空支的独立反证不成立")
    shorter = [j for j in active if j != 27001]
    _audit(p, shorter, plan)
    print("27001 原前件", body, "由 53384 推出", head, "与明否相抵。",
          "去掉空支后同批证据通过", len(shorter), "条约束，剩余分支受阻", [j for j in blocked(joint) if j != 27001],
          flush=True)
    if lean:
        _run("Replay.lean", emit([(p, plan, {"cores": [(body, [53384])]})]))
        _run("ReplayOptions.lean", _options_input(p, plan, choices, domain, triggered))
    return dict(required=blocked(required), inputs=blocked(inputs), blocked=blocked(joint),
                clinical=blocked(visits), extra=blocked(extra), bridges=blocked(bridges),
                models=len(models)-len(failed), triggered=len(triggered))


def glue(g, reading, *, lean=False):
    """同一受诊者的七行。依 OverlapTree.assembly_iff 核对每条律及不可见列的补值。"""
    import unified_overlap as overlap
    from unified_reading_projections import local_wu

    table, added = reading["table"], reading["added"]
    p = table["program"]
    active = table["profiles"]["joint"]["active"]
    earlier = g["profiles"]["joint"]["active"]
    require(active == earlier + added, "分书对照未覆盖整表")
    support, _ = overlap.scopes(table, "joint")
    wu = local_wu(reading)
    own, _ = overlap.scopes(wu, "joint")
    require(support == own, "改作吴氏本家规则时七书词表改变")

    # 按合读后真实的前后件，对原编号作归类。两条新增对应另查来源及可见性。
    print("先按合读前后件核对原编号", len(earlier), "条")
    prior = ChainMap({"profiles": {"joint": {"active": earlier}}}, table)
    base, buckets, options = overlap.entries(prior, support)
    require(base == reading["fixed"] | {reading["topic"]}, "拼合时改变给定条件")
    visible = buckets["同书可见"]
    old = visible.copy()
    for j in added:
        body, head = p["laws"][j][:2]
        owners = [overlap.names(v) for v in overlap.V
                  if all(support[abs(x)] & v for x in [*body, head])]
        require("WB" in owners and not any(j in table["local"][b]["active"] for b in overlap.BOOK)
                and j in wu["local"]["WB"]["active"], ("试接未按两种局部口径区分", j))
        visible.append(j)
        print("新增对应", j, body, "→", head, "完整可见于", owners)
    require(sorted(chain.from_iterable(buckets.values())) == active, "合读律归类有遗漏或重复")
    cross = buckets["跨书"]
    print("共同可见列合并后", len(support), "列，其中多书共享", sum(overlap.SIZE[s] > 1 for s in support.values()))
    print("独立试接时另核", visible + cross, "吴氏本家已含时另核", old + cross)
    print("各书行都有整表来源时，两种口径均另核", cross)

    # 两条新桥共用前件。查其中一条的必要性时，另一条的后件必须保留，不能先一并撤掉。
    blocks = []
    for j in added:
        body, head = p["laws"][j][:2]
        keep = [k for k in active if k != j]
        attempt = _solve(p, keep, [sorted(base.union(body, {-head}))])
        require(not attempt["bad"], ("未取得逐撤见证", j, attempt["bad"]))
        row, = attempt["model"]
        require(set(body) <= set(row) and -head in row and overlap.valid_frame(table, row),
                ("反例未违反目标或改变约定", j))
        plan = dict(attempt, active=keep, inputs=[sorted(base)])
        _audit(p, keep, plan)
        print("仅撤", j, "较固定输入添加", sorted(set(row)-base))
        blocks.append((dict(p, inputs=plan["inputs"]), plan, None))
    # 原十一项的逐撤反例在加了两桥的整张表上重新求解，两种分书口径可共用。
    blocks.extend(overlap.cross_laws(table, support, base, {**buckets, "同书可见": old}))
    frame = overlap.frames(table, support, base, options)
    print("逐撤模型", len(blocks)-1, "各书整表来源", len(blocks[-1][1]["model"]),
          "单标记模型", len(frame[1]["model"]), "方本、同起点日次及先后仍须合法", flush=True)
    if lean:
        blocks.append(frame)
        _run("Replay.lean", emit(blocks), len(blocks))
    return dict(independent=visible+cross, local_wu=old+cross, projected=cross)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="重放模型及反证。默认任务另验真析取，拼合时验逐撤模型和逐书扩充")
    parser.add_argument("--glue", action="store_true", help="核对固定同一受诊者时七分书整组拼合条件")
    parser.add_argument("--scope", action="store_true", help="另取上焦篇第四条两项汗禁和桂枝汤许可的限读")
    args = parser.parse_args()
    g = joined(read_document()["global"])
    reading = build(g)
    if args.scope:
        from unified_reading import scope
        reading = scope(g, reading)
        for j in (35980, 36068, 35987):
            body, head = reading["table"]["program"]["laws"][j][:2]
            print("第四条限读", j, body, "→", head)
    action = glue if args.glue else replay
    action(g, reading, lean=args.lean)
