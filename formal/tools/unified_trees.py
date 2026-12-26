"""只读复验两书五苓散、三条汗法判断及两项方支后件的同时取值。"""
from collections import Counter
from itertools import product
import os
from pathlib import Path
import subprocess

from global_closure import accepted
from global_conflicts import legal
from global_document import load
from global_ledger import require
from global_named import joined
from global_program import ordered_codes
from global_replay import emit
from global_solver_trials import _solve, _audit
from global_witness import expand

FORMAL = Path(__file__).resolve().parents[1]
ROOT = FORMAL.parent
# 每一列都在同一受诊者、太阳病的设例内。小便不利用原表“小便利”的明否。
FIXED = {2503, 34927}
AXES = (3289, -24082, 36207, 36208, 36008, 48727)
SONG, JIN = 36206, 44685
GOALS = ((), *product((-SONG, SONG), (-JIN, JIN)))
SWITCHES = (32328, 25168, 36068)
REMOVALS = ((), (25168,), (32328,), (32328, 25168), (36068,))


def check_sources(doc, program, active):
    """锁定命题实参、方向、语气和来源，比较底本与已导出的逐行原文。"""
    positions = {row["key"]: row for row in doc["research"]["locations"]}
    for book, lines in (("伤寒杂病论", {"SH06A.45": 339, "SH06B.44": 406, "JG13.6": 2319}),
                        ("温病条辨", {"WB01A.20": 105})):
        text = (ROOT / "corpus" / (book + ".txt")).read_text(encoding="utf-8").splitlines()
        for key, n in lines.items():
            row = positions[key]
            require(row["line"] == n and row["text"] == text[n-1], ("底本位置改变", key))
    atoms = program["atoms"]
    expected = {
        2503: ["scope", "patient"], 34927: ["class", "SH", "太阳"],
        3289: ["observed", "floating_pulse"], 24082: ["observed", "小便利"],
        36207: ["observed", "微热"], 36208: ["observed", "消渴"],
        36008: ["observed", "发汗后"], 48727: ["class", "WB", "温病"],
        SONG: ["advised", "prescribe", "五苓散"],
        JIN: ["actual", "prescribed", "所用方", "floating_pulse", "五苓散", None],
        33854: ["advised", "act", "induced_sweating"],
        34667: ["permitted", "act", "induced_sweating"],
        33957: ["forbidden", "act", "induced_sweating"],
    }
    for n, atom in expected.items():
        require(atoms[n] == atom, ("原子不符", n))
    for index, needs, head, source in (
        (25382, {*AXES[:5], 34927}, SONG, "SH06B.44@3"),
        (32329, set(AXES[:4]), JIN, "JG13.6@5"),
        (32328, set(AXES[:4]), 33854, "JG13.6@4"),
        (25168, {2503, 3289}, 34667, "SH06A.45@2"),
        (36068, {48727}, 33957, "WB01A.20@1"),
        (53687, {33854, 33957}, 0, "norms"),
        (53688, {34667, 33957}, 0, "norms"),
    ):
        body, result, _, refs = program["laws"][index]
        require(index in active and set(body) == needs and head == result and refs.get(source, 0) & 4,
                ("前后件或归属改变", index, source))


def check_models(models, shared, common):
    for i, row in enumerate(models):
        if row:
            require(shared.intersection(row) == common, ("共享赋值改变", i))


def check_cases(plan, masks, removed):
    """只用明给的六项和三个开关预测，再与完整规则库的求解、反证逐列比较。"""
    advised, permitted, banned = (j not in removed for j in SWITCHES)
    failures = {row["input"]: row for row in plan["bad"]}
    counts = Counter()
    for i, (pulse, urine, heat, thirst, after, warm) in enumerate(masks):
        four = pulse == urine == heat == thirst == 1
        forbid = warm == 1 and banned
        reasons = set()
        if forbid and advised and four:
            reasons.add(("denial", 53687))
        if forbid and permitted and pulse == 1:
            reasons.add(("denial", 53688))
        base = len(GOALS) * i
        if reasons:
            require(base in failures and set(map(tuple, failures[base]["reason"])) == reasons,
                    ("反证路径不符", removed, i))
        choices = 0
        for k, answers in enumerate(GOALS):
            conflict = bool(reasons) or four and (-JIN in answers or after == 1 and -SONG in answers)
            require((base + k in failures) == conflict, ("联合取值不符", removed, i, answers))
            if k and not conflict:
                choices += 1
        counts[choices] += 1
    return [counts[n] for n in (0, 1, 2, 4)]


def replay(blocks):
    """由现有 Lean 入口读取证书。经标准输入传递，不生成中间文件。"""
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=".lake/build/lib/lean",
               TMPDIR=str(FORMAL / ".lake"))
    run = subprocess.run(["lake", "env", "lean", "--run", "Replay.lean"], input=emit(blocks),
                         cwd=FORMAL, env=env, text=True, capture_output=True, check=False)
    require(run.returncode == 0 and run.stdout.count("已回放") == len(blocks),
            ("Lean 回放失败", run.stderr[-1200:], run.stdout[-1200:]))
    print(run.stdout.strip())


def main():
    doc = load(ROOT / "data" / "medical-harness.json")
    g = joined(doc["global"])
    p = g["program"]
    active = list(accepted(p["laws"], "joint"))
    require(active == g["profiles"]["joint"]["active"] and len(active) == 53382, "完整表不符")
    check_sources(doc, p, active)
    prior, original, old = expand(g, "joint")
    witness = g["joint_witness"]["profiles"]["joint"]["common_model"]
    common = set(witness["common"])
    shared = set(g["instantiation"]["shared_atoms"])
    require(len(shared) == 40 and all(x > 0 for x in shared), "共享原子范围改变")
    shared |= {-a for a in shared}
    require(prior == witness["columns"] and len(prior) == 10134 and len(common) == 34 and
            common == set(g["instantiation"]["profiles"]["joint"]["shared"]["forced_or_selected"]),
            "原规定列或共同量改变")
    _audit(p, active, dict(old, inputs=original["inputs"]))
    check_models(old["model"], shared, common)
    masks = list(product((0, 1, -1), repeat=len(AXES)))
    inputs = []
    for mask in masks:
        given = FIXED | {bit * a for bit, a in zip(mask, AXES) if bit}
        require(legal(p["atoms"], given), ("输入不合法", mask))
        for pair in GOALS:
            inputs.append(list(ordered_codes(common | given | set(pair))))
    print("规定列、共用实值、输入列、每列试验数", len(prior), len(common), len(masks), len(GOALS))
    print("撤去的律 / 生效律数 / 分别有 0、1、2、4 对后件的输入列数")
    blocks = [(original, old, None)]
    for removed in REMOVALS:
        keep = [j for j in active if j not in removed]
        plan = dict(_solve(p, keep, inputs), inputs=inputs, active=keep)
        _audit(p, keep, plan)
        check_models(plan["model"], shared, common)
        print(removed, len(keep), check_cases(plan, masks, removed))
        blocks.append((dict(p, inputs=inputs), plan, None))
    replay(blocks)


if __name__ == "__main__":
    main()
