"""在全部许可补全上，比较跨环节所传的量与所求答案。"""
import argparse
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from application.certificate import check_diagram, evaluate
from application.diagram import compile_spec, require
from application.engine import volume
from application.paths import build
from application.questions import _hits

SIX = "W7m1 W7m2 W7m3 W7m4 W7m5 W7m6"
COLS = "太阴温病 脉浮洪 舌黄 渴甚 大汗 面赤 恶热"
# 病类和各条是否触发是待比较的两种读数，不以未触发指称反面诊断。
TRIALS = {
    "营卫": ("SH", "Z95", "Z13", "太阳病 发热 汗出 头痛 恶风 脉缓"),
    "中风": ("SH", "Z2", "Z13", "太阳病 发热 汗出 头痛 恶风 脉缓"),
    "已知中风": ("SH", "Z2", "Z13", "太阳病 发热 汗出 头痛 恶风 脉缓", "", "Z2"),
    "仲景审查": ("SH", "ZG", "SH195", "Z15n Z16 Z17 Zagain"),
    "兼寒": ("WB", "W4cause", "W4G", "W4in W4out 手太阴 初起 恶风寒"),
    "始病另列": ("WB", "W4cause", "W4G", "W4in W4out 手太阴 初起 恶风寒", "始病不接本诊"),
    "治法": ("WB", "W4method", "W4G", "W4in W4out 手太阴 初起 恶风寒"),
    "白虎注文": ("WB", SIX, "W7", COLS),
    "白虎注文不接": ("WB", SIX, "W7", COLS, "第七注不承本条"),
    "白虎注文宽引": ("WB", SIX, "W7", COLS, "第七注脱离太阴"),
    "白虎注文全证": ("WB", SIX, "W7", COLS, "第七注须全证"),
    "白虎审查": ("WB", "WBHref", "WB117", "W9n2 W9n3 W9n4 W9n5 W22review"),
    "白虎仅七": ("WB", "W7", "WB117", "W9n2 W9n3 W9n4 W9n5 W22review", "", "W7"),
    "银翘原制": ("WB", "W4Y", "WYbase", "衄 咳 胸膈闷 项肿 咽痛 渴甚"),
    "银翘减制": ("WB", "W5name", "nextY lessY", "余证悉减 余病不解 恶寒解 原见恶风寒",
                  "", "", "复察"),
}


@lru_cache(8)
def original(phase, option, school):
    spec = build(phase, (option,) if option else (), school)
    cert = compile_spec(spec, set())
    check_diagram(spec, set(), cert)
    return spec, cert


def project(spec, cert, names):
    """按共同的原始赋值同步前进，按剩余根号元组合并。各终点保留一个证人和总行数。"""
    order, nodes = cert["order"], cert["nodes"]
    roots = dict(zip(spec["inputs"], cert["roots"]))
    roots.update({k: r[0] for k, r in cert["queries"].items()})
    ranks = [len(order), len(order)] + [r[0] for r in nodes]
    start = (cert["domain"], *(roots[x] for x in names))
    levels = [{} for _ in range(len(order)+1)]
    top = min(ranks[r] for r in start)
    levels[top][start] = (1 << top, ())
    for i, rows in enumerate(levels[:-1]):
        for state, (count, path) in rows.items():
            for side in (1, 2):
                child = tuple(nodes[r-2][side] if ranks[r] == i else r for r in state)
                if child[0]:
                    j = min(ranks[r] for r in child)
                    n, witness = levels[j].get(child, (0, path + ((order[i],) if side == 2 else ())))
                    levels[j][child] = (n + (count << (j-i-1)), witness)
        rows.clear()
    result = []
    for state, (count, path) in sorted(levels[-1].items()):
        v = evaluate(spec, set(), order, path)
        require(state == (1, *(int(k in v) for k in names)), "整行回代失败")
        result.append(dict(values=dict(zip(names, state[1:])), count=str(count), positive=path))
    require(sum(int(r["count"]) for r in result) == int(volume(cert)), "整表覆盖不全")
    return result


def analyze(school, inputs, outputs, menu, option="", condition="", phase="初诊"):
    spec, cert = original(phase, option, school)
    old, goal, ask = inputs.split(), outputs.split(), menu.split()
    names = list(dict.fromkeys([*old, *goal, *ask, *condition.split()]))
    rows = project(spec, cert, names)
    selected = [r for r in rows if all(r["values"][c] for c in condition.split())]
    require(selected, "限制条件下无见证")
    bad = {}
    for a, b in combinations(selected, 2):
        left, right = a["values"], b["values"]
        if all(left[t] == right[t] for t in old) and any(left[t] != right[t] for t in goal):
            diff = frozenset(t for t in ask if left[t] != right[t])
            bad.setdefault(diff, [a, b])
    minimum = _hits(bad)
    # 独立枚举每套补传，逐行对照目标，不从冲突对重算。
    def works(extra):
        head = (*old, *extra)
        seen = {}
        for r in selected:
            ix = tuple(r["values"][x] for x in head)
            out = tuple(r["values"][x] for x in goal)
            if seen.setdefault(ix, out) != out:
                return False
        return True
    for n in range(len(ask)+1):
        for more in combinations(ask, n):
            require(works(more) == any(s <= set(more) for s in minimum), (old, more))
    first = len(minimum[0]) if minimum else None
    essential = [dict(difference=sorted(s), witnesses=v) for s, v in bad.items()
                 if not any(t < s for t in bad)]
    return dict(school=school, option=option, require=condition, given=old, question=goal,
                menu=ask, cells=len(selected), completions=str(sum(int(r["count"]) for r in selected)),
                least=first, minimal=[sorted(m) for m in minimum], gaps=essential,
                terms={k: spec["rules"][k] for k in names if k in spec["rules"]})


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    act = p.add_mutually_exclusive_group(required=True)
    act.add_argument("--check", action="store_true")
    act.add_argument("--case", choices=TRIALS)
    args = p.parse_args()
    if args.check:
        for name, config in TRIALS.items():
            r = analyze(*config)
            print(name, r["cells"], r["least"], r["minimal"])
    else:
        print(json.dumps(analyze(*TRIALS[args.case]), ensure_ascii=False))
