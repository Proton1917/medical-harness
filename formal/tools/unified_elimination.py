"""为整表向分书或三书 22 项观察的消元生成证书，用 Lean 核对余表、减项与逆填。"""

from argparse import ArgumentParser
from collections import defaultdict
from io import StringIO
from itertools import combinations
import json
import os
from pathlib import Path
import subprocess
import sys

from global_ledger import require
from global_math import BOOKS, CONFIGS
from global_named import joined
from lookup import read_document
from unified_atg import PERSON, interface, variant
from unified_projection import Complete, atom, check_record, eliminate, encode, lift, package, satisfied, var


FORMAL = Path(__file__).resolve().parents[1]
CORE = "22"
CHUNK = 2048


def groups(g, scope):
    """复现 global_conflicts.legal 的方本单值与同起点日期交集。另两类相斥已在包中。"""
    atoms = g["program"]["atoms"]
    by_key = defaultdict(list)
    for x in sorted(scope):
        a = atoms[x]
        if a[0] == "formulation":
            by_key["formulation"].append([var(x), a[1]])
        elif a[0] == "time" and a[1] and isinstance(a[1][0], (tuple, list)):
            t = dict(a[1])
            if t.get("op") in ("day_in", "day_number", "day_index", "course_day", "day_choice"):
                values = t.get("days", t.get("choices", [t.get("value", t.get("day"))]))
                by_key[("day", t.get("anchor", "illness_onset"))].append([var(x), *sorted(set(values))])
    return list(by_key.values())


def key(c):
    return len(c), sorted(c)


class Propagation:
    """构造反向单位传播提示。构造不成功时必须另给可验反模型，不能据此断言独立。"""

    def __init__(self, home):
        self.fan = defaultdict(list)
        self.units = []
        for c in sorted(home, key=key):
            if len(c) <= 1:
                self.units.append(c)
            for t in c:
                self.fan[t].append(c)

    def hints(self, target, other=()):
        false = set(target)
        result = []
        extra = sorted(other, key=key)
        todo = self.units + extra
        for t in sorted(false):
            todo.extend(self.fan[t])
        while todo:
            c = todo.pop()
            unblocked = c - false
            if not unblocked:
                return result + [c]
            if len(unblocked) == 1:
                y = -next(iter(unblocked))
                if y not in false:
                    result.append(c)
                    false.add(y)
                    todo.extend(self.fan[y])
                    todo.extend(r for r in extra if y in r)
        return None


def reduce_rows(atoms, table, home):
    """先验单项，再按既定次序逐删，最终在同一份保留表上重做所有提示与逐撤见证。"""
    prop = Propagation(home)
    local = Complete(atoms, home)
    redundant, losses = [], []
    for c in sorted(table - home, key=key):
        hints = prop.hints(c)
        if hints:
            redundant.append((c, hints))
        else:
            losses.append(c)
    remaining = set(losses)
    for c in reversed(losses):
        if prop.hints(c, remaining - {c}):
            remaining.remove(c)
    kept, omitted = [], []
    for c in losses:
        model = local.refute(c)
        require(model is not None, ("缺少单项反模型或推导", encode(c)))
        if c in remaining:
            others = remaining - {c}
            if not all(satisfied(r, model) for r in others):
                model = Complete(atoms, home | others).refute(c)
            require(model is not None, ("缺少逐撤见证", encode(c)))
            kept.append((c, model))
        else:
            hints = prop.hints(c, remaining)
            require(hints, ("缩减后缺少蕴涵证据", encode(c)))
            omitted.append((c, model, hints))
    return kept, omitted, redundant


def tighten(atoms, home, kept, omitted):
    """尝试用更短的有效句替换保留行。前后两个方向分别重新生成提示。"""
    prop = Propagation(home)
    old = {r for r, _ in kept}
    new = set()
    for r in sorted(old, key=key):
        for t in sorted(r):
            if prop.hints(r - {t}, old):
                r = r - {t}
        new.add(r)
    if new == old:
        return kept, [], []
    for r in sorted(new, key=key, reverse=True):
        if prop.hints(r, new - {r}):
            new.remove(r)
    derived = [(r, prop.hints(r, old)) for r in sorted(new - old, key=key)]
    removed = [(r, m, prop.hints(r, new)) for r, m in kept if r not in new]
    removed.extend((r, m, prop.hints(r, new)) for r, m, _ in omitted)
    require(derived and all(p for _, p in derived) and all(p for _, _, p in removed),
            "缩句后两方向推导不全")
    previous = dict(kept)
    preferred = []
    local = Complete(atoms, home)
    for r in sorted(new, key=key):
        model = previous.get(r)
        if model is None:
            model = local.refute(r)
        if model is None or not all(satisfied(s, model) for s in new - {r}):
            model = Complete(atoms, home | (new - {r})).refute(r)
        require(model is not None, ("缩句后缺少逐撤见证", encode(r)))
        preferred.append((r, model))
    return preferred, removed, derived


def neighbors(solver, row, old):
    """逐一翻转当前子句的一处文字，之前动过的键在其余模型中须守住旧值。"""
    result = []
    changed = set()
    for x in sorted(row, key=abs):
        need = {-y for y in row if y < 0 and y != x} | (old & changed)
        banned = {y for y in row if y > 0 and y != x} | (changed - old)
        if x > 0:
            need.add(x)
        else:
            banned.add(-x)
        keep = (old - banned) | need
        model = solver.solve(sorted(keep), banned)
        if model is None:
            model = solver.solve(sorted(need), banned)
            require(model is not None, ("缺少行长证据", encode(row), x))
            for a in sorted(keep - need):
                attempt = solver.solve(sorted(need | {a}), banned)
                if attempt is not None:
                    model = attempt
                    need.add(a)
        require(changed.isdisjoint(old ^ model), "行长见证重复改变同一键")
        result.append(model)
        changed.update(old ^ model)
    return result


def separators(solver, visible, kept):
    """两份反模型的共同取值必须还能扩充。只给正项交集不一定是模型。"""
    pool = []
    all_vars = None
    for (r, first), (s, second) in combinations(kept, 2):
        low, high = first & second, first | second
        if any(low <= m <= high for m in pool):
            continue
        m = solver.solve(sorted(low))
        if m is None or not m <= high:
            if all_vars is None:
                all_vars = {var(t) for a in visible for t in (a, -a)}
            m = solver.solve(sorted(low), all_vars - high)
        require(m is not None and low <= m <= high, ("未取得最少行数证据", encode(r), encode(s)))
        pool.append(m)
    return pool


def cases(g, all_profiles, variants, books):
    schedules = [(cfg, lock) for cfg in CONFIGS for lock in (True, False)
                 if not lock or g["joint_witness"]["profiles"][cfg]["overall"] == "model"]
    for cfg, lock in schedules if all_profiles else [("joint", True)]:
        yield g, cfg, lock, f"{cfg}-{'同参' if lock else '单列'}", books
    if variants:
        for reading in ("direct", "components"):
            for mask, changes in enumerate(g["scope_trials"]["alternatives"]):
                if reading == "direct" and mask == 0:
                    continue
                yield variant(g, reading, changes["changes"]), "joint", True, f"{reading}-{mask}", [CORE]


def emit(target, g, cfg, lock, label, books, axis, detail=False):
    def line(values):
        target.write(" ".join(map(str, values)) + "\n")

    def vector(values):
        for i in range(0, len(values), CHUNK):
            line(values[i:i+CHUNK])

    def row(c):
        line(sorted(c, key=abs))

    def proof(hints):
        line([len(hints)])
        for r in hints:
            row(r)

    atoms = g["program"]["atoms"]
    scope, _, _, full = package(g, cfg, None, lock)
    restrictions = groups(g, scope)
    ids = {r: i for i, r in enumerate(full)}
    line([len(full), len(restrictions), len(books)])
    for c in full:
        row(c)
    for group in restrictions:
        line([len(group)])
        for test in group:
            line(test)

    for book in books:
        if book == CORE:
            visible = set(axis)
            home = {frozenset((-var(x), -var(-x))) for x in axis}
            patient = var(PERSON)
            source = set(full) | {frozenset((patient,))}
        else:
            visible, _, _, clauses = package(g, cfg, book, lock)
            home = set(clauses)
            patient = 0
            source = full
        table, plan, pairs = eliminate(source, visible)
        require(home <= ids.keys() and home <= table, ("分书不在原表或投影内", label, book))
        kept, omitted, redundant = reduce_rows(atoms, table, home)
        solver = Complete(atoms, table)
        preferred, removed, derived = tighten(atoms, home, kept, omitted)
        pool = separators(solver, visible, preferred)
        width_models = [neighbors(solver, r, m) for r, m in preferred]
        seed = solver.solve()
        check_record(atoms, table, seed)
        extended = lift(plan, seed)
        check_record(atoms, source, extended)
        name = f"{label}-{book}"
        line([name])
        line([patient, len(visible), len(plan), len(home), len(kept), len(omitted), len(redundant)])
        vector(sorted(visible))
        vector([x for x, _ in plan])
        vector(sorted(ids[r] for r in home))
        for c, m in kept:
            row(c)
            line(sorted(m))
        for c, m, hints in omitted:
            row(c)
            line(sorted(m))
            proof(hints)
        for c, hints in redundant:
            row(c)
            proof(hints)
        line(sorted(seed))
        line(sorted(extended))
        line([len(preferred) if derived else 0, len(removed), len(derived)])
        if derived:
            for c, m in preferred:
                row(c)
                line(sorted(m))
            for c, m, hints in removed:
                row(c)
                line(sorted(m))
                proof(hints)
            for c, hints in derived:
                row(c)
                proof(hints)
        for group in width_models:
            for m in group:
                line(sorted(m))
        line([len(pool)])
        for m in pool:
            line(sorted(m))
        if detail:
            print(json.dumps(dict(
                name=name, pairs=pairs, separators=[sorted(map(atom, m)) for m in pool],
                kept=[(encode(c), sorted(map(atom, m))) for c, m in kept],
                omitted=[(encode(c), sorted(map(atom, m)), list(map(encode, h))) for c, m, h in omitted],
                redundant=[(encode(c), list(map(encode, h))) for c, h in redundant],
                derived=[(encode(c), list(map(encode, h))) for c, h in derived],
                removed=[(encode(c), list(map(encode, h))) for c, _, h in removed],
                preferred=[(encode(c), sorted(map(atom, m))) for c, m in preferred],
                neighbors=[[sorted(map(atom, m)) for m in group] for group in width_models],
                seed=sorted(map(atom, seed)), lift=sorted(map(atom, extended)),
            ), ensure_ascii=False), flush=True)


def replay(data, count):
    work = FORMAL / ".lake" / "unified"
    work.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, TMPDIR=str(work), LEAN_NUM_THREADS="1")
    env.setdefault("LEAN_PATH", ".lake/build/lib/lean")
    proc = subprocess.run(
        ["lake", "env", "lean", "--run", "ReplayProjection.lean"],
        cwd=FORMAL, env=env, input=data, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    require(proc.returncode == 0 and proc.stdout.count("已回放") == count,
            proc.stdout[-2000:] or f"Lean 消元回放失败 {proc.returncode}")
    print(proc.stdout.strip(), flush=True)


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--book", choices=[*BOOKS, CORE], help="只算指定分书，22 表示三书共同观察")
    ap.add_argument("--all", action="store_true", help="另算其余原表配置与不锁定参数的单列试验")
    ap.add_argument("--variants", action="store_true", help="加算七种 22 项读法变动")
    output = ap.add_mutually_exclusive_group()
    output.add_argument("--stream", action="store_true", help="仅向标准输出写证书，交 ReplayProjection.lean 回放")
    output.add_argument("--detail", action="store_true", help="同时输出原子号表示的反模型和推导链")
    args = ap.parse_args()
    g = joined(read_document()["global"])
    books = [args.book] if args.book else [*BOOKS, CORE]
    axis = interface(g)[0] if CORE in books or args.variants else None
    todo = list(cases(g, args.all, args.variants, books))
    if args.stream:
        print(1, len(todo))
    for data, cfg, lock, label, selected in todo:
        stream = sys.stdout if args.stream else StringIO()
        if not args.stream:
            stream.write("1 1\n")
        emit(stream, data, cfg, lock, label, selected, axis, args.detail)
        if not args.stream:
            replay(stream.getvalue(), len(selected))


if __name__ == "__main__":
    main()
