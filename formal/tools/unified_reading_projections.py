"""固定同一组公共量，核对 G4 与合读、合读与限读的七分书投影。

每次投影只扩充一份已绑定记录，默认不预给受诊者。两张表按各自的分书语言计价。
差集逐条列明最短表写法的变化，不能单凭行数或词号判定两种读法互相蕴涵。
"""
from argparse import ArgumentParser
from collections import ChainMap
from contextlib import redirect_stdout
from io import StringIO
import json
import sys

from global_closure import accepted
from global_conflicts import relevant
from global_ledger import require
from global_math import BOOKS
from global_named import joined
from lookup import read_document
from unified_elimination import Propagation, emit, replay
from unified_projection import Complete, atom, check_record, encode, package, satisfied, var


def local_wu(reading):
    """仅将中焦篇第一条的两项试释纳入吴氏局部语言，不改变整表命题或原文。"""
    table = reading["table"]
    p = table["program"]
    laws = p["laws"].copy()
    added = reading["added"]
    require(len(added) == 2, "吴氏试接数改变")
    for j, name, target in zip(added, ("warm", "current"), (48727, 71933)):
        body, head, role, refs = laws[j]
        require((body, head, role, refs) == ([53140], target, "bridge", {"trial/WB02A.3/" + name: 4}),
                ("吴氏试接来源或方向改变", j))
        laws[j] = [body, head, role, {**refs, "WB02A.3/semantic/" + name: 4}]
    # 只改分书选择的出处标记。其他分书、全表及各处分支的条件与结论全不变。
    local = table["local"]
    for book in BOOKS:
        before = list(accepted(p["laws"], "joint", {book}))
        after = list(accepted(laws, "joint", {book}))
        require(after == (before + added if book == "WB" else before), ("分书归属变化越界", book))
        if book == "WB":
            local = ChainMap({"WB": ChainMap({"active": after}, local["WB"])}, local)
    require(list(accepted(laws, "joint")) == table["profiles"]["joint"]["active"], "整表生效范围改变")
    return ChainMap({"program": dict(p, laws=laws), "local": local}, table)


def _batch(table, label, books, fixed, shared, detail, certificate=None):
    """一张源表只发一次。直接使用同一轮生成的逐撤反模型、缩句和行长证据。"""
    inst = table["instantiation"]
    lock = inst["profiles"]["joint"]["shared"]
    require(lock["extension"] and set(lock["forced_or_selected"]) == fixed
            and set(inst["shared_atoms"]) == shared, "投影的共同赋值或作用域发生变化")
    with StringIO() as stream, StringIO() as records, StringIO() as report:
        stream.write("1 1\n")
        with redirect_stdout(records):
            emit(stream, table, "joint", True, label, books, None, detail=True)
        with redirect_stdout(report):
            replay(stream.getvalue(), len(books))
        records.seek(0)
        messages = report.getvalue().splitlines()
        results = {}
        for book in books:
            row = json.loads(records.readline())
            name = f"{label}-{book}"
            require(row["name"] == name, ("分书次序不符", name))
            clauses = [c for c, _ in row["preferred"]]
            size = len(clauses)
            width = sum(len(body) + len(head) for body, head in clauses)
            checks = [s for s in messages if s.startswith(f"已回放 {name} ")]
            require(len(checks) == 1 and f" 最少 {size} 文字 {width} " in checks[0],
                    ("最少行数或文字数与 Lean 不符", name))
            require({x for x in row["lift"] if abs(x) in shared} == fixed,
                    ("逆填未保持共同量", name))
            results[book] = dict(minimum=size, literals=width, clauses=clauses, lean=checks[0])
            if detail:
                results[book]["evidence"] = row
        require(not records.read(), "存在未计入的分书结果")
        if certificate is not None:
            certificate.write(stream.getvalue())
    return dict(books=results, minimum=sum(r["minimum"] for r in results.values()),
                literals=sum(r["literals"] for r in results.values()))


def _compare(table, other, book, minimum, tests):
    """最短表中少了一行时，在另一读法的精确投影上查它是否仍成立。"""
    if not tests:
        return []

    def clause(row):
        body, head = row
        return frozenset([-var(x) for x in body] + [var(x) for x in head])

    scope, _, _, home = package(table, "joint", book, True)
    atoms = table["program"]["atoms"]
    projected = set(home) | {clause(row) for row in minimum}
    solver = Complete(atoms, projected)
    results = []
    for row in tests:
        keys = {abs(x) for xs in row for x in xs}
        if not keys <= scope or any(atoms[x] != other["program"]["atoms"][x] for x in keys):
            results.append(dict(clause=row, status="different_language"))
            continue
        c = clause(row)
        m = solver.refute(c)
        if m is not None:
            check_record(atoms, projected, m)
            require(not satisfied(c, m), ("差异反模型未排除该行", book, row))
            results.append(dict(clause=row, status="countermodel", model=sorted(map(atom, m))))
        else:
            proof = Propagation(projected).hints(c)
            require(proof, ("未取得附加行仍成立的推导", book, row))
            results.append(dict(clause=row, status="implied", by=list(map(encode, proof))))
    return results


def project(g, reading, *, books=None, detail=False, scoped=False, certificate=None):
    """逐书比较附加表。每条子句用带号的前件和析取后件两列表示，后件空表示拒绝。"""
    books = tuple(BOOKS if books is None else books)
    require(books and len(set(books)) == len(books) and set(books) <= BOOKS.keys(), "分书范围不符")
    left, right = "joint", "candidate"
    if scoped:
        from unified_reading import scope
        before = reading
        reading = scope(g, before)
        require(reading["scoped"] and all(reading[k] == before[k] for k in ("fixed", "shared")),
                "限读未沿用合读共同量")
        g = before["table"]
        left, right = "candidate", "scope"
    table = reading["table"]
    fixed, shared = set(reading["fixed"]), set(reading["shared"])
    require((len(fixed), len(shared)) == (34, 40) and all(abs(x) in shared for x in fixed),
            "共同量未按同一份有据联合见证固定")
    labels = {"joint": "G4", "candidate": "合读", "scope": "限读"}
    base = _batch(g, "G4" if left == "joint" else left, books, fixed, shared, detail)
    trial = _batch(table, right, books, fixed, shared, detail, certificate)
    differences, checks = {}, {}
    for book in books:
        old = base["books"][book]["clauses"]
        new = trial["books"][book]["clauses"]
        differences[book] = dict(removed=[c for c in old if c not in new],
                                 added=[c for c in new if c not in old])
        checks[book] = {left: _compare(g, table, book, old, differences[book]["added"]),
                        right: _compare(table, g, book, new, differences[book]["removed"])}
    if not detail:
        for key, part in ((left, base), (right, trial)):
            for item in part["books"].values():
                print(item["lean"])
            print(labels[key], "合计最少附加子句", part["minimum"], "文字", part["literals"])
        print("最短附加表逐书差集（前件、后件）", json.dumps(differences, ensure_ascii=False))
        for book, sides in checks.items():
            for side, rows in sides.items():
                for r in rows:
                    print(book, side, r["clause"], r["status"], r.get("by", r.get("model", "")))
    return {left: base, right: trial, "differences": differences, "checks": checks}


def ownership(reading, detail=False):
    """整表、另六书和吴氏可见键都相同，只须重算两种归属的吴氏最短附加表。"""
    table = reading["table"]
    wu = local_wu(reading)
    scope, _, _, home = package(table, "joint", "WB", True)
    local, _, _, adopted = package(wu, "joint", "WB", True)
    require(scope == local and home.keys() <= adopted.keys(), "吴氏语言改变或本书条件丢失")
    moved = sorted(encode(c) for c in adopted.keys() - home.keys())
    require(moved == [([53140], [48727]), ([53140], [71933])], "归属差异超出两项对应")
    result = {}
    for label, data in (("candidate", table), ("local-wu", wu)):
        part = _batch(data, label, ["WB"], reading["fixed"], reading["shared"], detail)
        item = part["books"]["WB"]
        result[label] = item
        if not detail:
            print(item["lean"])
    before, after = result["candidate"], result["local-wu"]
    require(sorted(before["clauses"]) == sorted(after["clauses"] + [list(c) for c in moved]),
            "除两项归属外，最短附加表的其他行也有变化")
    result["moved"] = moved
    if not detail:
        print("吴氏本书增加", moved, "其余六书不变，七书附加子句、文字分别减少",
              before["minimum"] - after["minimum"], before["literals"] - after["literals"])
    return result


def patient(reading, detail=False, certificate=None):
    """合读31。两项吴氏对应和四项本家释义两侧都采纳，只改变受诊者是否由背景给出。"""
    from unified_reading_family import LOSSES
    t = local_wu(reading)
    topic, fixed, shared = reading["topic"], reading["fixed"], reading["shared"]
    laws = t["program"]["laws"]
    active = t["profiles"]["joint"]["active"]
    external = relevant(laws, active)[0]
    require(topic not in shared and topic in external and -topic not in external,
            "受诊者已固定或外给方向有变")
    # 借用 package 的单文字锁定写入背景。原四十个公共位置不动。
    # 另加的两行分别要求取受诊者、不取其反面，后者亦由原肯否相斥推出。
    inst = t["instantiation"]
    lock = inst["profiles"]["joint"]["shared"]
    pin = dict(forced_or_selected=sorted(fixed | {topic}))
    extra = dict(shared_atoms=sorted(shared | {topic}),
                 profiles={"joint": {"shared": ChainMap(pin, lock)}})
    bound = ChainMap({"instantiation": ChainMap(extra, inst)}, t)
    books = tuple(BOOKS)
    free = _batch(t, "local-wu", books, fixed, shared, detail)
    given = _batch(bound, "patient", books, fixed | {topic}, shared | {topic}, detail, certificate)
    rows = {(tuple(sorted(laws[j][0])), laws[j][1]): j for j in active}
    totals = [0, 0, 0, 0]
    summary = {}
    for b in books:
        visible, ids, _, home = package(t, "joint", b, True)
        same, _, _, after = package(bound, "joint", b, True)
        units = {frozenset([var(topic)]), frozenset([-var(-topic)])}
        require(topic in visible and visible == same and after.keys() == home.keys() | units,
                ("受诊者不是唯一新增条件", b))
        ev = {x for x in external if abs(x) in visible}
        # Elimination.reassigned 只许移动实际在两份最短附加表内的子句。
        def rest(result):
            clauses = result["books"][b]["clauses"].copy()
            if b in ("LS", "NJ", "SH", "WB"):
                x, h, _, _ = LOSSES[b]
                clauses.remove([[x], [h]])
            return clauses

        old, new = rest(free), rest(given)
        def cost(cs):
            return [len(cs), sum(len(a) + len(h) for a, h in cs)]

        # 核实每条消失的句子确由固定身份或本书原有前件承担，保留原律号。
        lost, kept, shorter = [], [], []
        for a, h in old:
            reduced = [[x for x in a if x != topic], h]
            if reduced in new:
                kept.append(reduced)
                if topic in a:
                    shorter.append([a, h])
            else:
                require(len(h) == 1, ("消失的附加行没有唯一后件", b, a, h))
                source = rows[tuple(a), h[0]]
                local = None if h == [topic] else rows[tuple(sorted(a + [topic])), h[0]]
                require(local is None or local in ids, ("未找到本书对应", b, a, h))
                lost.append(dict(clause=[a, h], source=source, local=local))
        require(sorted(new) == sorted(kept), ("还存在未解释的变化", b))
        counts = cost(old) + cost(new)
        totals = [n + k for n, k in zip(totals, counts)]
        summary[b] = dict(visible=len(visible), external=len(ev), remaining=len(ev - {topic}), costs=counts,
                          lost=lost, shortened=shorter, outside=[c for c in new if not set(c[0]) <= ev])
        if not detail:
            print(free["books"][b]["lean"])
            print(given["books"][b]["lean"])
            print(b, "本书可见外给、另给", len(ev), len(ev)-1, "前后句数、文字数", counts,
                  "移去受诊者前件", len(shorter), "无需补句的来源和本书律", lost,
                  "含不可外给前件的余句", summary[b]["outside"])
    if not detail:
        print("全表外给、另给", len(external), len(external)-1, "本家释义移入后七书合计", totals)
    return dict(external=len(external), remaining=len(external - {topic}), topic=topic, totals=totals, summary=summary,
                free=free, given=given)


def main():
    from unified_reading import build
    parser = ArgumentParser(description=__doc__)
    scope = parser.add_mutually_exclusive_group()
    scope.add_argument("--book", choices=BOOKS, help="只核指定分书")
    scope.add_argument("--local-wu", action="store_true", help="仅比较吴氏两项试释归入本书前后的代价")
    scope.add_argument("--patient", action="store_true", help="四项本家释义及两项吴氏归属固定，比较预给受诊者前后")
    parser.add_argument("--scope", action="store_true", help="以合读为基准，比较吴氏汗禁与桂枝汤许可的限读")
    output = parser.add_mutually_exclusive_group()
    output.add_argument("--detail", action="store_true", help="显示最短表、逐撤反模型及分离和行长证据")
    output.add_argument("--stream", action="store_true", help="向标准输出写后一个读法的 Lean 证书，摘要写入标准错误")
    args = parser.parse_args()
    if args.local_wu and (args.scope or args.stream):
        parser.error("--local-wu 单独对照原合读两种归属，不与 --scope 或 --stream 合用")
    if args.patient and args.scope:
        parser.error("--patient 比较合读31的受诊者背景，--scope 另比较三条规则的前件")
    g = joined(read_document()["global"])
    reading = build(g)
    if args.local_wu:
        result = ownership(reading, args.detail)
    else:
        certificate = sys.stdout if args.stream else None
        with redirect_stdout(sys.stderr if args.stream else sys.stdout):
            if args.patient:
                result = patient(reading, args.detail, certificate)
            else:
                result = project(g, reading, books=[args.book] if args.book else None,
                                 detail=args.detail, scoped=args.scope, certificate=certificate)
    if args.detail:
        print(json.dumps(result, ensure_ascii=False, separators=(",", ":")))


if __name__ == "__main__":
    main()
