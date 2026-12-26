"""求解器的逻辑对照。例子不作为分书事实。加 --lean 输出内核重放用的 Lean 源码。"""
import argparse
from copy import deepcopy
from itertools import product

from global_solver import (case_groups, closure, cover, dependencies, exactly_one,
                           implies, lean_certificate, lean_cover, query, solve,
                           solve_cases, verify, verify_cover)


def require(ok, label):
    if not ok:
        raise ValueError("联合求解检查失败 " + label)


def group(name, *clauses, optional=False):
    return {"id": name, "sources": ["逻辑对照"], "clauses": list(clauses), "optional": optional}


def check():
    rules = [group("AB", implies(["a"], "b"), optional=True),
             group("BC", implies(["b"], "c"), optional=True),
             group("AC", implies(["a"], "-c"), optional=True)]
    rules[0]["sources"].append("另一引证")
    full = [group("A", ["a"])] + rules
    result = cover(full)
    require((result["sat"], result["unsat"]) == (7, 1), "三条规则与实例")
    require(result["conflicts"][0]["enabled"] == ["AB", "BC", "AC"], "最小冲突")
    require(solve(rules)["status"] == "sat" and query(rules, "a")["status"] == "已反驳",
            "撤去实例后前件不可达")
    require(query(full, "unrelated")["status"] == "前提矛盾", "矛盾前提不能推出任意结论")
    require(cover([dict(g, sources=g["sources"][:1]) for g in full]) == result, "多处引证共用规则")
    require(cover([dict(g, display="改显示名") for g in full]) == result, "改显示名不改命题")
    cycle = [group("loop", ["-a", "b"], ["-b", "a"])]
    require(not closure(cycle)["atoms"] and query(cycle, "a")["status"] == "前提不足" and
            closure(cycle, seeds=["b"])["atoms"] == ["a", "b"], "成环无起点")
    readings = [group("reading", *exactly_one(["x", "y"]))]
    require(query(readings, "y", assumptions=["x"])["status"] == "已反驳" and
            solve(readings, assumptions=["x", "y"])["status"] == "unsat", "互斥读法")

    cases = {"正": ["input"], "反": ["-input"]}
    inputs = [group("share", ["-input", "theta"], ["input", "-theta"])]
    shared = solve_cases(inputs, ["theta"], cases)
    require(shared["certificate"]["status"] == "unsat" and
            solve_cases(inputs, [], cases)["certificate"]["status"] == "sat", "禁止逐例换解释")
    relaxed = [group("allow", ["-input", "theta"], ["input", "h"])]
    fit = solve_cases(relaxed, ["theta"], cases)
    require(fit["shared"] == {"theta": True} and fit["cases"]["反"]["h"], "同一解释不同补全")
    independent = [group("a", ["a"]), group("c", ["-c"])]
    joint = [*independent, *rules[:2]]
    require(len(dependencies(independent)) == 2 and len(dependencies(joint)) == 1
            and solve(joint)["status"] == "unsat", "跨分量约束")
    require(not verify(joint, solve(joint, [])), "关闭对应后冒充全套启用")
    private = [*independent, rules[0], group("BC", ["-b2", "c"], optional=True)]
    require(not verify(joint, solve(private)), "改用私有原子")

    clause = [group("fixed", ["a"], ["-b"])]
    witness = solve(clause)
    for fake in ({"a": True, "b": True}, {"a": False, "b": False}, {"a": True}, {}):
        require(not verify(clause, dict(witness, model=fake)), "假见证或空域")
    forged = deepcopy(result)
    forged["conflicts"][0]["certificate"]["proof"] = [0]
    require(not verify_cover(full, forged), "伪造反证叶")
    forged = deepcopy(result)
    forged["components"][0]["tree"] = ["sat", 0]
    require(not verify_cover(full, forged), "漏分支")
    forged = deepcopy(result)
    forged["conflicts"][0]["deletions"].pop("AB")
    require(not verify_cover(full, forged), "漏逐删见证")

    # 全部八个可选子句组成 256 种选择。使用独立真值表比较每一组判定。
    small = [group(str(i), c, optional=True) for i, c in enumerate(
        [["a"], ["-a"], ["b"], ["-b"], ["a", "b"], ["-a", "b"], ["a", "-b"], ["-a", "-b"]])]
    check_all = cover(small)
    count = 0
    for flags in product([False, True], repeat=len(small)):
        enabled = {g["id"] for g, on in zip(small, flags) if on}
        cs = [g["clauses"][0] for g in small if g["id"] in enabled]
        sat = any(all(x in c or y in c for c in cs) for x, y in product(["a", "-a"], ["b", "-b"]))
        conflict = any(set(core["enabled"]) <= enabled for core in check_all["conflicts"])
        require(sat != conflict and sat == (solve(small, enabled)["status"] == "sat"),
                "真值表与冲突覆盖")
        count += sat
    require(check_all["sat"] == count, "覆盖计数")
    return {"chain": (full, result), "truthTable": (small, check_all),
            "common": (case_groups(inputs, ["theta"], cases), shared["certificate"]),
            "possible": (case_groups(relaxed, ["theta"], cases), fit["certificate"])}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    checks = check()
    if args.lean:
        print("import MedicalHarness.Global.Solver\nopen MedicalHarness.Global.Solver")
        for name, (groups, cert) in checks.items():
            print((lean_cover if "conflicts" in cert else lean_certificate)(groups, cert, name))
    else:
        print("逻辑对照、证书错误对照和 256 种开关组合均通过。")


if __name__ == "__main__":
    main()
