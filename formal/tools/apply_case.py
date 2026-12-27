"""给定一份病史，按书和读法同时问诊察、病机、方证、制本及复察。仅作文本研究。"""
import argparse
import json
import sys
from application.diagram import atom, require, at_index, unpack
from application.engine import solve, verify, specification
from application.examples import cases, example
from application.paths import OPTIONS, START, AFTER, domain_kind


def parse(raw):
    def unique(pairs):
        obj = dict(pairs)
        require(len(obj) == len(pairs), "重复的输入字段")
        return obj
    return json.loads(sys.stdin.read() if raw == "-" else raw, object_pairs_hook=unique)


def compact(out):
    """摘要中只列有直接依据或已通过审查的项，所有未定与相反见证见完整结果。"""
    rows = {}
    for n, family in out["readings"].items():
        views = {}
        for school, v in family["views"].items():
            if v["status"] == "相抵":
                views[school] = dict(状态=v["status"], 原因=v["conflict"]["kind"],
                                     极小组=v["conflict"]["core"])
                continue
            direct = {}
            for key, rule in family["scheme"]["rules"].items():
                if key in v["proof"] and rule["kind"] not in ("约束", "决定", "决定投影", "缺口"):
                    direct.setdefault(rule["kind"], {})[key] = rule["title"]
            view = dict(状态=v["status"], 有据=direct, 指征=v["positive"], 受阻=v["blocked"],
                        共同决定=v["common"], 共同投影=v["names"], 至少一份可行=v["possible"],
                        无方案解释=v["answers"]["noAction"]["status"])
            if v.get("supplements"):
                view["补足前件"] = {k: {"极小组": u["count"], "最少项": u["size"],
                                        "最少组数": u["shortest_count"], "一例": u["one"]}
                                 for k, u in v["supplements"].items()}
            views[school] = view
        if "as_of_first" in family:
            first = family["as_of_first"]
            views["初诊时的共同决定"] = first.get("common", first["status"])
        if "across_sources" in family:
            common = family["across_sources"]
            views["两家独立结果取交"] = {"共同投影": common["names"], "同一制本或决定号": common["common"]}
        rows[n] = views
    result = {"本次给证": out["record"]["facts"], "读法": rows, "相抵读法": out["inconsistent"]}
    if out["feasible"]:
        result["所有有解读法均可取"] = out["common"]
        result["所有有解读法的共同投影"] = out["shared_names"]
    if "review" in out:
        result["制本"] = {k: dict(原列=[x["raw"] for x in v["slots"]], 原量比=v["ratios"]["original"],
                                  合乎指定方文=v["matches"], 审查={n: g["status"] for n, g in v["gates"].items()},
                                  缺项=v["gaps"]) for k, v in out["review"]["versions"].items()}
        result["审查范围"] = out["review"]["limits"]
    if "exposure" in out:
        result["实服核查"] = {k: v for k, v in out["exposure"].items() if k != "sources"}
    return result


def trace(out, target):
    result = {}
    for name, family in out["readings"].items():
        spec, report = family["scheme"], family["views"]["joint"]
        if report["status"] == "相抵":
            result[name] = {k: v for k, v in report["conflict"].items() if k != "base"}
            continue
        if target not in spec["rules"]:
            result[name] = {"本项可供检索的下一步": spec["uses"].get(target, [])}
            continue
        seen, sources, evidence = {}, {}, {}

        def follow(k):
            key = atom(k)
            if key in seen:
                return
            if key in spec["rules"]:
                row = spec["rules"][key]
                basis = report["proof"].get(k)
                seen[key] = dict(row, 实际依据=basis, 判定=report["answers"].get(key, {}).get("status"))
                for s in row["sources"]:
                    sources[s] = spec["sources"][s]
                for term in basis if basis is not None else (s for clause in row["any"] for s in clause):
                    follow(term)
            elif k in out["record"]["by_fact"]:
                evidence[k] = out["record"]["by_fact"][k]
            elif k in report["proof"]:
                for cause in report["proof"][k]:
                    if cause != k:
                        i = spec["links"].index([cause, k]) + 1
                        follow(cause)
                        item = spec["rules"][f"link{i}"]
                        for s in item["sources"]:
                            sources[s] = spec["sources"][s]
            else:
                evidence[k] = "查到反面" if ("!" + key if k == key else key) in report["proof"] else "未给"
        follow(target)
        result[name] = {"判定": report["answers"].get(target), "自由项": report["certificate"]["order"],
                        "路径": seen, "记录号": evidence, "来源": sources,
                        "补证": report["supplements"].get(target)}
    require(any("判定" in r or "core" in r or r.get("本项可供检索的下一步") for r in result.values()),
            "没有对应的判断、分项或前件 " + target)
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    cmd = p.add_mutually_exclusive_group(required=True)
    cmd.add_argument("--case", help="JSON，减号从标准输入读取")
    cmd.add_argument("--example", choices=cases(), help="运行条文设例")
    cmd.add_argument("--input", choices=cases(), help="显示设例的原始输入")
    cmd.add_argument("--list", action="store_true", help="给证菜单、解释开关与可问判断")
    cmd.add_argument("--verify", metavar="JSON", help="回读完整结果，减号从标准输入读取")
    cmd.add_argument("--check", action="store_true", help="实际运行设例、开放补全及反例核对")
    display = p.add_mutually_exclusive_group()
    display.add_argument("--brief", action="store_true", help="只看结论与检验范围")
    display.add_argument("--why", help="按判断号查证，或由分项和输入反查直接受影响的判断")
    p.add_argument("--nth", type=int, help="配合 --why 按图的顺序取一组补证，从零起")
    args = p.parse_args()
    if args.nth is not None and (not args.why or args.nth < 0 or
                                (args.case is None and args.example is None)):
        p.error("--nth 须配合病例与 --why 给出非负序号")
    if args.check:
        from application.tests import check
        return check()
    if args.list:
        return {"设例": list(cases()), "读法": OPTIONS,
                **{p: {"输入": {k: domain_kind(k) for k in keys},
                       "问题": {k: r["title"] for k, r in specification({}, p, (), "joint")["rules"].items()}}
                   for p, keys in (("初诊", START), ("复察", AFTER))}}
    if args.input:
        return example(args.input)
    if args.verify is not None:
        data = parse(args.verify)
        verify(data)
        return {"核对": "通过", "有解读法": data["feasible"], "相抵读法": data["inconsistent"]}
    data = solve(example(args.example) if args.example else parse(args.case))
    if args.nth is not None:
        result = {}
        for name, family in data["readings"].items():
            v = family["views"]["joint"]
            s = v.get("supplements", {}).get(args.why)
            if s and args.nth < s["count"]:
                keys = v["certificate"]["order"]
                result[name] = dict(总组数=s["count"], 序号=args.nth,
                                    补证=at_index(keys, unpack(keys, s["family"]), args.nth))
        require(result, "无此序号或目标未列入 supplement")
        return result
    return compact(data) if args.brief else trace(data, args.why) if args.why else data


if __name__ == "__main__":
    try:
        print(json.dumps(main(), ensure_ascii=False, allow_nan=False, separators=(",", ":")))
    except (KeyError, ValueError, TypeError, IndexError, AttributeError) as err:
        sys.exit("输入或核对失败　" + str(err))
