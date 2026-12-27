"""固定七书共同参数，对全部准入文字求每条律的极小触发集，再投到观察等菜单。"""
import argparse
from collections import Counter, defaultdict
from itertools import chain
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from application.library import Library, family, OBS
from application.versions import get_version
from application.coverage import role
from global_closure import consequences
from global_conflicts import legal, minimal_keys, CoverIndex, residual_indices
from global_ledger import require
from global_program import norm
from global_solver_families import _ZDD, Index
from unified_case import HISTORY
from unified_catalogue import usage

MENUS = ("观察", "加病史", "加分类", "不选方", "原域")
ASSESSED = ("当诊", "当诊和病史", "当诊含待考", "当诊病史含待考")
TABLES = Path(__file__).resolve().parents[2] / "application"
ATLAS = TABLES / "prescription_support.tsv"


def minimal(sets):
    group = set(sets)
    return frozenset(minimal_keys(group)) if len(group) > 1 else frozenset(group)


def symbolic(d, free, focus=None):
    """计算最小正向闭包，暂不以病例相抵剪枝。拒绝条件不产生新事实。"""
    from global_solver_families import _compact
    order = list(dict.fromkeys([a for a in d.table["families"]["profiles"]["joint"]["order"]
                                if a in free] + sorted(free)))
    z = _ZDD(order)
    heads = defaultdict(int, {x: z.single(x) for x in free})
    heads.update(dict.fromkeys(d.background, 1))
    rules = [(j, d.laws[j][0], d.laws[j][1]) for j in d.active if d.laws[j][1]]
    require(all(body and 0 not in body for body, _, _, _ in (d.laws[i] for i in d.active)),
            "须有非空前件且不以拒绝为前件")
    result = {}
    for turn in range(1, len(rules) + 2):
        changed = False
        for j, body, head in rules:
            value = 1
            for a in body:
                value = z.product(value, heads[a])
                if not value:
                    break
            result[j] = value
            new = z.union(heads[head], value)
            if new != heads[head]:
                heads[head] = new
                changed = True
        z.trim()
        if not changed:
            break
    require(not changed, "支持未收敛")
    if focus is not None:
        result = {k: result[k] for k in focus}
    nodes, root, entries = _compact(z, 0, result)
    record = Index(dict(order=order, root=root, nodes=nodes))
    table = {j: frozenset(frozenset(record.nth(i, r)) for i in range(record.counts[r]))
             for j, r in entries}
    return table, turn


def check_upper(d, free, table):
    """不读决策图。由送验的每律触发集重建各前件的覆盖，再查是否还有接不上的前件组合。"""
    require(table.keys() == {j for j in d.active if d.laws[j][1]}, "漏掉非拒绝律")
    hypotheses = defaultdict(set)
    for x in free:
        hypotheses[x].add(frozenset([x]))
    for x in d.background:
        hypotheses[x].add(frozenset())
    for j, rows in table.items():
        require(all(row <= free for row in rows) and minimal(rows) == rows, ("支持越界或非极小", j))
        hypotheses[d.laws[j][1]].update(rows)
    outside = set(chain.from_iterable(d.laws[j][0] for j in table))
    columns = {k: tuple(minimal(hypotheses[k])) for k in outside}
    # 每一步只用前缀扣除后的包含极小项。已知前缀加上较大项也只会是超集。
    shorten = {k: residual_indices(rows) for k, rows in columns.items() if len(rows) > 1}
    for j, rows in table.items():
        needs = sorted(d.laws[j][0], key=lambda x: len(columns[x]))
        cover = CoverIndex(rows)
        def search(i, taken):
            if cover.covered(taken):
                return True
            if i == len(needs):
                return False
            k = needs[i]
            xs = columns[k]
            choices = shorten[k](taken) if k in shorten else range(len(xs))
            return all(search(i+1, taken | xs[n]) for n in choices)
        require(search(0, frozenset()), ("有触发未覆盖", j))


class Supports:
    def __init__(self, certify=False, *, law=None, formula=None, pool="原域", given=()):
        self.lib = Library()
        d = self.d = self.lib.d
        free = d.external - d.background
        self.menus = {k: {x for x in free if d.atoms[abs(x)][0] in kinds}
                      for k, kinds in (("观察", OBS), ("加病史", OBS | HISTORY),
                                     ("加分类", OBS | HISTORY | {"class", "patient_class"}))}
        self.menus["不选方"] = {x for x in free if d.atoms[abs(x)][0] not in
                                ("formulation", "selected_formula")}
        self.menus["原域"] = free
        require(all(self.menus[a] < self.menus[b] for a, b in zip(MENUS, MENUS[1:])), "菜单")
        self.routes = {k: [self.lib._key(*a) for a in group] for k, group in self.lib.routes.items()}
        self.assessment = {}
        if pool in ASSESSED or certify:
            self.load_assessment()
        require(set(given) <= free, "给证须在固定受诊者后的原外给域")
        focus = None
        if law is not None:
            require(law in d.indices and d.laws[law][1], "须给有后件的生效律号")
            focus = {law}
        elif formula is not None:
            require(norm(formula) in self.routes, "此名未在用方律中")
            focus = {r["law"] for r in self.routes[norm(formula)]}
        raw, self.rounds = symbolic(d, self.menus[pool] | set(given), focus)
        if certify:
            check_upper(d, free, raw)
        self.initial = d.background | {d.laws[j][1] for j in d.solve(set())["trace"]}
        if certify:
            known, _, errors = consequences(d.laws, d.active, [sorted(d.background)])
            require(not errors and self.initial == {a for a, hits in known.items() if hits},
                    "固定背景的空给证闭包不同")
        by_input = defaultdict(list)
        for j, family in raw.items():
            for givens in family:
                by_input[givens].append(j)
        self.accept = {j: set() for j in raw}
        self.fail = Counter()
        self.trials = {}
        self.n = len(by_input)
        self.raw = sum(map(len, raw.values()))
        checked = []
        for givens, js in by_input.items():
            row = d.solve(givens)
            require(set(js) <= set(row["fired"]), ("原表回代时分支未触发", givens, js[:3]))
            if not legal(d.atoms, d.background | givens):
                self.fail["输入相抵"] += len(js)
            elif row["status"] != "model":
                self.fail["规则相抵"] += len(js)
                if certify:
                    d.replay_conflict(row, None)
            else:
                for j in js:
                    self.accept[j].add(givens)
                if row["available"]:
                    self.trials[givens] = row["available"]
                if certify:
                    checked.append(row)
                    if len(checked) >= 2048:
                        self.lib._check_rows(checked)
                        checked.clear()
        if certify and checked:
            self.lib._check_rows(checked)
        self.parts = defaultdict(list)
        self.fields = {}
        for j, rows in self.accept.items():
            body, head, kind, refs = d.laws[j]
            if kind != "direct" or not rows:
                continue
            for key, bits in refs.items():
                if not bits & d.mask or key not in self.lib.g["citations"]:
                    continue
                c = self.lib.g["citations"][key]
                if c["math"] != "bound" or usage(c)[2] not in ("rule", "confirmed", "necessary_forecast"):
                    continue
                f = self.lib.g["parameters"].get(key, {}).get(
                    "selected", self.lib.g["formulae"][c["formula"]])
                self.fields[key] = role(c, f)
                self.parts[key].append(j)

    def load_assessment(self):
        self.assessment = self.lib.assessment
        live = {x for x, info in self.assessment.items() if info["分层"] == "当诊"}
        self.menus["当诊"] = live
        self.menus["当诊和病史"] = live | {x for x, info in self.assessment.items() if info["分层"] == "病史"}
        uncertain = {x for x, row in self.assessment.items() if row["分层"] == "待考"}
        self.menus["当诊含待考"] = live | uncertain
        self.menus["当诊病史含待考"] = self.menus["当诊和病史"] | uncertain

    def supports(self, j, menu, *, new=False, branch=None):
        head = self.d.laws[j][1]
        rows = self.accept[j]
        if new and head in self.initial:
            return []
        option = branch and branch["option"]
        return [r for r in rows if r <= self.menus[menu] and (not new or head not in r)
                and (option is None or branch["target"] in self.trials.get(r, {}).get(option, ()))]

    def scope(self, menu):
        active = {j: self.supports(j, menu) for j in self.accept}
        cols = {k for k, js in self.parts.items() if any(self.supports(j, menu, new=True) for j in js)}
        offered, as_written, modes = set(), set(), Counter()
        supports = set()
        local, combinations = set(), 0
        chapters = set()
        for i, rx in enumerate(self.lib.g["recipes"]):
            if cols.intersection(rx["clauses"]):
                chapters.add(i)
        for k, routes in self.routes.items():
            for r in routes:
                cases = self.supports(r["law"], menu, branch=r)
                if cases:
                    modes[r["role"]] += 1
                    if r["role"] == "text":
                        offered.add(k)
                        supports.update(chain.from_iterable(cases))
                        combinations += len(cases)
                        if self.lib.recipes.get(k):
                            as_written.add(k)
                            for b, line in self.lib.recipes[k]:
                                version = get_version(b, line)
                                ids = {a["id"] for a in version["conditions"] if a["local"]}
                                if any(q["id"] in ids for q in r["basis"]):
                                    local.add((b, line))
        if self.assessment and menu == "观察":
            require(supports == self.assessment.keys(), "有未列或多列的方证支持项")
        return dict(可给文字=len(self.menus[menu]), 可触发律=sum(bool(xs) for xs in active.values()),
                    极小触发集按律计=sum(map(len, active.values())), 新增直接分项=len(cols),
                    按分书=Counter(k[:2] for k in cols), 按检索栏=Counter(self.fields[k] for k in cols),
                    用方支路=modes, 正文宜可方名数=len(offered), 有同名制本数=len(as_written),
                    宜可支持按支计=combinations, 宜可所用不同文字=len(supports),
                    有同条宜可的制本数=len(local), 直接推及制本分项的制本数=len(chapters),
                    可查同名制本处数=sum(len(self.lib.recipes[n]) for n in as_written),
                    方名=sorted(offered))

    def by_name(self, menu):
        """只对没有选言成员的正文宜可问单名。已经直接触发的其他正据随加证仍在。"""
        groups, fired = defaultdict(set), defaultdict(set)
        for name, routes in self.routes.items():
            for branch in routes:
                if branch["role"] != "text":
                    continue
                j = branch["law"]
                for e in self.supports(j, menu, branch=branch):
                    require(branch["option"] is None, "含真析取的菜单须重求成员可用性")
                    groups[name].add(e)
                    fired[j].add(name)
        result = {}
        for name, family0 in groups.items():
            rows = []
            for support in sorted(minimal(family0), key=lambda t: (len(t), sorted(t))):
                claims = self.d.solve(support)
                active = {j: sorted(fired[j]) for j in claims["fired"] if j in fired}
                names = set(chain.from_iterable(active.values()))
                require(name in names and all((k in names) == any(e <= support for e in family)
                                               for k, family in groups.items()), "方名覆盖不一致")
                rows.append(dict(有号项=sorted(support), 同时触发=active, 另有方名=sorted(names - {name})))
            result[name] = rows
        return result

    def atlas(self):
        """每支各自的极小支持。多个来源合并为同一方名时还须再取极小。"""
        menus = ("当诊", "当诊和病史", "观察")
        rows = []
        for name, routes in self.routes.items():
            for branch in routes:
                if branch["role"] != "text":
                    continue
                j = branch["law"]
                columns = [self.supports(j, m, branch=branch) for m in menus]
                if not columns[-1]:
                    continue
                label = "桂枝汤" if name == "guizhi" else name
                refs = [q["id"] for q in branch["basis"] if q["layer"] == "正文"]
                line = [j, branch["target"], label, " ".join(refs)]
                for col in columns:
                    example = min((sorted(e) for e in col), key=lambda u: (len(u),u), default=None)
                    line.extend([len(col), "-" if example is None else len(example),
                                 "-" if example is None else " ".join(map(str, example))])
                rows.append(line)
        header = ["律号","后件","方名","正文分项"] + [
            m+t for m in menus for t in ("极小组数","最少项数","最少组一例")]
        return "\n".join("\t".join(map(str, r)) for r in [header, *sorted(rows)]) + "\n"

    def search(self, js, pool, givens, allowed):
        d = self.d
        require(givens <= self.menus["原域"] and legal(d.atoms, givens) and
                d.solve(givens)["status"] == "model", "已有给证越界或已相抵")
        if allowed is not None:
            require(allowed <= self.menus[pool], "补充条件不在所选菜单")
        else:
            allowed = self.menus[pool]
        def eligible(row, opt):
            return row["status"] == "model" and (opt is None or opt["option"] is None or
                   opt["target"] in row["available"].get(opt["option"], ()))
        options = defaultdict(set)
        for j, branch in js:
            for report in self.accept[j]:
                rest = report - givens
                if rest <= allowed and eligible(d.solve(rest | givens), branch):
                    options[rest].add(j)
        result = sorted(minimal(options), key=lambda x: (len(x), sorted(x)))
        answer = []
        for r in result:
            tested = d.solve(r | givens)
            bases = [j for j, opt in js if j in tested["fired"] and eligible(tested, opt)]
            require(options[r] <= set(bases), "未得到推导")
            answer.append(dict(新增=sorted(r), 触发=bases))
        if result:
            model = d.solve(result[0] | givens)
            for j, opt in js:
                if j in model["fired"] and opt and opt["option"] is not None and eligible(model, opt):
                    model["chosen"][opt["option"]] = opt["target"]
                    model["model"] = family(d,model)["may"]
            self.lib._check_rows([model])
            trace = [{"律号": j, "前件": d.laws[j][0], "后件": d.laws[j][1]} for j in model["trace"]]
        else:
            model = trace = None
        atoms = givens | set(chain.from_iterable(result))
        return dict(菜单=pool, 已给=sorted(givens), 原律号=[j for j, _ in js],
                    极小组数=len(result), 最少补项=min(map(len, result), default=None),
                    全部极小组=answer, 解释={a: d.atoms[abs(a)] for a in sorted(atoms)},
                    逐项判读={a:self.assessment[a] for a in sorted(atoms) if a in self.assessment},
                    首组闭包=trace, 首组见证=model,
                    来源={j:{k:self.lib.origin(k) for k,bits in d.laws[j][3].items() if bits & d.mask}
                        for j, _ in js})

    def query(self, menu, law, formula, given, allowed):
        if law is not None:
            require(law in self.accept, "须给有后件的生效律号")
            js = [(law, None)]
        else:
            require(norm(formula) in self.routes, "此名未在用方律中")
            js = [(r["law"], r) for r in self.routes[norm(formula)] if r["role"] == "text"]
        return self.search(js, menu, frozenset(given), None if allowed is None else set(allowed))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--menu", choices=MENUS+ASSESSED, default="观察")
    p.add_argument("--given", type=int, nargs="*", default=[])
    p.add_argument("--allow", type=int, nargs="*")
    cmd = p.add_mutually_exclusive_group(required=True)
    cmd.add_argument("--check", action="store_true")
    cmd.add_argument("--list", action="store_true")
    cmd.add_argument("--names", action="store_true", help="按方名合并，查能否只得一名")
    cmd.add_argument("--law", type=int)
    cmd.add_argument("--formula")
    args = p.parse_args()
    if args.names and args.menu not in (*ASSESSED, "观察"):
        p.error("单名试验只验观察栏及所判读的当诊、病史范围")
    if (args.check or args.list or args.names) and (args.given or args.allow is not None):
        p.error("给定已有资料或限定补项时，需明确所求的律或方名")
    study = Supports(args.check, law=args.law, formula=args.formula,
                     pool="原域" if args.check else args.menu, given=args.given)
    if args.check:
        print("闭包至稳定轮", study.rounds, "极小支持按律计", study.raw, "不同输入", study.n, study.fail)
        print("按方名支持所用文字取证", Counter(r["分层"] for r in study.assessment.values()))
        require({j for j, rows in study.accept.items() if not rows} ==
                {27001, 38735, 46450, *range(53314, 53319)}, "原域中无可行输入的非拒绝律")
        require(not any(study.d.atoms[abs(study.d.laws[j][1])][0] in ("formulation", "selected_formula")
                        for j in study.accept), "存在自动指定制本或选方名的后件")
        expected = {"观察": (1527, 24146, 1291, 75), "加病史": (1773, 25291, 1511, 87),
                    "加分类": (2567, 50233, 2228, 148), "不选方": (42304, 123473, 39900, 361),
                    "原域": (53186, 139008, 50245, 361), "当诊": (338, 1926, 257, 28),
                    "当诊和病史": (458, 11385, 359, 49), "当诊含待考": (351, 2115, 268, 33),
                    "当诊病史含待考": (482, 12290, 381, 59)}
        for m in MENUS + ASSESSED:
            info = study.scope(m)
            info.pop("方名")
            print(m, info)
            require(tuple(info[k] for k in ("可触发律", "极小触发集按律计", "新增直接分项", "正文宜可方名数"))
                    == expected[m], ("范围变化", m))
        case = study.query("当诊", None, "桂枝汤", [], None)
        require(case["最少补项"] == 3 and case["全部极小组"][0]["新增"] == [-6434, 3289, 38743]
                and 27332 in case["首组见证"]["fired"], "太阴桂枝汤路径")
        require(study.query("观察", 24521, None, [], None)["极小组数"] == 0, "误以另一条同名为本条")
        require(study.query("观察", 24521, None, [34927, 23872, 3848, 721],
                            [34120, 7549])["最少补项"] == 2, "〔13〕据已有资料补证")
        require(ATLAS.read_text(encoding="utf8") == study.atlas(), "逐支用方支持与原表不符")
        for menu, expected in (("观察", (2608, 67)), ("当诊", (102, 21)), ("当诊和病史", (1000, 44)),
                               ("当诊含待考", (164, 25)), ("当诊病史含待考", (1239, 51))):
            names = study.by_name(menu)
            size = sum(map(len, names.values()))
            single = sum(any(not r["另有方名"] for r in rows) for rows in names.values())
            require((size, single) == expected, ("单名变化", menu))
            print(menu, "按名极小支持", size, "可单独出现", single)
    elif args.names:
        print(json.dumps(study.by_name(args.menu), ensure_ascii=False))
    elif args.list:
        print(json.dumps(study.scope(args.menu), ensure_ascii=False))
    else:
        print(json.dumps(study.query(args.menu, args.law, args.formula, args.given, args.allow), ensure_ascii=False))


if __name__ == "__main__":
    main()
