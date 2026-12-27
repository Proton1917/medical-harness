"""H2 揭示后的信息界。只研究给定签名能否带回原方名，不作留出预测。"""
import argparse
from functools import lru_cache
from itertools import combinations, product
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from application.diagram import atom, opposite, require
from application.external import indexed, words


def data(with_class, fill):
    inp, ref = indexed("input"), indexed("answer")
    rows = {}
    for k, r in ref.items():
        if "C" not in r["层"] or r["取名"] == "排" or r["方名"] == ".":
            continue
        facts = words(inp[k]["观察签名"])
        if with_class:
            facts |= words(inp[k]["病类签名"])
        # 考察同次同所指的两项单向读法。补全时的逆否只限论域内取值。
        for a, b in (("自汗", "汗出"), ("渴甚", "口渴")):
            if a in facts:
                facts.add(b)
            if fill and "!" + b in facts:
                facts.add("!" + a)
        require(all(opposite(x) not in facts for x in facts), k)
        rows[k] = (frozenset(facts), frozenset(words(r["方名"])))
    return rows


def maximal(sets):
    out = []
    for s in sorted(set(sets), key=lambda m: (-bin(m).count("1"), m)):
        if s and not any((t & s) == s for t in out):
            out.append(s)
    return tuple(sorted(out))


class Panel:
    def __init__(self, with_class, fill):
        rows = data(with_class, fill)
        self.ids = tuple(rows)
        self.fill = fill
        self.signs, self.refs = zip(*rows.values())
        self.keys = sorted({atom(s) for group in self.signs for s in group})
        self.masks = {}
        for q in self.keys:
            pos, neg, miss = (sum((1 << i) for i, signs in enumerate(self.signs) if flag(signs))
                              for flag in (lambda s: q in s, lambda s: "!" + q in s,
                                           lambda s: q not in s and "!" + q not in s))
            self.masks[q] = (pos | miss, neg | miss) if fill else (pos, neg, miss)
        self.all = (1 << len(rows)) - 1
        require(all(a == b or not a & b for a, b in combinations(self.refs, 2)), "参照不能按同组计")
        self.classes = tuple(sum(1 << i for i, other in enumerate(self.refs) if other == x)
                             for x in dict.fromkeys(self.refs))

    def names(self, cell):
        return [x for i, x in enumerate(self.ids) if cell & (1 << i)]

    def outputs(self, cell):
        return {y for i, y in enumerate(self.refs) if cell & (1 << i)}

    def cost(self, cell):
        return sum(bool(c & cell) for c in self.classes)

    def ask(self, cells, q):
        return maximal(cell & m for cell in cells for m in self.masks[q])

    def partition(self, questions):
        cells = (self.all,)
        for q in questions:
            cells = self.ask(cells, q)
        return cells

    def measure(self):
        worst = max(self.partition(self.keys), key=self.cost)
        width = self.cost(worst)
        # 穷尽比最少数小的菜单及最少层，不靠一次贪心选择判最小。
        menus, killed = [], []
        for n in range(len(self.keys)+1):
            best = len(self.keys) + len(self.ids)
            for qs in combinations(self.keys, n):
                w = max(map(self.cost, self.partition(qs)))
                best = min(w, best)
                if w == width:
                    menus.append(qs)
            killed.append(best)
            if menus:
                break

        @lru_cache(None)
        def optimum(g):
            if self.cost(g) <= width:
                return 0, {"cases": self.names(g), "choices": sorted(min(x) for x in self.outputs(g))}
            best = len(menus[0]) + 1
            tree = None
            for q in self.keys:
                kids = [g & m for m in self.masks[q]]
                if g in kids:
                    continue
                val = 1 + max(optimum(child)[0] for child in kids if child)
                if val < best:
                    best = val
                    tree = {"question": q, "results": {v: optimum(child)[1] for child, v in
                            zip(kids, ("+", "-", ".")) if child}}
            require(tree, "全问仍不足")
            return best, tree

        depth, tree = optimum(self.all)
        return dict(ids=self.ids, kind="补全" if self.fill else "录入", fields=self.keys,
                    width=width, tight=self.names(worst), classes=sorted(sorted(x) for x in self.outputs(worst)),
                    static=n, minimal=menus, curve=killed, adaptive=depth, tree=tree)

    def verify(self, result):
        # 从逐行字面重建实际可同报的案组，不读主算法的掩码。
        literal = [{atom(t): "-" if t.startswith("!") else "+" for t in s} for s in self.signs]
        rows = range(len(literal))
        width = result["width"]
        implications = (("自汗", "汗出"), ("渴甚", "口渴"))

        def consistent(answers):
            record = dict(answers)
            return not self.fill or all(record.get(u) != "+" or record.get(v) != "-"
                                        for u, v in implications)

        def classes(ix):
            return {self.refs[i] for i in ix}

        def passes(group, qs):
            if not self.fill:
                return len({tuple(literal[i].get(q) for q in qs) for i in group}) == 1
            return all(len({literal[i][q] for i in group if q in literal[i]}) <= 1 for q in qs)

        def brute(qs):
            if self.fill:
                # 另从受两条蕴含约束的联合报告重算，未记的位可向两侧扩充。
                largest = 0
                for answers in product("+-", repeat=len(qs)):
                    given = tuple(zip(qs, answers))
                    if consistent(given):
                        cell = [i for i in rows if all(literal[i].get(q, v) == v for q, v in given)]
                        largest = max(largest, len(classes(cell)))
                return largest
            cells = [tuple(rows)]
            for q in qs:
                cells = {tuple(i for i in cell if literal[i].get(q, ".") == answer)
                         for answer in "+-." for cell in cells}
            return max(len(classes(g)) for g in cells)

        tight = [self.ids.index(k) for k in result["tight"]]
        require(passes(tight, self.keys) and len(classes(tight)) == width == brute(self.keys), "宽度界")
        for n, target in enumerate(result["curve"]):
            costs = {q: brute(q) for q in combinations(self.keys, n)}
            require(min(costs.values()) == target, "静态下界")
            require((n == result["static"]) == (target == width), "过早达到")
        require({q for q, v in costs.items() if v == width} == set(result["minimal"]), "最少菜单")
        def follow(i, node, depth):
            if "question" not in node:
                require(self.ids[i] in node["cases"] and len(node["choices"]) <= width and
                        self.refs[i].intersection(node["choices"]), "叶不能命中原选")
                return depth
            q = node["question"]
            return max(follow(i, node["results"][t], depth+1)
                       for t in literal[i].get(q, "+-" if self.fill else "."))

        @lru_cache(None)
        def resists(group, n, seen=()):
            if len(classes(group)) <= width:
                return False
            if n == 0:
                return True
            values = "+-" if self.fill else "+-."
            prior = dict(seen)
            return all(any((q not in prior or prior[q] == v) and consistent(seen + ((q, v),)) and
                           resists(tuple(i for i in group if literal[i].get(q, v if self.fill else ".") == v),
                                   n-1, seen + ((q, v),) if self.fill else ())
                           for v in values) for q in self.keys)
        d = result["adaptive"]
        require(max(follow(i, result["tree"], 0) for i in rows) == d and
                (not d or resists(tuple(rows), d-1)), "适应上界或下界")


def run():
    source = Path(__file__).resolve().parents[2] / "MedicalHarness/Application/Width.lean"
    panel_text = source.read_text(encoding="utf8").split("def sample : List Entry := [\n", 1)[1]
    rows = {}
    for line in panel_text.split("⟩]\n", 1)[0].splitlines():
        key, pos, neg, names = json.loads("[" + line.strip().removeprefix("⟨").removesuffix("⟩,") + "]")
        require(key not in rows and not set(pos) & set(neg), key)
        rows[key] = frozenset(pos + ["!" + t for t in neg]), frozenset(names)
    require(rows == data(True, True), "证明用表与医案判读不符")
    books = {}
    for with_class, fill in product((False, True), repeat=2):
        panel = Panel(with_class, fill)
        result = panel.measure()
        panel.verify(result)
        key = ("含病类" if with_class else "仅四诊") + result["kind"]
        books[key] = result
    require([(r["width"], r["static"], r["adaptive"]) for r in books.values()] ==
            [(4, 5, 5), (11, 3, 3), (3, 5, 5), (11, 3, 3)], "最少界变动")
    return books


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--check", action="store_true")
    ns = p.parse_args()
    all_rows = run()
    if ns.check:
        for label, row in all_rows.items():
            print(label, row["width"], row["tight"], row["curve"], row["adaptive"],
                  len(row["minimal"]), row["minimal"][:2])
    else:
        print(json.dumps(all_rows, ensure_ascii=False))
