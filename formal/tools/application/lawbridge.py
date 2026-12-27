"""用 G4 原表逐诊核对两书主例。表内判断只供文献研究。"""
import argparse
from collections import Counter, defaultdict
from itertools import combinations
import json
from pathlib import Path
import sys

TOOLS = Path(__file__).resolve().parents[1]
if str(TOOLS) not in sys.path:
    sys.path.insert(0, str(TOOLS))
from global_conflicts import legal
from global_ledger import require
from unified_case import Corpus, Diagnosis
from unified_projection import package

# 一行只约束一个决定时点。相邻行的资料不自动累积，明给病类与注文论域另列。
E = {23872, 3848, 721}
SH13 = E | {34120, 7549, 34927}
SH2 = SH13 | {26541}
SH12 = {35111, 35113, 35115, 35116, 35117, 35118, 35119}
WB3 = E | {35505, 6917, 49680, 49681, 49682}
WB4 = E | {6046, 36559, 49490, 21590}
EXCEPT = {-49492, -49493, -49494, -49497}
WB5 = {49685, 36559, 49965, 49966, 49967}
WB7 = {50068, 50069, 17898, 39475, 2445, 50070}
COMMENT = {50072, 43405, 50075, 50077, 49337, 50080}
CASES = {
    "start": E, "spontaneous": {23872, 3848, 35505},
    "sh1": E | {3289, 37283, 33774}, "sh1-class": E | {34927},
    "sh-wind": E | {7549, 26541}, "sh-fever": E | {7549, 26541, 34120},
    "sh13": SH13, "sh2": SH2, "sh12": SH2 | SH12, "sh12-alone": {35110} | SH12,
    "sh-form": {35121}, "sh-after": {35121, 35154, 35155},
    "sh-stop": {35121, 35154, 35155, 721}, "sh-again": {35121, 35154, -35158},
    "wb2": E | {48727}, "wb3-seen": WB3 | {49679},
    "wb3": WB3 | {49679, 49678}, "wb3-cun": WB3 | {49683, 49678},
    "wb3-comment": WB3 | {49679, 49678, 49689, 49691, 49693, 6489},
    "yang-head": E | {49709}, "yin-head": E | {49711},
    "wb4-permit": E | {48727, 6046, 36559}, "wb4-open": WB4,
    "wb4": WB4 | EXCEPT, "wb4-excluded": WB4 | {49493},
    "wb4-cool": {21590, 49490, 36198, -33774, 6434} | EXCEPT,
    "wb-form": {49785}, "wb5": WB5 | {49968}, "wb5-reduce": WB5 | {49970},
    "wb5-comment": WB5 | {49968, 49975},
    "wb7-seen": WB7, "wb7": WB7 | {49685}, "wb7-comment": WB7 | {49685} | COMMENT,
    "wb7-other": (WB7 - {50069}) | {49685, 3515, 36230, 51147, 51253, 51254},
    "wb7-reduce": {50087, 50098}, "wb7-repeat": {50087, 49832, -50100},
    **{f"wb9-{i}": {49685, x} for i, x in enumerate([50128, 5329, -6434, -721], 1)},
    "wb7-conflict": WB7 | {49685, -6434},
    "pulse": E | {3289}, "pulse-warm": E | {3289, 48727},
    "pulse-taiyin": E | {3289, 49685}, "both": SH13 | WB4 | EXCEPT,
}
BOOKS = ("SH", "WB", "joint")
SOURCE = {"SH": ("伤寒杂病论", [171, 173, 193, 194, 195, 196, 198]),
          "WB": ("温病条辨", [*range(92, 108), *range(114, 120), 124, 125])}


class Bridge:
    def __init__(self):
        self.c = Corpus()
        self.d = d = Diagnosis(self.c, "joint", "joint")
        self.rules = {"joint": d.indices}
        self.scope = {"joint": range(1, len(d.atoms))}
        for book in BOOKS[:2]:
            vocab, ids, opts, _ = package(self.c.g, "joint", book)
            self.scope[book], self.rules[book] = vocab, set(ids)
            require(d.person in vocab and self.rules[book] <= d.indices and
                    {o["source"] for o in opts} ==
                    {o["source"] for o in d.options.values() if o["denial"] in self.rules[book]},
                    ("分书范围改变", book))
        d.used, d.used_options, d.terms = set(), set(), set(d.background)
        index = defaultdict(list)
        for j in d.active:
            for ref, bits in d.laws[j][3].items():
                if bits & d.mask:
                    for key in self.c.origin(ref)["items"]:
                        index[key].append((j, ref))
        self.items = {}
        for book, (file, lines) in SOURCE.items():
            raw = (TOOLS.parents[1] / "corpus" / (file + ".txt")).read_text().splitlines()
            rows = [v for k, v in self.c.locations.items() if k.startswith(book) and v["line"] in lines]
            require([v["line"] for v in rows] == lines, ("底本行有异", book))
            for loc in rows:
                require(loc["text"] == raw[loc["line"] - 1], loc["key"])
                for it in loc["items"]:
                    key = it["id"]
                    self.items[key] = dict(self.c.item(key, "joint"), laws=index[key])

    def project(self, book, values):
        return {x for x in values if abs(x) in self.scope[book]}

    def trial(self, book, facts, omit=(), selected=None):
        """逐项重放拒绝或逐律回代模型。两书不读的公共常量留在背景，展示时投影。"""
        d = self.d
        rules = self.rules[book] if selected is None else selected
        row = d.checked_row(self.project(book, facts), set(omit), rules)
        row["outside"] = sorted(facts - set(row["input"]))
        if row["status"] == "model":
            known = d.background | set(row["input"])
            for j in row["trace"]:
                need, head = d.laws[j][:2]
                require(j in rules and known.issuperset(need) and head not in known, ("推导顺序", j))
                known.add(head)
            require(known | set(row["chosen"].values()) == set(row["model"]), "见证与推导及析取选择不符")
            row["closure"] = sorted(self.project(book, known))
            row["model"] = sorted(self.project(book, row["model"]))
        return row

    def run(self, facts, asks=()):
        d = self.d
        require(facts <= d.external and legal(d.atoms, facts | d.background), ("非法给证", facts))
        results = {}
        for book in BOOKS:
            base = self.trial(book, facts)
            results[book] = base
            if base["status"] != "model":
                continue
            base["tests"] = {}
            for q in asks:
                require(q in self.scope["joint"], ("查询号不在原表", q))
                if q not in self.scope[book]:
                    base["tests"][q] = "outside"
                    continue
                tests = dict(positive=self.trial(book, facts | {q}),
                             negative=self.trial(book, facts | {-q}),
                             neither=self.trial(book, facts, {q, -q}))
                base["tests"][q] = tests
                require(any(t["status"] == "model" for t in tests.values()), ("无可行读数", q))
            candidates = {j: sorted(set(d.laws[j][0]) - set(base["closure"]))
                          for j in self.rules[book] if abs(d.laws[j][1]) in asks}
            d.used.update(candidates)
            base["missing"] = candidates
        return dict(given=sorted(facts), results=results)

    def loss(self):
        """以强制取得吴氏原解未取的一项反证完整恢复。穷举指定三项补充。"""
        wb, sh = self.scope["WB"], self.scope["SH"]
        extra = sorted(SH13 - E)
        outcomes = []
        for n in range(len(extra) + 1):
            for more in combinations(extra, n):
                row = self.run(E | set(more))
                require(all(not v["available"] for v in row["results"].values()), "最小闭包含选支")
                s, w, j = (set(row["results"][k]["model"]) for k in BOOKS)
                only = {35114} if n == len(extra) else set()
                require(self.project("WB", s) ^ self.project("SH", w) == only and
                        self.project("WB", j) == w | only and self.project("SH", j) == s,
                        ("投影有异", more))
                outcomes.append(row)
        blocked = self.trial("joint", SH13 | w, {35114})
        require(35114 not in w and blocked["status"] == "incompatible" and
                {"kind": "absent", "literal": 35114} in blocked["reasons"], "原样恢复反证失效")
        repair = self.trial("WB", w | {35114})
        require(set(repair["model"]) == w | {35114}, "放开一项仍不足")
        return dict(shared=len(wb & sh), rows=outcomes, blocked=blocked, repair=repair)

    def conflict(self, label, prohibition):
        facts = {3289, label}
        proof = {25168, prohibition, 53688}
        full = self.run(facts)
        require([full["results"][b]["status"] for b in BOOKS] ==
                ["model", "model", "incompatible"], "分家或合读结果有异")
        small = self.trial("joint", facts, selected=proof)
        drops = {x: self.trial("joint", facts - {x}) for x in sorted(facts)}
        laws = {j: self.trial("joint", facts, selected=self.d.indices - {j}) for j in sorted(proof)}
        require(small["status"] == "incompatible" and
                all(t["status"] == "model" for t in [*drops.values(), *laws.values()]), "撤项仍不通")
        return dict(full=full, proof=small, drop_input=drops, drop_law=laws)

    def withdraw(self, j):
        body, head = self.d.laws[j][:2]
        require(head and set(body) <= self.d.external and legal(self.d.atoms, set(body) | self.d.background),
                "需要可直接给证、有后件的一条律")
        full = self.trial("joint", set(body))
        drops = {x: self.trial("joint", set(body) - {x}) for x in body}
        return dict(law=j, full=full, drop_input=drops)

    def check(self):
        expected = {
            "spontaneous": [53413], "sh1": [25168, 25169], "sh1-class": [24433, 24434, 24435],
            "sh13": [24521, 25581], "sh2": [24436, 53744], "sh12": [24478, 24521],
            "sh12-alone": [24476, 24477, 24478], "sh-stop": [24506, 24507], "sh-again": [24508],
            "wb2": [35837, 35838, 35858, 35981, 36068, 53300, 53301],
            "wb3": [35931, 53299], "wb3-cun": [35932, 35940, 53299],
            "wb3-comment": [35935, 35936, 35937, 35962], "yang-head": [35949],
            "yin-head": [35950, 35951, 35952], "wb4-permit": [35987, 35998],
            "wb4-open": [35987], "wb4-excluded": [35987], "wb4": [35966, 35987, 37048],
            "wb4-cool": [35970], "wb-form": [36019, 36020], "wb5": [36142],
            "wb5-reduce": [36143], "wb5-comment": [36146, 36147],
            "wb7-seen": [53415], "wb7": [36209], "wb7-comment": list(range(36209, 36216)),
            "wb7-other": [37060], "wb7-reduce": [36229], "wb7-repeat": [36230],
            **{f"wb9-{i}": [36250 + i] for i in range(1, 5)}, "both": [24521, 35966],
        }
        missing = {
            "start": [34120, 35505, 34927, 35110, 48727, 49685, 35114, 49708, 49710],
            "sh1": [34927], "sh1-class": [3289, 37283, 33774], "sh-wind": [34120],
            "sh-fever": [35034, 35114], "sh13": [35034, 35214, 35121], "sh-after": [35153],
            "wb3-seen": [49677, 48727], "wb3": [49685, 21590, 49731, -49688, 49710],
            "wb4-permit": [35114], "wb4-open": [35114], "wb4-excluded": [35114],
            "wb5": [49974, 49976], "wb7-seen": [49685, 37952, 3289],
            "wb7": [50071, 50073, 50074, 50076, 50078, 50079, 6434, 48727],
        }
        blocked = {"wb7-conflict": 53698, "pulse-warm": 53688, "pulse-taiyin": 53688}
        for name, facts in CASES.items():
            rows = self.run(facts)["results"]
            for book, row in rows.items():
                fail = name in blocked and (book == "joint" or (name == "wb7-conflict" and book == "WB"))
                require((row["status"] == "incompatible") == fail, (book, name, row.get("reasons")))
                if fail:
                    require(blocked[name] in row["fired"], name)
            joint = rows["joint"]
            require(set(expected.get(name, [])) <= set(joint["fired"]), (name, "所查律未触发"))
            require(not set(missing.get(name, [])) & set(joint.get("model", [])), (name, "反模型失败"))
        # 原条前件逐撤，另查撤后有没有其他路径给出同一后件。
        drops = 0
        for j in [24436, 24478, 24521, 24506, 35931, 35932, *range(35966, 35974),
                  36142, 36143, 36209, *range(36251, 36255)]:
            tests = self.withdraw(j)
            head = self.d.laws[j][1]
            require(head in tests["full"]["closure"], j)
            for x, row in tests["drop_input"].items():
                require(head not in row["model"], (j, x, "同一后件仍在"))
                drops += 1
        for x in CASES["wb7-conflict"]:
            require(self.trial("joint", CASES["wb7-conflict"] - {x})["status"] == "model",
                    ("白虎汤两条并触发的反例并非极小", x))
        for symptom, context, j in zip([50068, 50069, 17898, 39475, 2445, 50070],
                                       [50072, 43405, 50075, 50077, 49337, 50080], range(36210, 36216)):
            row = self.trial("joint", CASES["wb7-comment"] - {symptom, context})
            require(36209 not in row["fired"] and j not in row["fired"] and
                    set(range(36210, 36216)) - {j} <= set(row["fired"]), ("正文与自注", j))
        for q, tests in self.run(E, [34120, 35505, 34927, 48727, 49685, 35114])["results"]["joint"]["tests"].items():
            require(all(t["status"] == "model" for t in tests.values()), ("三读数未齐", q))
        require(self.loss()["shared"] == 233, "共有范围已变")
        for args in [(48727, 36068), (49685, 36400)]:
            self.conflict(*args)
        indexed = {j for row in self.items.values() for j, _ in row["laws"]}
        absent = Counter(row["use"] for row in self.items.values() if not row["laws"])
        require(len(self.items) == 430 and len(indexed) == 410 and
                absent == {"quotation": 28, "question": 10, "context": 5}, "收录范围改变")
        return dict(status="checked", cases=len(CASES), rules={b: len(v) for b, v in self.rules.items()},
                    items=len(self.items), indexed_laws=len(indexed), no_law=absent,
                    single_drops=drops, comment_drops=6, conflict_drops=8,
                    shared=233, lost=[35114], conflicts=blocked)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    cmd = parser.add_mutually_exclusive_group(required=True)
    cmd.add_argument("--check", action="store_true")
    cmd.add_argument("--list", action="store_true", help="列出各组给证")
    cmd.add_argument("--case", choices=CASES)
    cmd.add_argument("--item", help="首题分项号，all 列出全体")
    cmd.add_argument("--law", type=int, help="七书有据联合律号")
    cmd.add_argument("--withdraw", type=int, help="以该律完整外给前件求解，再逐一撤项")
    cmd.add_argument("--loss", action="store_true", help="原样恢复的反例与八组输入")
    cmd.add_argument("--conflict", choices=("warm", "taiyin"), help="许可和禁令的逐撤反证")
    parser.add_argument("--drop", nargs="+", type=int, default=[], help="撤去本行指定的输入")
    parser.add_argument("--ask", nargs="+", type=int, default=[], help="分别试取肯定、明否和两边都不取")
    args = parser.parse_args()
    if (args.ask or args.drop) and not args.case:
        parser.error("--ask、--drop 仅适用于 --case")
    if args.list:
        out = {name: sorted(values) for name, values in CASES.items()}
    else:
        b = Bridge()
        if args.check:
            out = b.check()
        else:
            if args.case:
                facts = CASES[args.case]
                if not facts.issuperset(args.drop):
                    parser.error("撤项不在本行输入中")
                out = b.run(facts - set(args.drop), args.ask)
            elif args.item:
                if args.item == "all":
                    items = b.items
                elif args.item in b.items:
                    items = {args.item: b.items[args.item]}
                else:
                    parser.error("首题范围内没有这个分项")
                b.d.used.update(j for row in items.values() for j, _ in row["laws"])
                out = dict(items=items)
            elif args.law is not None or args.withdraw is not None:
                j = args.law if args.law is not None else args.withdraw
                if j not in b.d.indices:
                    parser.error("此律不在有据联合表")
                b.d.used.add(j)
                out = dict(law=j) if args.law is not None else b.withdraw(j)
            elif args.loss:
                out = b.loss()
            else:
                out = b.conflict(*((48727, 36068) if args.conflict == "warm" else (49685, 36400)))
            profile = {k: b.d.info[k] for k in ("profile", "patient", "fixed", "active_laws")}
            b.d.used_options.update(i for i, o in b.d.options.items() if o["denial"] in b.d.used)
            out = b.d.annotate(dict(profile=profile, **out))
            for j, rule in out["rules"].items():
                rule["books"] = [k for k in BOOKS if j in b.rules[k]]
    print(json.dumps(out, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
