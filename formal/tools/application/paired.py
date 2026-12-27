"""三条合方的逐支对照及制本量比试验。所有计算在本次查询时完成。"""
import argparse
from fractions import Fraction
from functools import lru_cache
import gzip
from itertools import product
import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[3]
FILE = ROOT / "solver/data/paired.json"


@lru_cache(None)
def versions():
    with gzip.open(ROOT / "solver/data/versions.json.gz") as stream:
        return json.load(stream)


def read():
    return json.loads(FILE.read_text(encoding="utf-8"))


def form(key):
    v = versions()
    return v["parameters"].get(key, {}).get("selected", v["formulae"][str(v["citations"][key]["formula"])])


def extract():
    """核原句并从分项取条件。“本云”与药列分处，均不取已求出的结论。"""
    v = versions()
    corpus = (ROOT / "corpus/伤寒杂病论.txt").read_text(encoding="utf-8").splitlines()
    sources = {}

    def cite(key):
        loc = v["locations"][key.split("@")[0]]
        item = v["items"][key]
        if not (corpus[loc["line"] - 1] == loc["text"]
                and loc["text"][item["start"]:item["end"]] == item["quote"]):
            raise ValueError(key)
        sources[key] = {field: loc[field] for field in ("book", "chapter", "clause", "line", "text")}
        sources[key].update(quote=item["quote"], laws=v["citations"][key].get("laws",[]))
        return key

    def conditions(key):
        f = form(key)
        subject = f["subject"][1]
        result = [] if subject == "$patient" else [subject]
        if v["items"][key]["time"] == "八九日":
            result.append("八九日")
        if f["when"][0] != "and" or f["unless"] != ["or"]:
            raise ValueError(key)
        for term in f["when"][1:]:
            result.extend({"不呕": ["!呕"], "发热恶寒": ["发热", "恶寒"],
                           "大汗": ["服桂枝汤后大汗"]}.get(term, [term]))
        return result

    def route(key, line, second, post, repeat, refs, blocks, checks, cautions):
        # 保留原单位。份数与合量分列，合煎的煎取量不能补入未明的合液总量。
        quantities = {}
        for k in v["locations"][post]["items"]:
            f = form(k)
            if "quantity" in f["args"]:
                quantities.setdefault(f["relation"], []).append(
                    dict(source=cite(k), terms=f["args"]["quantity"]["terms"]))
        record = dict(id=key, book="SH", line=line, name=form(key)["object"][1],
                      needs=conditions(key), blocks=blocks, checks=checks, cautions=cautions,
                      sources=[cite(x) for x in [key, *refs]], parts=["桂枝汤", second[2]],
                      base=dict(book="SH", line=195), other=dict(book=second[0], line=second[1]),
                      post=dict(text=corpus[line], quantities=quantities))
        if repeat:
            record["repeat"] = dict(book="SH", line=repeat, text=corpus[repeat])
        return record

    ma = ("SH", 296, "麻黄汤")
    routes = [
        route("SH05B.27@15", 232, ma, "SH05B.30", 1439,
              ["SH05B.27@1", "SH05B.27@12", "SH05B.27@13", "SH05B.27@14",
               "SH05B.30@9", "SH05B.30@13", "SH22.18@8"],
              [conditions(f"SH05B.27@{i}")+[action]
               for i, action in enumerate(("拟再发汗", "拟再下", "拟再吐"),9)],
              ["核面色反有热色和脉象，脉微缓、脉微各按原支另查。"],
              ["未欲解、不得小汗、身必痒在本支另列，不能拿身痒代替面色。"]),
        route("SH05B.32@3", 239, ma, "SH05B.35", 1442,
              ["SH05B.32@1", "SH05B.32@4", "SH05B.35@10", "SH05B.35@15", "SH22.21@9"],
              [], ["核实桂枝汤已经服用且其后形似疟、一日再发。"],
              ["大汗脉洪大是前句再与桂枝汤的条件。汗出必解不表示已经汗出或已解。"]),
        route("SH05B.40@3", 249, ("JG", 2410, "越婢汤"), "SH05B.43", None,
              ["SH05B.40@1", "SH05B.40@2", "SH05B.43@9", "SH05B.43@12"],
              [conditions("SH05B.40@2")+["拟再大发汗"]], ["原文不可发汗，按本条校读禁再大发汗，核本次行动的目的和强度。"],
              ["合液只明饮一升，合煎取二升。金匮越婢汤只作量比试验，不能认作所指原本。"]),
    ]
    side = []
    for key, label in [
        ("SH05B.27@7", "欲愈之候"), ("SH05B.27@8", "阴阳俱虚"),
        ("SH05B.27@9", "不可更发汗"), ("SH05B.27@10", "不可更下"),
        ("SH05B.27@11", "不可更吐"), ("SH05B.27@12", "未欲解"),
        ("SH05B.27@13", "不得小汗"), ("SH05B.27@14", "身必痒的预期"),
        ("SH05B.32@1", "如前法再与桂枝汤"), ("SH05B.32@4", "汗出必解的预期"),
        ("SH05B.40@1", "无阳"), ("SH05B.40@2", "不可再大发汗"),
        ("SH05B.5@1", "桂枝汤"), ("SH06A.45@3", "麻黄汤"), ("JG14B.7@1", "越婢汤"),
    ]:
        side.append(dict(id=key, name=label, needs=conditions(key), blocks=[], sources=[cite(key)],
                         mode=form(key)["strength"]))
    side.append(dict(id="SH05B.readings/237", name="二麻一汤短读条件", needs=["形似疟", "一日再发"],
                     blocks=[], sources=["SH05B.32@3"], mode="短读试验"))
    for r in routes:
        for n in (r["line"], r.get("repeat", {}).get("line"), r["base"]["line"], r["other"]["line"]):
            if n is None:
                continue
            for loc in v["locations"].values():
                if loc["line"] == n and loc["key"][:2] in ("SH", "JG"):
                    r["sources"].append(cite(loc["key"]+"@1"))
    links = [["不呕", "!呕"], ["发热恶寒", "发热"], ["发热恶寒", "恶寒"],
             ["服桂枝汤后", "服桂枝汤"], ["服桂枝汤后大汗", "服桂枝汤后"],
             ["拟再大发汗", "拟再发汗"], ["第八日", "八九日"], ["第九日", "八九日"]]
    return dict(routes=routes, side=side, sources=sources, links=links,
                rates={"斤":384, "两":24, "铢":1, "枚":1, "个":1},
                units={"升":10, "合":1}, anchors=["芍药","麻黄"])


def flip(x):
    return x[1:] if x.startswith("!") else "!"+x


def query(req: dict) -> dict:
    data = read()
    given = req.get("facts", [])
    if not isinstance(given, list) or any(not isinstance(x,str) or not x or x=="!" for x in given):
        raise ValueError("facts 须为有号文字数组")
    facts = set(given)
    while True:
        old = set(facts)
        facts.update(b for a,b in data["links"] if a in old)
        if facts == old:
            break
    if any(flip(x) in facts for x in facts):
        return dict(status="相抵", routes=[])

    def evaluate(r):
        return dict(id=r["id"],
                    missing=[x for x in r["needs"] if x not in facts and flip(x) not in facts],
                    opposed=[x for x in r["needs"] if flip(x) in facts],
                    blocked=[b for b in r["blocks"] if set(b)<=facts],
                    uncertain_blocks=[b for b in r["blocks"] if not set(b)<=facts
                                      and not any(flip(x) in facts for x in b)])
    return {k:[evaluate(r) for r in data[k]] for k in ("routes","side")}


def amounts(ref, rates):
    v = versions()
    matches = [(i, r) for i,r in enumerate(v["recipes"])
               if r["clauses"][0][:2] == ref["book"]
               and v["locations"][r["occurrences"][0]["locations"][1]]["line"] == ref["line"]]
    (i,recipe), = matches
    out = {}
    for group in v["slots"][i]:
        root, = [k for k in group if v["citations"][k]["role"]=="member"]
        drug = form(root)["args"]["material"]
        amount, = [form(k)["args"]["quantity"] for k in group if form(k)["relation"]=="用量"]
        terms = amount["terms"]
        if len({t["dimension"] for t in terms})!=1 or drug in out:
            raise ValueError((ref,drug))
        out[drug] = sum(Fraction(t["numerator"], t["denominator"])*rates[t["unit"]] for t in terms)
    return out


def calculate():
    data = read()
    output=[]
    for r in data["routes"]:
        a,b,c = [amounts(x,data["rates"]) for x in (r["base"],r["other"],r)]
        left,right = data["anchors"]
        if left in b or right in a or set(a)|set(b)!=set(c):
            raise ValueError("药位条件不满足")
        x, y = c[left]/a[left], c[right]/b[right]
        mixed = {k:x*a.get(k,0)+y*b.get(k,0) for k in c}
        q = r["post"]["quantities"]
        def volume(field):
            record, = q[field]
            return sum(Fraction(t["numerator"],t["denominator"])*data["units"][t["unit"]]
                       for t in record["terms"])
        portions = [t for p in q["合方"] for t in p["terms"]]
        if len(portions)!=2 or len({t["unit"] for t in portions})!=1:
            raise ValueError("份量不明")
        parts = [Fraction(t["numerator"], t["denominator"]) for t in portions]
        shares = [p/sum(parts) for p in parts]
        combined = volume("合量") if "合量" in q else None
        # 分再服按均分另算，未把合煎的每服量直接移用。
        serving = volume("合服量") if "合服量" in q else combined/(2 if "分再服" in r["post"]["text"] else 1)
        output.append(dict(id=r["id"], scale=[x,y], target=c, mixed=mixed,
                           different=[k for k in c if c[k]!=mixed[k]],
                           by_volume=[p*serving for p in shares], combined=combined,
                           water=volume("用水量"), capacity=volume("煎取量")/volume("服量"),
                           repeat_numeric=(c==amounts(r["repeat"],data["rates"])) if "repeat" in r else None))
    return output


class PairedTest(unittest.TestCase):
    def test_sources(self):
        d = read()
        self.assertEqual(extract(), d)
        for row in d["routes"]:
            self.assertEqual(row["name"], form(row["id"])["object"][1])
        self.assertEqual([d["sources"][r["id"]]["laws"] for r in d["routes"]],
                         [[24655], [24692], [24748]])
        for row in d["routes"][:2]:
            self.assertEqual(row["post"]["text"].split("本云")[0],row["repeat"]["text"])

    def test_all_subsets(self):
        for i,r in enumerate(read()["routes"]):
            for mask in product([False,True], repeat=len(r["needs"])):
                given=[x for x,b in zip(r["needs"],mask) if b]
                row=query({"facts":given})["routes"][i]
                self.assertEqual(not row["missing"] and not row["opposed"],all(mask))
            for x in r["needs"]:
                given=[flip(y) if y==x else y for y in r["needs"]]
                self.assertEqual(query({"facts":given})["routes"][i]["opposed"],[x])

    def test_branches(self):
        def active(result):
            return {r["id"] for r in result["side"] if not (r["missing"] or r["opposed"])}
        base=read()["routes"][0]["needs"][:-1]
        ready=query({"facts":base+["脉微缓"]})
        self.assertIn("SH05B.27@7",active(ready))
        self.assertEqual(ready["routes"][0]["missing"],["面反热色"])
        barred=query({"facts":base+["面反热色","脉微","拟再吐"]})
        self.assertIn("SH05B.27@11",active(barred))
        self.assertEqual(len(barred["routes"][0]["blocked"]),1)
        short=query({"facts":["形似疟","一日再发"]})
        self.assertIn("SH05B.readings/237",active(short))
        self.assertEqual(short["routes"][1]["missing"],["服桂枝汤后"])
        weak=["太阳病","脉微弱","发热恶寒","热多寒少"]
        self.assertEqual(len(query({"facts":weak})["routes"][2]["uncertain_blocks"]),1)
        self.assertTrue(query({"facts":weak+["拟再大发汗"]})["routes"][2]["blocked"])
        self.assertFalse(query({"facts":weak+["!拟再大发汗"]})["routes"][2]["uncertain_blocks"])
        self.assertEqual(query({"facts":weak+["!发热"]})["status"],"相抵")
        self.assertEqual(query({"facts":["不呕","呕"]})["status"],"相抵")
        pair=query({"facts":"太阳病 头痛 发热 汗出 恶风 脉浮".split()})
        self.assertTrue({"SH05B.5@1","SH06A.45@3"}<=active(pair))
        self.assertTrue(all(r["missing"] for r in pair["routes"]))

    def test_mixtures(self):
        a,b,c=calculate()
        self.assertEqual([x["different"] for x in [a,b,c]],
                         [["杏仁"],["桂枝","杏仁","甘草"],["大枣","生姜"]])
        self.assertEqual([x["capacity"] for x in [a,b,c]],[3,2,2])
        self.assertEqual([x["repeat_numeric"] for x in [a,b,c]],[True,True,None])
        self.assertEqual(a["by_volume"],[3,3])
        self.assertEqual(b["by_volume"],[Fraction(20,3),Fraction(10,3)])
        self.assertIsNone(c["combined"])


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write",action="store_true")
    parser.add_argument("--check",action="store_true")
    parser.add_argument("--amounts",action="store_true")
    parser.add_argument("--facts",nargs="*")
    args=parser.parse_args()
    if args.write:
        FILE.write_text(json.dumps(extract(),ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
    if args.check or args.write:
        suite=unittest.defaultTestLoader.loadTestsFromTestCase(PairedTest)
        if not unittest.TextTestRunner().run(suite).wasSuccessful():
            sys.exit(1)
    if args.amounts:
        print(json.dumps(calculate(),ensure_ascii=False,default=str,indent=2))
    if args.facts is not None:
        print(json.dumps(query(dict(facts=args.facts)),ensure_ascii=False,indent=2))


if __name__=="__main__":
    main()
