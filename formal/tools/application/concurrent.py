"""《温病条辨》中焦合治。由原分项整理条件，逐次核对缺项、反证和本条禁例。"""
import argparse
import gzip
import json
import mmap
from functools import lru_cache
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
TARGET = ROOT / "solver/data/concurrent.json"


def require(ok, text):
    if not ok:
        raise ValueError(text)


def source_items():
    lines = (ROOT / "corpus/温病条辨.txt").read_text(encoding="utf-8").splitlines()
    items = {}
    with (ROOT / "data/medical-harness.json").open("rb") as f:
        with mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ) as m:
            pos = m.find(b'{"key":"WB02A.1"')
            require(pos >= 0, "缺少中焦篇分项")
            m.seek(pos)
            while True:
                row = json.loads(m.readline().rstrip(b",\n"))
                if row["line"] > 605:
                    break
                require(row["text"] == lines[row["line"]-1], row["key"])
                for t in row["items"]:
                    require(t["quote"] == row["text"][t["start"]:t["end"]], t["id"])
                    items[t["id"]] = {k: row[k] for k in ["book", "line", "chapter", "clause"]}
                    items[t["id"]].update({k: t[k] for k in (
                        "layer", "quote", "subject", "relation", "object", "mode",
                        "conditions", "exceptions", "time", "note")})
    return items, lines


@lru_cache(None)
def table():
    items, lines = source_items()
    routes, side, sources = [], [], {}
    links = [["温病三焦俱急", "温病"], ["温病三焦俱急", "三焦俱急"],
             ["大热大渴", "大热"], ["大热大渴", "大渴"],
             ["阳明温病下之不通", "阳明温病"], ["阳明温病下之不通", "下之不通"],
             ["素阴虚不宜承气", "阴素虚"], ["素阴虚不宜承气", "不可行承气"],
             ["未审定第十条证", "!已审定第十条证"]]

    def add(code, name, line, needs, refs, *, statement=False, **kw):
        ids = ["WB02" + k for k in refs.split()]
        for k in ids:
            sources[k] = items[k]
        row = dict(id="WB." + code, name=name, needs=needs.split(), sources=ids, **kw)
        if not statement:
            row.update(book="WB", line=line)
        (side if statement else routes).append(row)

    def note(code, label, needs, refs, **kw):
        add(code, label, None, needs, refs, statement=True, **kw)

    limits = [["阳明温病", "下后二三日", "下证复现", p] for p in ("脉不甚沉", "脉沉而无力")]
    single = [["不可单行承气"], ["不可行承气"], *limits]
    single_refs = " B.1@1 B.6@2 B.37@2"
    add("3", "小承气汤", 473, "阳明温病 诸证悉有而微 脉不浮",
        "A.16@1" + single_refs, goals=["微和"], blocks=single)
    add("5a", "牛黄丸", None, "阳明温病 无汗 小便不利 谵语", "A.20@1 A.21@4 A.21@5",
        goals=["先开内窍"], cautions=["未据牛黄丸三字确定制本。大便当下是预期。"])
    add("5b", "调胃承气汤", 476, "本条已给牛黄丸 第五条同剂复察 不大便",
        "A.20@2 B.40@20" + single_refs, blocks=single, phase="先后")
    add("7", "调胃承气汤", 476, "阳明温病 纯利稀水无粪", "A.25@1 A.25@2" + single_refs,
        blocks=single, goals=["解热结"])
    add("10", "承气合小陷胸汤", 482,
        "温病 三焦俱急 大热 大渴 舌燥 脉不浮而躁甚 舌色金黄 痰涎壅甚 不可单行承气",
        "B.1@1 B.2@1 B.2@6 B.2@7 B.2@9 B.37@2", phase="当诊合方",
        blocks=[["!已审定第十条证"], *limits], parts=["承气", "小陷胸汤"],
        goals=["涤三焦之邪"], checks=["核是否审定本证。底本脉燥依自注及异本读躁。"],
        cautions=["不可单行承气。第十六条禁承气及于合用是另设的同次审查。"])
    add("11a", "增液汤", 487, "阳明温病 无上焦证 数日不大便 阴素虚 不可行承气",
        "B.6@1 B.6@2 B.11@3 B.11@4 B.11@23", goals=["增水行舟"], phase="初次",
        cautions=["当下之没有指定必须用承气。不可将本次限制径移到复察后。"])
    add("11b", "增液合调胃承气汤", None, "本条服增液汤已 周十二时 大便不下 第十一条同剂复察",
        "B.6@3 B.37@2", phase="复察后合用", parts=["增液汤", "调胃承气汤"],
        goals=["微和"], blocks=limits, checks=["周十二时沿用原单位。合用后各味量与同煎方法未在此句重列。"])
    for i, (name, line, condition) in enumerate([("大承气汤", 449, "热结液干大实"),
            ("调胃承气汤", 476, "偏热结液不干旁流"), ("增液汤", 487, "液干多热结少")], 1):
        add(f"11n{i}", name, line, "阳明下证 " + condition,
            f"B.12@{i} B.12@4" + (single_refs if i < 3 else ""),
            phase="方论", blocks=single if i < 3 else [], goals=["护虚存津液"])
    for i, pulse in enumerate(("脉不甚沉", "脉沉而无力"), 1):
        add(f"16.{i}", "增液汤", 487, "阳明温病 下后二三日 下证复现 " + pulse,
            "B.37@1 B.37@2", checks=["增液指本篇增液汤。"], cautions=["此支不可与承气。"])
    base = "阳明温病 下之不通 "
    add("17.1", "新加黄龙汤", 520, base + "应下失下 正虚不能运药",
        "B.39@1 B.40@3 B.40@5 B.40@6 B.40@7 B.44@4 B.44@5 B.37@2",
        phase="下后", parts=["人参补正", "大黄逐邪", "麦冬生地增液"], goals=["邪正合治"],
        checks=["另核邪实。"], cautions=["方论不得再用枳朴。"], blocks=limits)
    add("17.2", "宣白承气汤", 524, base + "喘促不宁 痰涎壅滞 右寸实大 肺气不降",
        "B.39@4 B.40@10 B.40@11 B.40@12 B.40@13 B.37@2",
        parts=["杏仁石膏宣肺", "大黄逐结"], goals=["脏腑合治"], checks=["里实另见自注。"], blocks=limits)
    add("17.3", "导赤承气汤", 527, base + "左尺牢坚 小便赤痛 时烦渴甚",
        "B.39@5 B.40@14 B.40@16 B.40@17 B.40@18 B.40@19 B.37@2",
        parts=["导赤去淡通阳药加连柏", "大黄芒硝通大肠"], goals=["二肠同治"],
        checks=["左尺候小肠是本条自注的解释。"], blocks=limits)
    add("17.4", "牛黄承气汤", 530, base + "邪闭心包 神昏舌短 内窍不通 饮不解渴",
        "B.39@6 B.40@20 B.40@27 B.40@28 B.40@29 B.52@1 B.52@2 B.52@3 B.52@4 B.52@5 B.37@2",
        parts=["牛黄丸开手少阴之闭", "承气急泻阳明"], goals=["两少阴合治"],
        base={"book":"WB","line":173}, blocks=limits, checks=["本方明指前安宫牛黄丸。"],
        cautions=["自注回指底本第九条，依篇内内容和异本读第十条。参看不作方证互换。"])
    fifth = base + "津液不足 无水舟停"
    add("17.5a", "增液汤", 487, fifth, "B.39@7 B.40@30 B.40@31 B.40@32",
        phase="间服", checks=["间服增液按本篇增液汤读。两剂当下为预期。"])
    add("17.5b", "增液承气汤", None, fifth + " 已间服增液 再不下 第十七条同剂复察",
        "B.39@8 B.54@1 B.54@2 B.54@3 B.55@3 B.55@4 B.37@2",
        phase="间服后复察", parts=["增液汤", "加大黄芒硝"], base={"book":"WB","line":487},
        addition=lines[531], directions=lines[532], blocks=limits,
        checks=["本处另列增药。未据此添入调胃承气汤全方。"])
    add("17.5n", "增液合调胃承气汤", None,
        fifth + " 已服增液两剂 脏燥太甚 竟不下 第十七条两剂后复察",
        "B.39@7 B.40@32 B.40@33 B.40@34 B.37@2",
        phase="自注两剂后", parts=["增液汤", "调胃承气汤"], goals=["一腑中气血合治"],
        checks=["注中缓服，约二时半杯。与方下先服一杯分查。"], blocks=limits)
    add("38", "小陷胸加枳实汤", 602,
        "暑温 脉洪滑 面赤身热头晕 不恶寒但恶热 舌黄滑苔 渴欲凉饮 饮不解渴 得水则呕 按之胸下痛 小便短 大便闭",
        "E.2@1 E.2@2", checks=["正文小陷胸汤加枳实接本条方文。"])
    note("10n", "单下恐引余邪陷入", "上焦未清 已入中焦阳明 脉躁苔焦", "B.2@1 B.2@3 B.2@6")
    note("10r", "再服一杯", "已服承气合小陷胸汤首杯 同杯后不下", "B.5@3 B.5@4", blocks=[["同杯后得快利"]])
    note("10s", "止后服", "已服承气合小陷胸汤 同杯后得快利", "B.5@5")
    links.append(["已服承气合小陷胸汤首杯","已服承气合小陷胸汤"])
    note("11r", "再作服", "增液汤饮尽 同次饮尽后不便", "B.10@4")
    note("17n1", "邪正合治", "正虚不运药 邪实", "B.40@3 B.40@4")
    note("17n2", "脏腑合治", "肺气不降 里证又实", "B.40@10 B.40@13")
    note("17n3", "二肠同治", "火腑不通 小肠热下注", "B.40@14 B.40@16 B.40@17")
    note("17n4", "两少阴合治", "邪闭心包 下之不通 神昏舌短 饮不解渴", "B.40@21 B.40@27 B.40@28")
    note("17n5", "一腑中气血合治", "阳明太热 津液枯燥 结粪不下", "B.40@30 B.40@33")
    note("17r", "再服", "已服增液承气汤首杯 同杯后不知", "B.55@3 B.55@4")
    return dict(routes=routes, side=side, links=links, sources=sources)


def opposite(k):
    return k[1:] if k.startswith("!") else "!" + k


def query(req):
    facts = set(req["facts"])
    d = table()
    while True:
        added = {b for a, b in d["links"] if a in facts} - facts
        if not added:
            break
        facts |= added
    if any(opposite(k) in facts for k in facts):
        return {"status":"相抵","routes":[]}

    def row(r):
        bans = r.get("blocks", [])
        return dict(id=r["id"], missing=[k for k in r["needs"] if k not in facts and opposite(k) not in facts],
                    opposed=[k for k in r["needs"] if opposite(k) in facts],
                    blocked=[g for g in bans if set(g) <= facts],
                    uncertain_blocks=[g for g in bans if not set(g) <= facts and not any(opposite(k) in facts for k in g)])
    return {k: [row(r) for r in d[k]] for k in ("routes","side")}


def check():
    d = table()
    require(json.loads(TARGET.read_text(encoding="utf-8")) == d, "导出与原始分项不合")
    count = 0
    for kind in ("routes","side"):
        for i, r in enumerate(d[kind]):
            facts = set(r["needs"])
            run = lambda xs: query({"facts": list(xs)})[kind][i]
            require(not run(facts)["missing"] and not run(facts)["opposed"], r["id"])
            for k in facts:
                require(run(facts - {k})["missing"] == [k], (r["id"], k))
                require(run(facts - {k} | {opposite(k)})["opposed"] == [k], k)
                count += 2
            for block in r.get("blocks", []):
                require(block in run(facts | set(block))["blocked"], block)
    with gzip.open(ROOT / "solver/data/versions.json.gz") as f:
        data = json.load(f)
    catalog = {data["locations"][r["occurrences"][0]["locations"][1]]["line"]:r
               for r in data["recipes"] if r["clauses"][0].startswith("WB")}
    for r in d["routes"]:
        if r["line"] is not None:
            require(catalog[r["line"]]["name"] == r["name"], r["name"])
    require("生甘草（二錢）" in catalog[476]["members"] and "芒硝（五錢）" in catalog[476]["members"]
            and "芒硝（一錢五分）" in next(r["addition"] for r in d["routes"] if r["id"] == "WB.17.5b"), "两处增药不同")
    trial = query({"facts":["阳明温病","纯利稀水无粪","下后二三日","下证复现","脉沉而无力"]})
    require([r["id"] for r in trial["routes"] if not r["missing"]] == ["WB.7","WB.16.2"], "单方不产生合方")
    require(query({"facts":["温病三焦俱急","!温病"]})["status"] == "相抵", "同一资料正反并给")
    return dict(routes=len(d["routes"]), side=len(d["side"]), sources=len(d["sources"]), changes=count)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--export", action="store_true")
    p.add_argument("--check", action="store_true")
    p.add_argument("--query", type=json.loads)
    args = p.parse_args()
    if args.export:
        TARGET.write_text(json.dumps(table(), ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    if args.check:
        print(json.dumps(check(), ensure_ascii=False))
    if args.query is not None:
        print(json.dumps(query(args.query), ensure_ascii=False))
