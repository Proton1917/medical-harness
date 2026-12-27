"""《伤寒论》桂枝汤与近方。由原分项取前件，按同人同次资料逐一核验。"""
import argparse
import gzip
import json
from pathlib import Path
from collections import defaultdict
from functools import lru_cache

ROOT = Path(__file__).resolve().parents[3]
PATH = ROOT / "solver/data/variants.json"

# 原句所在行、分项序号、药列所在行、比较对象的药列。空药列只表示加药意见。
ROWS = (
    (193, 5, 195, None), (198, 1, 195, None), (200, 1, 202, 195), (205, 1, 195, None),
    (211, 1, None, 195), (215, 1, 217, 195), (220, 1, 222, 195), (225, 1, 227, 222),
    (252, 1, 254, 195), (277, 1, 279, 202), (282, 2, 279, 202), (284, 1, 286, 279),
    (320, 2, 322, 195), (364, 1, 366, 195), (531, 2, 533, 222), (544, 3, 546, 195),
    (1002, 2, 1004, 195), (1002, 3, 1007, 1004),
)
NOTES = {
    193: "按原段保留恶寒、恶风与发热的限定语。",
    200: "据本条七味实列。另有删麻黄异读，见 SH.202.1。不须啜粥未说禁粥。",
    211: "只到加药意见，未列两味用量、处理和服法。不得径用〔43〕的药列。",
    215: "本条炙甘草三两。卷末仅写加附子，见 SH.217.1。",
    225: "承〔21〕同一病程，微寒另给。未设后条排斥前条的优先规则。",
    252: "原方去桂枝、留芍药，见 SH.252.1。小便利则愈为后续预断。",
    277: "与〔14〕虽有相同药物，汗出条件和方后原句仍须分列。",
    284: "据本条生姜二两，不把葛根汤三两带入。",
    320: "表未解为原文解释。方题杏子，列药杏仁。只取本条所列。",
    364: "芍药、生姜各四两。本条生姜未注明切。",
    531: "先煮蜀漆的顺序随本条制本保留。",
    544: "原文并有灸法及先后，未由方名推断已灸。加桂二两合原量成五两。",
    1002: "本太阳病指既往，反下后所见另记。大实痛支取同条药列，见 SH.1007.1。",
}


def require(test, reason):
    if not test:
        raise ValueError(reason)


def export():
    original = (ROOT/"corpus/伤寒杂病论.txt").read_text(encoding="utf8").splitlines()
    index = {}
    for line in (ROOT/"formal/outline.tsv").read_text(encoding="utf8").splitlines():
        r = line.split("\t")
        if r[0].startswith("SH"):
            index[int(r[2])] = (r[0], r[4], original[int(r[3])-1])
    table = defaultdict(list)
    for line in (ROOT/"formal/semantics/SH.tsv").read_text(encoding="utf8").splitlines():
        r = line.split("\t")
        table[int(r[0])].append(r)
    sources = {}

    def source(line, i):
        code, num, chapter = index[line]
        ref = f"{code}@{i}"
        item = table[line][i-1]
        quote = original[line-1][int(item[1]):int(item[2])]
        require(quote and item[3] == "正文", ref)
        sources[ref] = dict(book="SH", chapter=chapter, article=num, line=line, quote=quote,
                            text=original[line-1], subject=item[5], relation=item[6],
                            object=item[7], mode=item[8], when=item[9], unless=item[10])
        return ref

    bans = [source(n,i) for n,i in [(205,3),(209,1),(369,1),(697,1)]]
    short = [source(207,i) for i in (2,7)]
    routes = []
    for n, i, line, baseline in ROWS:
        ref = source(n, i)
        s = sources[ref]
        needs = [] if s["subject"] == "本条病者" else [s["subject"]]
        if s["when"]:
            needs.extend(s["when"].split("&"))
        name = s["object"]
        links = [ref]
        goals = []
        if n == 211:
            links.extend(source(211, j) for j in (2,3,4))
            name += "加厚朴、杏子"
        if n == 225:
            links.insert(0, source(220,1))
        if n == 544:
            links.extend(source(544,j) for j in (2,4))
        if n == 320:
            links.append(source(320,1))
        if n == 531:
            require(needs[0] == "伤寒浮脉", ref)
            needs[:1] = ["伤寒", "脉浮"]
            links.insert(0, source(531,1))
        if n == 252:
            require(needs[0] == "服桂枝汤或下之", ref)
            options = [[event, *needs[1:]] for event in ("服桂枝汤","下后")]
        else:
            options = [needs]
        if line is not None:
            require(table[line][0][5] == name and table[line][0][6] == "列药", (ref,name,line))
        for j, terms in enumerate(options,1):
            row = dict(id=ref if len(options)==1 else f"{ref}/{j}", book="SH", line=line,
                       name=name, needs=terms, mode=s["mode"], sources=list(links), goals=goals,
                       checks=[NOTES[n]] if n in NOTES else [])
            if baseline is not None:
                row["base"] = dict(book="SH",line=baseline)
            if line == 195:
                row["blocks"] = [["太阳病","下后","!气上冲"],["酒客病"],["发汗后","拟再与桂枝汤"],["下后","拟再与桂枝汤"]]
                row["sources"].extend(bans+short)
                row["cautions"] = ["〔16〕所说桂枝是否指本方另核。〔63〕〔162〕限再行，须对齐本次行动。"]
            else:
                row["cautions"] = ["不自动转入原方禁例。原方、变方同指与否及患者风险仍待审查。"]
            routes.append(row)
    side = [dict(id=f"{short[0]}/{i}", needs=["太阳病三日",event,"仍不解"], name="桂枝不中与",
                 sources=[short[0]]) for i,event in enumerate(["发汗后","吐后","下后","温针后"],1)]
    side += [dict(id=short[1], name="不可与桂枝", needs=["脉浮紧","发热","无汗"],sources=[short[1]])]
    for n,i,title in ((320,1,"表未解"),(544,2,"灸核上各一壮"),(1002,1,"属太阴")):
        ref = source(n,i)
        s = sources[ref]
        terms = ([] if s["subject"]=="本条病者" else [s["subject"]]) + s["when"].split("&")
        side.append(dict(id=ref, name=title, needs=terms, sources=[ref]))
    return dict(routes=routes, sources=sources, side=side,
                links=[["无汗","!汗出"],["!汗出","无汗"],["汗出","!无汗"],["!无汗","汗出"],
                       ["反汗出","汗出"],["无汗","!反汗出"],["不上冲","!气上冲"],["气上冲","!不上冲"],
                       ["自下利","!不下利"],["不下利","!自下利"]])


def opposite(x):
    return x[1:] if x.startswith("!") else "!"+x


@lru_cache(maxsize=1)
def data():
    return json.loads(PATH.read_text(encoding="utf8"))


def query(req):
    require(isinstance(req, dict) and set(req) <= {"facts"}, "只接受 facts")
    given = req.get("facts", [])
    require(isinstance(given,list) and all(isinstance(s,str) and s.lstrip("!") and not s.startswith("!!")
                                           for s in given), "须为有号事实列表")
    spec = data()
    seen = set(given)
    pending = list(given)
    while pending:
        key = pending.pop()
        if opposite(key) in seen:
            return dict(status="相抵", routes=[])
        for a,b in spec["links"]:
            if key==a and b not in seen:
                seen.add(b)
                pending.append(b)
    def assess(r):
        opposed = [s for s in r["needs"] if opposite(s) in seen]
        missing = [s for s in r["needs"] if s not in seen and opposite(s) not in seen]
        forbidden, unknown = [], []
        for b in r.get("blocks", []):
            if not any(opposite(s) in seen for s in b):
                (forbidden if set(b) <= seen else unknown).append(b)
        return dict(r, missing=missing, opposed=opposed, blocked=forbidden, uncertain_blocks=unknown)
    return {k:[assess(r) for r in spec[k]] for k in ("routes","side")}


def check_versions(routes):
    """逐位回查制本表、底本和方后。药物名从列药分项取，不从方名拆。"""
    with gzip.open(ROOT/"solver/data/versions.json.gz") as f:
        db = json.load(f)
    corpus = (ROOT/"corpus/伤寒杂病论.txt").read_text(encoding="utf8").splitlines()
    target = {r["line"]:r["name"] for r in routes if r["line"]}
    slots, posts, attached = {}, {}, set()
    for i, recipe in enumerate(db["recipes"]):
        ids = recipe["occurrences"][0]["locations"]
        n = db["locations"][ids[1]]["line"]
        if not ids[0].startswith("SH") or n not in target:
            continue
        require(n not in slots and recipe["name"] == target[n], (n,"同名异位"))
        require(len(ids)==3 and all(db["locations"][k]["text"]==corpus[db["locations"][k]["line"]-1]
                                    for k in ids), (n,"出处"))
        require(corpus[n-1].split("　")==recipe["members"], (n,"药列顺序"))
        slots[n] = {}
        require(len(recipe["members"])==len(db["slots"][i]),(n,"味数"))
        for word,refs in zip(recipe["members"],db["slots"][i]):
            parts=[db["items"][id_] for id_ in sorted(refs,key=recipe["clauses"].index)]
            require(parts[0]["quote"]==word and parts[0]["relation"]=="列药" and
                    parts[0]["object"] not in slots[n], (n,word))
            slots[n][parts[0]["object"]]=[x["object"] for x in parts[1:]]
        posts[n] = [db["items"][key] for key in db["locations"][ids[2]]["items"]]
        attached.update(k for k in recipe["clauses"] if k.startswith(ids[2]+"@"))
        require(posts[n] and all(x["quote"]==corpus[n][x["start"]:x["end"]] for x in posts[n]),(n,"方后"))
    require(slots.keys()==target.keys(), "制本遗漏")
    require({k:v for k,v in slots[195].items() if k!="芍药"}==slots[222] and
            dict(slots[222],附子=slots[217]["附子"])==slots[227], "去芍药与加附子")
    require(slots[217]["甘草"]==["三两","炙"] and slots[195]["甘草"]==["二两","炙"],"甘草有别")
    require("桂枝" not in slots[254] and slots[254]["芍药"]==slots[195]["芍药"] and
            slots[254]["茯苓"]==slots[254]["白术"]==["三两"] and
            any(r["conditions"]==["小便利"] for r in posts[254]), "去桂与复察")
    require(slots[202]==slots[279] and list(slots[202])!=list(slots[279]),"葛根两方")
    require(slots[286]["生姜"]==["二两","切"] and slots[366]["生姜"]==["四两"] and
            slots[546]["桂枝"]==["五两","去皮"] and slots[1007]["大黄"]==["二两"], "改量与制法")
    return sum(len(v) for v in slots.values()), sum(len(v) for v in posts.values()), len(attached)


def check():
    require(data() == export(), "原文映射与导出不符")
    routes = data()["routes"]
    require(len({r["id"] for r in routes}) == len(routes), "支号重叠")
    count = 0
    for i,r in enumerate(routes):
        def run(facts):
            return query(dict(facts=facts))["routes"][i]
        needs = r["needs"]
        whole = run(needs)
        require(not any(whole[k] for k in ["missing","opposed","blocked"]), r)
        for j,key in enumerate(needs):
            left = needs[:j] + needs[j+1:]
            require(run(left)["missing"] == [key] and run(left+[opposite(key)])["opposed"] == [key], (r,key))
            count += 1
    def eligible(terms):
        return [x["line"] for x in query(dict(facts=terms.split()))["routes"]
                if not x["missing"] and not x["opposed"] and not x["blocked"]]
    require(eligible("太阳病 下后 脉促 胸满 微寒")==[222,227] and eligible("微寒")==[]
            and eligible("太阳病 下后 脉促 胸满 !微寒")==[222], "承接")
    require(eligible("喘家 发作")==[None] and eligible("太阳病 下后 微喘")==[322], "加药与实方")
    require(eligible("太阳病 头痛 发热 汗出 恶风 酒客病")==[] and
            query({"facts":["反汗出","无汗"]})["routes"]==[], "禁例与相抵")
    slots,post,attached=check_versions(routes)
    return dict(routes=len(routes), versions=len({r["line"] for r in routes if r["line"]}),
                side=len(data()["side"]), slots=slots, post_items=post, attached=attached, omissions=count)


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write",action="store_true")
    parser.add_argument("--check",action="store_true")
    parser.add_argument("--facts",nargs="*",default=[])
    args=parser.parse_args()
    if args.write:
        PATH.write_text(json.dumps(export(),ensure_ascii=False,indent=2)+"\n",encoding="utf8")
    print(json.dumps(check() if args.check else query(dict(facts=args.facts)),ensure_ascii=False))
