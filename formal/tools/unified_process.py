"""逐条从底本和既有分项对读药位限定，再从各列已出现的原子反查误读和撤项见证。"""
from collections import Counter, defaultdict
import argparse

import global_objects
from global_ledger import require
from global_math import CONFIGS, freeze
from global_program import content
from lookup import label as location_label, read_document
from outline import BOOKS, ROOT


def source_check(g, research, show=False):
    """独立由原行查到各药位，覆盖单值实参、整列实参、仅公式载值三种情况。"""
    corpus = {code:(ROOT / "corpus" / (BOOKS[code]+".txt")).read_text(encoding="utf-8").splitlines()
              for code in ("SH", "JG", "WB")}
    ci, forms = g["citations"], g["formulae"]
    atoms, laws = g["program"]["atoms"], g["program"]["laws"]
    process = g["objects"]["index"]["process"]
    sources = process["sources"]
    by_slot, heads = defaultdict(list), defaultdict(set)
    expected, old, wrong = {}, set(), Counter()
    outside = []
    for loc in research["locations"]:
        for it in loc["items"]:
            k = it["id"]
            ref = ci[k]
            f = forms[ref["formula"]]
            a = f["args"]
            if f["predicate"] != "ingredient" or "position" not in a:
                continue
            slot = f["recipe"], a["position"]
            for j in ref.get("laws", []):
                h = laws[j][1]
                if h and atoms[h][0] == "ingredient" and atoms[h][6]:
                    heads[slot].add(h)
            if ref["role"] not in ("preparation","size","selection","step","harvest"):
                continue
            line = corpus[k[:2]][loc["line"]-1]
            require(line == loc["text"] and line[it["start"]:it["end"]] == it["quote"],
                    ("引文与底本不合",k))
            root, = [x for x in loc["items"] if x["id"] in ref["joint"] and
                     x["relation"] in ("入方","列药","组成","丸衣","减味")]
            require(root["object"] == a["material"] and root["subject"] == a["prescription"]
                    and root["quote"] in g["recipes"][slot[0]]["members"][slot[1]-1],
                    ("本位药材",k))
            if not (root["start"] <= it["start"] and it["end"] <= root["end"]):
                outside.append(k)
                require(line[root["start"]:it["end"]] == "麻黃（三兩）　去節。（一方四兩）　"
                        and it["object"] == "去节" and ci["JG23.36@4"]["use"] == "variant",
                        ("药名引文外的麻黄修治及异量",k))
            r, label = it["relation"], it["object"]
            expected[k] = ("recipe",*slot,("process",r,label))
            old_label = a.get("preparation",f["object"][1])
            old.add((*slot,r,old_label))
            if old_label != label:
                wrong[k[:2]] += 1
            src = sources[k]
            j, = ref["laws"]
            h = laws[j][1]
            head = atoms[h]
            require((src["atom"],src["law"],src["kind"],src["value"]) == (h,j,ref["role"],label)
                    and tuple(head[:4]) == ("ingredient",a["prescription"],slot[1],a["material"])
                    and tuple(head[8:10]) == (r,a["material"]), ("限定对应关系",k))
            if head[6]:
                require(src["payload"] == "prepared" and src["offset"] == len(by_slot[slot])
                        and head[6][src["offset"]] == label, ("整列次序",k))
                by_slot[slot].append(k)
            elif head[7] or head[10]:
                field = "preparation" if head[7] else "harvest"
                require(src["payload"] == field and (head[7] or head[10]) == label,
                        ("单项载值",k))
            else:
                require(src["payload"] is None and ref["role"] in ("size","selection","step")
                        and a[ref["role"]] == label, ("仅公式载值",k))
                # 只在副本上撤去这一个参数。该值不在原结论原子内，不能从语义投影中删去。
                weaker = dict(f,args={key:v for key,v in a.items() if key != ref["role"]})
                require(freeze(content(k,weaker)) == freeze(head), ("原子已包含限定，须重审",k))
            if show:
                print(k,location_label(loc),loc["line"],it["quote"],*slot,a["material"],r,label,
                      ci[k]["formula"],j,h,sep="\t")
    require(Counter(src["payload"] for src in sources.values()) ==
            {"prepared":63,"preparation":637,"harvest":3,None:15} and
            len({src["law"] for src in sources.values()}) == 715 and
            outside == ["JG23.36@3"] and expected.keys() == sources.keys() and
            len(set(expected.values())) == 718 and len(old) == 714 and
            wrong == {"SH":4,"JG":14,"WB":63}, ("重投影的范围",outside,wrong))
    groups = {tuple(row["sources"]):row for row in process["groups"]}
    require(heads.keys() == by_slot.keys() and len(groups) == len(process["groups"]) == len(by_slot) == 59,
            "药位整列范围")
    for slot, refs in by_slot.items():
        row = groups[tuple(refs)]
        labels = [expected[k][-1][-1] for k in refs]
        require(row["values"] == labels and row["atoms"] == sorted(heads[slot]) and
                all(list(atoms[h][6]) == labels for h in heads[slot]), ("所附整列",slot))
    require(sum(map(len,heads.values())) == 175 and {h for row in groups.values() for h in row["atoms"]} ==
            {h for h,a in enumerate(atoms) if a and a[0] == "ingredient" and a[6]},
            "还有未核对的整列原子")
    # 与 Lean 两个反例所用的公式、律、前件、结论逐一核对。
    for k in ("WB01C.22@9","WB01C.22@10"):
        require(ci[k]["formula"] == 39858 and sources[k]["law"] == 36678 and
                list(atoms[sources[k]["atom"]][6]) == ["水煮","捣煎去渣入后药"], ("磁石",k))
    require(laws[sources["WB01I.29@72"]["law"]][:2] == [[52756],52826] and
            laws[sources["WB01I.29@75"]["law"]][:2] == [[52756,52829],52826] and
            tuple(atoms[52756]) == ("formulation",377) and freeze(atoms[52829]) ==
            ("time",(("event","末次醋熬"),("op","after"),("scope","course"))),
            "大黄两项的前件与结论")
    return expected


def check_columns(g, cfg, expected):
    """在成功列中从头原子反查。逐位置给出唯一所缺，故有必要性和充分性两向证据。"""
    table = g["objects"]["profiles"][cfg]
    profile = g["profiles"][cfg]
    p = g["program"]
    active = set(profile["active"])
    mask = 1 << CONFIGS.index(cfg)
    recorded = global_objects.properties(g,cfg)
    by_atom, extra = defaultdict(list), defaultdict(list)
    witnesses = defaultdict(list)
    reads = Counter()
    for k,src in g["objects"]["index"]["process"]["sources"].items():
        j = src["law"]
        require(recorded[expected[k]] == {True:[k]} and j in active and p["laws"][j][3][k] & mask,
                ("分项未接到本配置的属性或规则",k,cfg))
        by_atom[src["atom"]].append((k,j))
    bad = {row["input"] for row in profile["bad"]}
    for i,col in enumerate(profile["model"]):
        if i in bad:
            continue
        for h in col:
            for k,j in by_atom.get(h,()):
                missing = set(p["laws"][j][0]).difference(col)
                if not missing:
                    reads[k] += 1
                    continue
                require(len(missing)==1, ("违反单缺项前提",cfg,k,i))
                a, = missing
                witnesses[a].append((k,i))
                extra[k].append(i)
    require(table["process"] == {"reads":sum(reads.values()),"head_only":dict(extra)} and
            len(by_atom) == 680 and len(reads) == 718 and sum(reads.values()) == 1181 and
            len(extra) == 69 and sum(map(len,extra.values())) == 72, ("逐来源读回",cfg))
    require(Counter(p["atoms"][a][0] for a in witnesses) == {"formulation":16,"time":1}
            and extra["WB01I.29@75"] == [15393,15395,15396,15397] and
            reads["WB01I.29@75"] == 1 and reads["WB01I.29@72"] == 5 and
            52829 in profile["model"][15394], ("撤项见证",cfg))
    return dict(witnesses)


def check(doc, show=False):
    """旧版交付在内存中补出逐来源表。新交付需与重算结果完全一致。"""
    g, research = doc["global"],doc["research"]
    old = g["objects"]
    items = {it["id"]:it for loc in research["locations"] for it in loc["items"]}
    fresh = global_objects.build(g["formulae"],g["citations"],g["parameters"],
                                 g["program"],g["profiles"],g["recipes"],items)
    if "process" in old["index"]:
        require(old == fresh,"正式对象与内存重建不合")
    else:
        for cfg,base in old["profiles"].items():
            after = fresh["profiles"][cfg]
            require(after["attributes"] == base["attributes"]+4 and
                    all(after[k] == v for k,v in base.items() if k != "attributes"),
                    ("旧对象范围或前件改变",cfg))
    view = {k:g[k] for k in ("formulae","citations","parameters","program","profiles","recipes","signatures")}
    view["objects"] = fresh
    global_objects.verify(view,research)
    expected = source_check(view,research,show)
    return {cfg:check_columns(view,cfg,expected) for cfg in CONFIGS}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources", action="store_true", help="逐分项列出出处、引文、位置、译值及所据规则")
    args = parser.parse_args()
    if args.sources:
        print("分项\t篇条\t行\t原引\t制本\t药位\t药材\t关系\t释义\t公式\t律\t原子")
    cases = check(read_document(),args.sources)
    if args.sources:
        raise SystemExit
    for cfg, witnesses in cases.items():
        print(cfg,"逐项核对 718 项，完整前件 1181 次，仅查结论会多出",
              sum(map(len,witnesses.values())),"次，最少复核",len(witnesses),"项")
    print("有据联合逐撤，依次为原子、分项、列号、同类误读数")
    for atom, hits in sorted(cases["joint"].items()):
        print(atom,*hits[0],len(hits))
