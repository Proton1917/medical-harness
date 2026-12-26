"""核对七分书的引用归属、配置采信和跨书重复字串。只读取已有交付和底本。"""
from collections import Counter, defaultdict
from itertools import combinations
import re
import unicodedata

from lookup import read_document
from outline import BOOKS, ROOT, TITLES

# 只作检索。去掉行首条号和标点，但不简化、校补、拼接跨行文字。
def search_text(text):
    text = re.sub(r"^〔[0-9.]+〕", "", text)
    return "".join(c for c in text if not c.isspace() and not unicodedata.category(c).startswith("P"))


def locations(document):
    data = {}
    for book in set(BOOKS.values()):
        data[book] = (ROOT / "corpus" / (book + ".txt")).read_text(encoding="utf8").splitlines()
    rows, items = {}, {}
    for row in document["research"]["locations"]:
        key = row["key"]
        text = data[BOOKS[key[:2]]][row["line"] - 1]
        if text != row["text"] or TITLES[key[:2]] != row["book"]:
            raise ValueError(f"定位不符 {key}")
        if row["scope"] != "结构定位":
            rows[key] = search_text(text)
        for item in row["items"]:
            if item["id"] in items or item["quote"] != text[item["start"]:item["end"]]:
                raise ValueError(f"引文位置不符 {item['id']}")
            items[item["id"]] = item
    return rows, items


def choices(document, items):
    g = document["global"]
    citations = g["citations"]
    if citations.keys() != items.keys():
        raise ValueError("分项不全")
    configs = tuple(g["configurations"])
    if configs != ("original", "adopted", "joint", "strict"):
        raise ValueError("配置顺序改变")
    def uses(c):
        x = c["use"]
        return x if isinstance(x, list) else [x] * len(configs)
    print("分书 分项 引文层 有据联合仅引述 强统一仅引述 另采转述 确认")
    for b, title in TITLES.items():
        keys = [k for k in items if k[:2] == b]
        joint, strict = (Counter(uses(citations[k])[i] for k in keys) for i in (2, 3))
        print(title, len(keys), sum(items[k]["layer"] == "引文" for k in keys),
              joint["quotation"], strict["quotation"], strict["assumed"], joint["confirmed"])
    layers = Counter((v["layer"] == "引文", uses(citations[k])[2]) for k,v in items.items())
    print("引文层在有据联合中", {use:n for (layer,use),n in layers.items() if layer})
    print("非引文层仅引述", layers[False,"quotation"])
    changed = [(k,c) for k,c in citations.items() if uses(c)[2] != uses(c)[3]]
    for k,c in changed:
        print(k, items[k]["speaker"], items[k]["quote"], uses(c)[2:], c["laws"])
    for k,c in citations.items():
        if uses(c)[2] == "confirmed":
            print("确认", k, items[k]["speaker"], items[k]["quote"], c["laws"])
    if len(changed) != 2 or {tuple(c["laws"]) for _,c in changed} != {(37459,)}:
        raise ValueError("引用的配置差异需复核")


def compare(rows):
    """只比较不同分书。每一行对仅计最长一次。相同前一字的命中从更早位置延长。"""
    minimum = 8
    groups = {b:[k for k in rows if k.startswith(b)] for b in TITLES}
    totals = Counter()
    print("分书对 行对数（依次至少8、12、16、24字） 最长字数 位置（字串只作检索）")
    for left, right in combinations(groups, 2):
        table = defaultdict(list)
        for k in groups[left]:
            t = rows[k]
            for i in range(len(t)-minimum+1):
                table[t[i:i+minimum]].append((k, i))
        hits = {}
        best = (0,"","","")
        for q in groups[right]:
            y = rows[q]
            for j in range(len(y)-minimum+1):
                for k,i in table.get(y[j:j+minimum], ()):
                    x = rows[k]
                    if i and j and x[i-1] == y[j-1]:
                        continue
                    m = minimum
                    while i+m < len(x) and j+m < len(y) and x[i+m] == y[j+m]:
                        m += 1
                    hits[k,q] = max(hits.get((k,q),0),m)
                    if m > best[0]:
                        best = m,k,q,x[i:i+min(m,20)]
        levels = (8,12,16,24)
        counts = [sum(n >= l for n in hits.values()) for l in levels]
        totals.update(dict(zip(levels,counts)))
        print(left,right,*counts,*best)
    print("合计",dict(totals))


def dossiers():
    # 标识对应文献表八处。枚举所有子集，逐个按包含关系求极小组。
    fixed = {"JG15.8", "JG15.10", "JG02B.7", "WB06C.6"}
    li = ["论酒客病", "论饮酒过伤"]
    wu = ["WB01F.8", "WB06A.11"]
    all_sites = sorted(fixed) + li + wu
    for named,spasm in ((False,False),(True,False),(False,True),(True,True)):
        options = []
        for size in range(len(all_sites)+1):
            for packet in combinations(all_sites, size):
                chosen = set(packet)
                if (fixed <= chosen and chosen.intersection(li[:1] if named else li)
                    and chosen.intersection(wu[:1] if spasm else wu)
                    and not any(old <= chosen for old in options)):
                    options.append(chosen)
        print("具名引书",int(named),"痉",int(spasm),"极小组数",len(options),
              "组大小",sorted({len(x) for x in options}))


def main():
    document = read_document()
    rows, items = locations(document)
    print("正文行",len(rows),"分项",len(items))
    choices(document, items)
    compare(rows)
    dossiers()


if __name__ == "__main__":
    main()
