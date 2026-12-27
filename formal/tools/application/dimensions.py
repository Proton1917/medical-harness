"""本草与制本的稀疏记载矩阵。用整系数列关系和非零子式核定有理秩。"""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
import gzip
from itertools import combinations, product
import json
from math import gcd
from pathlib import Path


ROOT = Path(__file__).resolve().parents[3]
DATA = ROOT / "solver" / "data"
CERT = ROOT / "formal" / "application" / "dimensions.json"
FIELDS = ("pair", "effect", "indication")


def require(condition, why):
    if not condition:
        raise ValueError(why)


def read(name):
    with gzip.open(DATA / f"{name}.json.gz", "rt", encoding="utf8") as stream:
        return json.load(stream)


def materia():
    doc = read("materia")
    lines = (ROOT / "corpus/神农本草经.txt").read_text(encoding="utf8").splitlines()
    keys, cols = [], []
    excluded = Counter()
    for subject in doc["subjects"]:
        key = subject["key"]
        words = defaultdict(set)
        for ref in subject["refs"]:
            item = doc["items"][ref]
            f = item["formal"]
            pred, arg = f["predicate"], f["args"]
            if pred not in ("flavour", "nature", "effect", "indication"):
                continue
            require(item["quote"] in lines[item["line"] - 1] and item["id"] == ref,
                    ("原文", key, ref))
            if (item["conditions"], item["unless"], item["time"]) != ([], [], ""):
                excluded[pred] += 1
                continue
            word = f["object"][1]
            require(isinstance(word, str) and word and item["mode"] == "陈述", ("词项", ref))
            if pred == "effect":
                # 未独立给动作和受事时，保留完整词及两个空位。
                word = (arg.get("action"), arg.get("target"), word)
            words[pred].add(word)
        words["pair"] = set(product(words["flavour"], words["nature"]))
        keys.append(tuple(key))
        cols.append({(tag, word): 1 for tag in FIELDS for word in words[tag]})
    require(len(keys) == len(set(keys)) == 446, "本草主体数或标识有变")
    return keys, cols, excluded


def versions():
    rules = json.loads((DATA / "versions.rules.json").read_text(encoding="utf8"))
    doc = read("versions")
    branch = doc["profiles"][rules["profile"]]["branch"]
    rows, addresses = [], []
    corpus = {k: (ROOT / path).read_text(encoding="utf8").splitlines()
              for k, path in rules["books"].items()}
    require(len(doc["recipes"]) == len(doc["slots"]), "制本和列药数不合")
    for i, (rec, slots) in enumerate(zip(doc["recipes"], doc["slots"])):
        require(len(slots) == len(rec["members"]), ("药位数", i))
        row, names = [], set()
        for pos, refs in enumerate(slots, 1):
            root, = [k for k in refs if doc["citations"][k]["role"] in rules["roots"]]
            f = doc["parameters"].get(root, {}).get(
                branch, doc["formulae"][str(doc["citations"][root]["formula"])])
            args = f["args"]
            require((f["recipe"], args["position"]) == (i, pos), ("药位错接", root))
            loc, t = doc["locations"][root.partition("@")[0]], doc["items"][root]
            text = corpus[root[:2]][loc["line"] - 1]
            require(loc["text"] == text and text[t["start"]:t["end"]] == t["quote"],
                    ("原药位引文", root))
            row.append((args["material"], args.get("role", rules["member"])))
            names.add(args["prescription"])
        name, = names
        key = rec["occurrences"][0]["locations"][1]
        addresses.append((key[:2], doc["locations"][key]["line"], name))
        rows.append(row)
    require(len(set(addresses)) == len(rows) == 524, "制本数有变")
    return addresses, rows, rules


def restrict(cols, fields):
    return [{key: v for key, v in c.items() if key[0] in fields} for c in cols]


def signature(c):
    return frozenset(c.items())


def classes(cols):
    groups = defaultdict(list)
    for j, c in enumerate(cols):
        groups[signature(c)].append(j)
    return groups


def canonical(x):
    return json.dumps(x, ensure_ascii=False, separators=(",", ":"))


def encode(cols):
    names = sorted({k for c in cols for k in c}, key=canonical)
    ids = {k: i for i, k in enumerate(names)}
    return names, [{ids[k]: v for k, v in c.items()} for c in cols]


def difference(a, u, b, v):
    # 两列交叉相乘，系数列同步运算，使每一步都能由原列线性组合表示。
    out = {key: a * x for key, x in u.items()}
    for key, y in v.items():
        z = out.get(key, 0) - b * y
        if z:
            out[key] = z
        else:
            out.pop(key, None)
    return out


def certify(cols):
    names, data = encode(cols)
    count = Counter(i for col in data for i in col)
    pivots, relations, basis = [], [], {}
    for j in sorted(range(len(data)), key=lambda k: (len(data[k]), k)):
        r, coefficients = data[j], {j: 1}
        while r:
            i = min(r, key=lambda i: (count[i], i))
            if i not in basis:
                basis[i] = r, coefficients
                pivots.append([i, j])
                break
            pivot, recipe = basis[i]
            g = gcd(pivot[i], r[i])
            a, b = pivot[i] // g, r[i] // g
            r = difference(a, r, b, pivot)
            coefficients = difference(a, coefficients, b, recipe)
            scale = gcd(*coefficients.values())
            if scale > 1:
                coefficients = {k: v//scale for k, v in coefficients.items()}
                r = {k: v//scale for k, v in r.items()}
        else:
            if coefficients[j] < 0:
                coefficients = {k: -v for k, v in coefficients.items()}
            relations.append([j, [[k, v] for k, v in sorted(coefficients.items())]])
    return dict(shape=[len(names), len(data)], pivots=pivots, relations=relations)


def verify(cols, cert):
    """从原矩阵重建选定子式。按行作有理消元，另逐条回代整数列关系。"""
    names, data = encode(cols)
    require(cert["shape"] == [len(names), len(data)], "矩阵大小不合")
    pivots = cert["pivots"]
    r = len(pivots)
    rows = [i for i, _ in pivots]
    selected = [j for _, j in pivots]
    for ids, length in ((rows, len(names)), (selected, len(data))):
        require(len(set(ids)) == r and all(type(x) is int and 0 <= x < length for x in ids),
                "子式重复或越界")
    positions = {key: i for i, key in enumerate(rows)}
    block = [{} for _ in range(r)]
    for h, j in enumerate(selected):
        for k, v in data[j].items():
            if k in positions:
                block[positions[k]][h] = Fraction(v)
    det = Fraction(1)
    for i, row in enumerate(block):
        require(row.get(i), ("子式主元为零", i))
        det *= row[i]
        for h in range(i+1, r):
            target = block[h]
            if i not in target:
                continue
            ratio = target[i] / row[i]
            for k, v in row.items():
                z = target.get(k, 0) - ratio * v
                if z:
                    target[k] = z
                else:
                    target.pop(k, None)
    require(det and det.denominator == 1, "子式不合")
    fixed = set(selected)
    free = set(range(len(data))) - fixed
    for j, vector in cert["relations"]:
        require(type(j) is int and j in free and len(dict(vector)) == len(vector),
                ("非基列重复或越界", j))
        free.remove(j)
        require(j in dict(vector), ("缺本列系数", j))
        total = Counter()
        for k, coef in vector:
            require(type(k) is int and (k == j or k in fixed) and type(coef) is int and coef,
                    ("关系越界", j, k))
            for i, v in data[k].items():
                total[i] += coef * v
        require(not any(total.values()), ("列关系不成立", j))
    require(not free, "有列未覆盖")
    return int(det)


def stats(cols, cert):
    m, n = cert["shape"]
    r = len(cert["pivots"])
    return dict(rows=m, columns=n, rank=r, nullity=n-r, left_nullity=m-r,
                empty=sum(not col for col in cols), distinct=len(classes(cols)),
                entries=sum(sum(col.values()) for col in cols), minor=verify(cols, cert))


def matrices():
    keys, cols, excluded = materia()
    main = [i for i, key in enumerate(keys) if key[1] == "main"]
    require(len(main) == 365 and len({keys[i][2] for i in main}) == 365, "主药范围")
    addresses, rows, rules = versions()
    matrices = {}
    for label, data in (("main", [cols[i] for i in main]), ("all", cols)):
        for size in (1, 2, 3):
            for fields in combinations(FIELDS, size):
                matrices[label + "/" + "+".join(fields)] = restrict(data, fields)
    for label, keep in (("members", lambda role: role == rules["member"]),
                        ("retained", lambda role: role != rules["removed"]),
                        ("all_slots", lambda role: True)):
        matrices["versions/" + label] = [Counter(k for k, role in row if keep(role)) for row in rows]
    # 只按主药显示名与给定药位名同字联查。乘法计检索命中次数，不给处方增加功效判断。
    for label, scope in (("main", main), ("all", range(len(keys)))):
        labels = [keys[i][2] for i in scope]
        require(len(labels) == len(set(labels)), ("同名主体需另判", label))
        for field in ("name", "pair", "effect", "indication", "effect+indication", "pair+effect+indication"):
            table = [{x: 1} for x in labels] if field == "name" else matrices[label + "/" + field]
            index = dict(zip(labels, table))
            out = []
            for c in matrices["versions/members"]:
                count = Counter()
                for word, n in c.items():
                    for row, hits in index.get(word, {}).items():
                        count[row] += n * hits
                out.append(count)
            matrices["lookup/" + label + "/" + field] = out
    return matrices, keys, addresses, excluded


def comparisons(data, keys, addresses):
    result = {}
    for prefix in ("all", "main"):
        whole = data[prefix + "/pair+effect+indication"]
        loss = {}
        for name, cols in data.items():
            if not name.startswith(prefix + "/"):
                continue
            ambiguous = [js for column, js in classes(cols).items()
                         if column and len({signature(whole[j]) for j in js}) > 1]
            loss[name.split("/")[1]] = dict(groups=len(ambiguous),
                                            subjects=sum(map(len, ambiguous)))
        result[prefix] = loss
    combined = data["all/pair+effect+indication"]
    same = classes(combined)
    duplicates = [[keys[j] for j in js] for col, js in same.items() if col and len(js) > 1]
    result["empty_subjects"] = [keys[j] for j in same.get(frozenset(), ())]
    result["same_nonempty"] = duplicates
    names = data["versions/members"]
    for label in ("main", "all"):
        hits = data["lookup/" + label + "/name"]
        result[label + "_match"] = dict(all=sum(a == b for a, b in zip(names, hits)),
            partial=sum(bool(b) and a != b for a, b in zip(names, hits)), none=sum(not b for b in hits))
    main = {key[0]: j for j, key in enumerate(keys) if key[1] == "main"}
    pair, effect = data["all/pair"], data["all/effect"]
    require(pair[main[5]] == pair[main[70]] and effect[main[5]] != effect[main[70]],
            "甘草与茯苓的投影反例改变")
    require(Counter(pair[main[63]]) == Counter(pair[main[2]]) + Counter(pair[main[5]]),
            "升麻的两组味性关系不合")
    idx = {(b, n): j for j, (b, n, _) in enumerate(addresses)}
    require(names[idx["SH", 1094]] + names[idx["JG", 2527]] == names[idx["JG", 2421]],
            "甘草麻黄汤计数列关系不合")
    require(names[idx["SH", 195]] == names[idx["JG", 2086]] == names[idx["JG", 2700]]
            and names[idx["WB", 100]] != names[idx["SH", 195]], "桂枝汤制本关系不合")
    return result


def describe(name, column, data, cert, keys, addresses):
    require(name in data and 0 <= column < len(data[name]), "矩阵名或列号有误")
    labels = ([k for k in keys if k[1] == "main"] if name.startswith("main/") else
              keys if name.startswith("all/") else addresses)
    cols = data[name]
    group = classes(cols)[signature(cols[column])]
    features = sorted(cols[column].items(), key=lambda kv: canonical(kv[0]))
    relation = dict(cert[name]["relations"]).get(column)
    return dict(column=column, subject=labels[column], features=features,
                same=[(i, labels[i]) for i in group if i != column],
                relation=None if relation is None else
                [(i, labels[i], coef) for i, coef in relation])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--show", nargs=2, metavar=("MATRIX", "COLUMN"))
    args = parser.parse_args()
    data, keys, addresses, excluded = matrices()
    proof = ({k: certify(cols) for k, cols in data.items()} if args.write else
             json.loads(CERT.read_text(encoding="utf8")))
    require(data.keys() == proof.keys(), "证书范围不合")
    report = {k: stats(cols, proof[k]) for k, cols in data.items()}
    compare = comparisons(data, keys, addresses)
    if args.show:
        print(json.dumps(describe(args.show[0], int(args.show[1]), data, proof, keys, addresses),
                         ensure_ascii=False))
        return
    if args.write:
        CERT.write_text(json.dumps(proof, ensure_ascii=False, separators=(",", ":")) + "\n",
                        encoding="utf8")
    print(json.dumps(dict(matrices=report, excluded=excluded, comparisons=compare), ensure_ascii=False))


if __name__ == "__main__":
    main()
