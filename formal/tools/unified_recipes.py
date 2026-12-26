"""从正式数据重建制本药位与本草主药的联合记录，只检验数据表能否无损分解。"""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import prod
from pathlib import Path

from global_ledger import require
from global_objects import properties
from lookup import read_document


def catalogue(doc):
    g = doc["global"]
    recipes = g["recipes"]
    items = {i["id"]:i for row in doc["research"]["locations"] for i in row["items"]}
    slots = defaultdict(lambda: [[], [], []])
    herbs = defaultdict(lambda: [[], [], []])
    counts = Counter()
    for key, values in properties(g, "joint").items():
        require(len(values) == 1, ("属性未定", key))
        (value, origins), = values.items()
        field = key[-1]
        if key[0] == "recipe" and len(key) == 4:
            row = slots[key[1:3]]
            if field == ("member",):
                row[0].append(value)
            elif field[0] in ("quantity", "proportion", "unquantified"):
                row[1].append((field[0], value))
            else:
                require(field[0] == "process", key)
                for ref in origins:
                    f = g["parameters"][ref]["selected"] if ref in g["parameters"] else (
                        g["formulae"][g["citations"][ref]["formula"]])
                    args = f["args"]
                    relation, label = f["relation"], items[ref]["object"]
                    kinds = {"规格":"size", "采期":"harvest", "选材":"selection", "加入时点":"step"}
                    kind = kinds.get(relation, "preparation")
                    if "prepared" in args:
                        require(label in args["prepared"], ("共享制法列缺动作", ref))
                    else:
                        require(label == args[kind], ("动作与原分项不同", ref, args, label))
                    row[2].append((kind,label))
                    counts[kind] += 1
        elif key[0] == "herb" and key[2] == "main":
            row = herbs[key[1]]
            if field == "toxicity":
                row[2].append(value)
            elif field[0] in ("flavour", "nature"):
                require(value is True and key[4:6] == (("and",), ("or",)), key)
                row[int(field[0] == "nature")].append(field[-1])

    def slot(key):
        drugs, amounts, proc = slots[key]
        require(len(drugs) == 1, ("药位主体",key))
        return drugs[0], tuple(amounts), tuple(sorted(proc))

    forms = [(r["name"],tuple(slot((i,j+1)) for j in range(len(r["members"]))))
             for i,r in enumerate(recipes)]
    require(len(forms) == 524 and len(slots) == 2751 and len(herbs) == 365, "对象范围")
    require(sum(counts.values()) == 718, counts)
    return forms, {n:tuple(tuple(sorted(xs)) for xs in info) for n,info in herbs.items()}


def join(rows, degree):
    """所有 degree 元投影自然连接。逐位加值时只需再查含新位的窗口。"""
    rows = set(rows)
    n = len(next(iter(rows)))
    if n <= degree or len(rows) == 1:
        return rows
    projected = {idx: {tuple(r[i] for i in idx) for r in rows}
                 for idx in combinations(range(n), degree)}
    prefixes = projected[tuple(range(degree))]
    for i in range(degree,n):
        tests = [idx for idx in projected if idx[-1] == i]
        domain = {r[i] for r in rows}
        prefixes = {t for p in prefixes for x in domain for t in [p+(x,)]
                    if all(tuple(t[j] for j in idx) in projected[idx] for idx in tests)}
    return prefixes


def projected(forms, fields, named):
    groups = defaultdict(set)
    for name,slots in forms:
        key = len(slots), (name if named else None)
        groups[key].add(tuple(tuple(slot[i] for i in fields) for slot in slots))
    return groups


def hidden(rows, degree):
    """删去这一整行后，所有投影是否原封不动。"""
    n = len(next(iter(rows)))
    if n <= degree or len(rows) == 1:
        return set()
    needed = set()
    for idx in combinations(range(n),degree):
        freq = Counter(tuple(r[i] for i in idx) for r in rows)
        needed.update(r for r in rows if freq[tuple(r[i] for i in idx)] == 1)
        if needed == rows:
            break
    return rows - needed


def check_forms(forms):
    results = []
    for fields in [(0,), (0,1), (0,2), (0,1,2)]:
        for named in (False,True):
            groups = projected(forms,fields,named)
            size = sum(map(len,groups.values()))
            unary = sum(prod(len(set(col)) for col in zip(*rows)) for rows in groups.values())
            extra = {key:join(rows,2)-rows for key,rows in groups.items()}
            removable = sum(len(hidden(rows,2)) for rows in groups.values())
            count = sum(map(len,extra.values()))
            require(unary > size, "单项不产生错配")
            if count or removable:
                require(all(join(r,3) == r and not hidden(r,3) for r in groups.values()),
                        ("三位不足",fields,named))
            if fields == (0,) and not named:
                names = [tuple(s[0][0] for s in r) for rs in extra.values() for r in rs]
                print("仅保留药目时的两两错配",sorted(names))
                require(("栀子","生姜","枳实") in names, "三味错配")
            results.append((size,unary,count,removable))
            print("药位字段",fields,"按方名",named,"不同药列、单项连接、两两多出、两两可删",
                  results[-1])
    require(results == [(485,695662320526,9,2),(494,1556,0,0),
                        (503,2892129730067,0,0),(505,8402988,0,0),
                        (509,1220099874000,2,1),(512,3505,0,0),
                        (514,3176413658109,0,0),(515,8409502,0,0)], results)


def check_slots(forms):
    rows = {slot for _,slots in forms for slot in slots}
    extra = join(rows,2) - rows
    half = (("半夏","member"),(("quantity",("terms",((("denominator",1),
            ("dimension","capacity"),("numerator",1),("unit","升")),))),),
            (("preparation","洗"),))
    axes = [len(set(c)) for c in zip(*rows)]
    require(len(hidden(rows,2))==88 and axes == [483,158,129] and len(rows)==1493 and len(extra)==166 and half in extra,
            ("药位内拼接",axes,len(rows),len(extra)))
    print("药位、单项、两两多出、两两可删",len(rows),prod(axes),len(extra),len(hidden(rows,2)))


def check_context(doc, forms):
    """固定候选项为目录采用的方文关系是否出现，以及药列是否明写各字。"""
    loc = {r["key"]:r["items"] for r in doc["research"]["locations"]}
    skip = {"方名","方题","题名","入方","组成","列药","原量","用量","处理","制法","炮制"}
    grouped = defaultdict(list)
    for form,r in zip(forms,doc["global"]["recipes"]):
        entry, = r["occurrences"]
        labels = {x["relation"] for k in entry["locations"] for x in loc[k]
                  if x["layer"]=="方文" and x["relation"] not in skip}
        require("各" not in labels,"关系名与各字标记重名")
        if any("各" in s for s in r["members"]):
            labels.add("各")
        grouped[form].append(labels)
    choices = set.union(*(a for group in grouped.values() for a in group))
    differences = [a^b for group in grouped.values() for a,b in combinations(group,2)]
    require((len(choices),len(grouped),len(differences))==(288,515,9),"可分条件范围改变")
    forced = set.union(*(c for c in differences if len(c)==1))
    available = set.union(*differences)-forced
    require(forced=={"各","沿用"} and len(available)==42,"必要项变化")
    minimal = []
    for size in range(3):
        minimal = [tuple(sorted(forced))+extra for extra in combinations(sorted(available),size)
                   if all((forced|set(extra)) & c for c in differences)]
        if minimal:
            break
    require(size==2 and len(minimal)==12,"最少补充项变化")
    results = {}
    for fields in minimal:
        groups = defaultdict(set)
        for (name,slots),cases in grouped.items():
            for case in cases:
                groups[name,len(slots)].add(slots+tuple(f in case for f in fields))
        require(sum(map(len,groups.values()))==524,"四项未分开制本")
        added = [k for k,r in groups.items() for _ in join(r,2)-r]
        require(not any(hidden(r,2) for r in groups.values()),"存在可删制本")
        if added:
            print("错配位置", fields, added)
            require(len(added) == 1 and all(join(r,3)==r for r in groups.values()),
                    ("制本二位错配",fields,added))
        results[fields[2:]] = len(added)
    require(sum(results.values()) == 4 and results["服法","用水"]==0
            and results["服法","煎取量"]==1, "联系两位的额外损失")
    print("各、沿用另配两项时，二位重建的多出数", results)


def check_quantity(forms):
    for kind,expected in [("proportion",(485,9,2)),("quantity",(503,0,0))]:
        data = [(name,[(a,tuple(q for q in b if q[0]==kind)) for a,b,_ in slots])
                for name,slots in forms]
        groups = projected(data,(0,1),False)
        test = (sum(map(len,groups.values())),sum(len(join(r,2)-r) for r in groups.values()),
                sum(len(hidden(r,2)) for r in groups.values()))
        require(test==expected, (kind,test))
        print(kind,"单独加入量字段后，不同药列、二位多出、可删",test)


def nonempty(values):
    xs = sorted(values)
    for n in range(1,len(xs)+1):
        yield from combinations(xs,n)


def boxes(rows):
    """把最后两轴逐一取非空子集。第一轴总可扩到所有相容值。"""
    domains = tuple(set(c) for c in zip(*rows))
    all_sets = set()
    for sides in product(*(nonempty(xs) for xs in domains[1:])):
        tail = list(product(*sides))
        allowed = [x for x in domains[0] if all((x,)+t in rows for t in tail)]
        if allowed:
            all_sets.add(frozenset(product(allowed,*sides)))
    return [a for a in sorted(all_sets,key=lambda x:sorted(x)) if not any(a < b for b in all_sets)]


def cover(rows,family):
    """在全部极大直积中作精确覆盖。每步对一个尚未覆盖的点穷举其所属直积。"""
    options = {r:[i for i,b in enumerate(family) if r in b] for r in rows}
    def visit(todo,budget):
        if not todo:return []
        if not budget:return None
        r=min(todo,key=lambda x:(len(options[x]),x))
        for i in options[r]:
            tail=visit(todo-family[i],budget-1)
            if tail is not None:return [i]+tail
    for k in range(1,len(rows)+1):
        found=visit(rows,k)
        if found is not None:return found
    raise ValueError("没有覆盖")


def packing(rows,family):
    """寻找任意两点不能同属一个直积的集合，作为共享标记个数的下界。"""
    forbidden = {r:set.union(set(),*(b for b in family if r in b)) for r in rows}
    def visit(todo,k):
        if k<=0:return []
        while len(todo)>=k:
            x=min(todo,key=lambda a:(len(forbidden[a]&todo),a))
            tail=visit(todo-forbidden[x],k-1)
            if tail is not None:return [x]+tail
            todo=todo-{x}
    for k in range(1,len(rows)+1):
        found=visit(rows,k)
        if found is None:return best
        best=found
    return best


def certificate(herbs):
    values = set(herbs.values())
    codes = [sorted(set(col)) for col in zip(*values)]
    rows = {tuple(domain.index(v) for v,domain in zip(r,codes)) for r in values}
    family = boxes(rows)
    selected = cover(rows,family)
    parts = [tuple(sorted(set(col)) for col in zip(*family[i])) for i in selected]
    witnesses = [packing(rows,family)]
    for i in range(3):
        pair = {(tuple(r[j] for j in range(3) if j != i),r[i]):r for r in rows}
        witnesses.append([pair[p] for p in packing(set(pair),boxes(set(pair)))])
    lines = [("recorded","Row",sorted(rows)), ("cover","Box",parts)]
    for n,xs in enumerate(witnesses):
        lines.append(("pack"+str(n),"Row",xs))
    print("坐标",codes,"共享标记数",len(selected),"下界",list(map(len,witnesses)))
    return "\n".join(f"def {name} : List {kind} := " + repr(items).replace(" ","")
                     for name,kind,items in lines)


def check_herbs(herbs):
    lean = Path(__file__).resolve().parents[1]/"MedicalHarness/Unified/RecipeFactors.lean"
    source = lean.read_text(encoding="utf8")
    recorded = source.split("-- 本草证书起\n")[1].split("\n-- 本草证书止")[0]
    require(recorded == certificate(herbs), "Lean 表、直积或互斥见证与原始资料重算不符")
    rows = set(herbs.values())
    complete = [r for r in herbs.values() if all(r)]
    require(len(rows)==52 and len(complete)==359 and len(set(complete))==47, "本草主药")
    extra = join(rows,2)-rows
    clean = set(complete)
    require(len(hidden(rows,2))==37 and extra == join(clean,2)-clean and len(extra)==6, "缺项对照")
    print("主药两两连接多出",sorted(extra),"可删",len(hidden(rows,2)))
    sizes = []
    for chosen in [clean]+[{(tuple(r[j] for j in range(3) if j != i),r[i])
                            for r in clean} for i in range(3)]:
        family = boxes(chosen)
        ws = packing(chosen,family)
        blocks = [family[i] for i in cover(chosen,family)]
        require(len(ws)==len(blocks) and set.union(set(),*blocks)==chosen and
                all(set(product(*map(set,zip(*b))))==b for b in blocks) and
                all(any(z not in chosen for z in product(*zip(x,y)))
                    for x,y in combinations(ws,2)), "完整记录上下界不合")
        sizes.append(len(blocks))
    require(sizes == [9,8,7,2],"完整记录最小值")
    print("完整记录共享标记数",sizes)


def main():
    doc = read_document()
    forms, herbs = catalogue(doc)
    check_slots(forms)
    check_forms(forms)
    check_context(doc,forms)
    check_quantity(forms)
    check_herbs(herbs)


if __name__ == "__main__":
    main()
