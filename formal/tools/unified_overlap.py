"""七分书共同列，读正式表，重算树、切割和独立共享指标的平面代价。"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path

from global_closure import accepted
from global_conflicts import legal, relevant
from global_document import compact, load
from global_ledger import require
from global_math import BOOKS, CONFIGS
from global_named import joined
from global_program import ordered_codes
from global_solver_trials import _solve, _audit
from unified_trees import replay

ROOT = Path(__file__).resolve().parents[2]
BOOK = tuple(BOOKS)
N = len(BOOK)
FULL = (1 << N) - 1
V = tuple(1 << i for i in range(N))
E = tuple(a | b for a, b in combinations(V, 2))
SIZE = tuple(bin(i).count("1") for i in range(FULL + 1))


def names(s):
    return "-".join(book for book, v in zip(BOOK, V) if s & v)


def scopes(g, cfg):
    """与 unified_projection.package 同口径。纯公共拒绝律不能凭空让一本书提到某列。"""
    p = g["program"]
    laws = p["laws"]
    mask = 1 << CONFIGS.index(cfg)
    require(list(accepted(laws, cfg)) == g["profiles"][cfg]["active"], "整表生效范围不同")
    places = defaultdict(dict)
    for book, bit in zip(BOOK, V):
        active = list(accepted(laws, cfg, {book}))
        if cfg in ("adopted", "joint"):
            require(active == g["local"][book]["active"], ("分书采纳范围不同", cfg, book))
        here = defaultdict(list)
        for j in active:
            body, head, _, refs = laws[j]
            if any(bits & mask and key not in ("norms", "strict_order") for key, bits in refs.items()):
                for a in {abs(x) for x in [*body, head] if x}:
                    here[a].append(j)
        for o in p["options"]:
            if o["operator"] == "any" and o["mask"] & mask and o["source"].startswith(book):
                for x in {o["trigger"], *(a for pair in o["members"] for a in pair)}:
                    here[abs(x)].append(o["source"])
        for a, ids in here.items():
            require(0 < a < len(p["atoms"]) and p["atoms"][a], (book, a))
            places[a][bit] = ids
    return {a: sum(books) for a, books in places.items()}, places


def trees():
    """每个 Prüfer 字在剥叶时同时生成每条边一侧的书集。"""
    seen = set()
    for code in product(V, repeat=N-2):
        degree = Counter(code)
        side = {i: i for i in V}
        edges = []
        for j in code:
            i = next(x for x in side if not degree[x])
            c = side.pop(i)
            edges.append((i | j, c))
            degree[j] -= 1
            side[j] |= c
        i, j = side
        edges.append((i | j, side[i]))
        key = tuple(sorted(e for e, _ in edges))
        require(key not in seen, "树重复")
        seen.add(key)
        yield tuple(sorted(edges))
    require(len(seen) == N ** (N - 2), "树计数不符")


def split(s, cut):
    return 0 < (s & cut) < s


def parts(s, graph):
    """保留两端在 s 内的边，枚举连通分量。"""
    components = [i for i in V if i & s]
    for e in graph:
        if e & s == e:
            touch = [c for c in components if c & e]
            components = [c for c in components if not c & e] + [sum(touch)]
    return sorted(components)


def subtree(s, tree):
    out = s
    for edge, cut in tree:
        if split(s, cut):
            out |= edge
    return out


def optimize_dp(weight, load):
    """另按根分支的顶点集递推。分开求最大重叠和最小总中转。"""
    @lru_cache(None)
    def costs(root, group):
        rest = group ^ root
        if not rest:
            return 0, 0
        left = rest & -rest
        branch = rest
        keep, spend = -1, 10**9
        while branch:
            if branch & left:
                k0, c0 = costs(root, group ^ branch)
                for child in V:
                    if branch & child:
                        k1, c1 = costs(child, branch)
                        keep = max(keep, k0+k1+weight[root | child])
                        spend = min(spend, c0+c1+load[branch])
            branch = (branch - 1) & rest
        return keep, spend
    return costs(V[0], FULL)


def verify_tree(tree, counts, budget, expected):
    graph = [e for e, _ in tree]
    loss = broken = add = 0
    by_book = Counter()
    by_piece = Counter()
    require(len(parts(FULL, graph)) == 1 and len(set(graph)) == N-1, "连接结构不是树")
    for e, cut in tree:
        require(parts(FULL, [f for f in graph if f != e]) == sorted([cut, FULL ^ cut]), "切割错位")
    for s, n in counts.items():
        pieces = parts(s, graph)
        loss += (len(pieces) - 1) * n
        broken += int(len(pieces) > 1) * n
        by_piece[len(pieces)] += n
        padded = subtree(s, tree)
        require(len(parts(padded, graph)) == 1, "补列后仍断开")
        for book in V:
            if book & padded and not book & s:
                add += n
                by_book[names(book)] += n
                require(len(parts(padded ^ book, graph)) > 1, "中转可撤")
    require((loss, broken, add) == expected and loss <= budget, "直接计数与切割结果不同")
    return dict(sorted(by_piece.items())), dict(sorted(by_book.items()))


def summarize(label, supports, bank):
    counts = Counter(s for s in supports.values() if SIZE[s] >= 2)
    budget = sum(n * (SIZE[s] - 1) for s, n in counts.items())
    weight = {e: sum(n for s, n in counts.items() if e & s == e) for e in E}
    load = {c: sum(n for s, n in counts.items() if split(s, c)) for c in range(1, FULL)}
    # 两书独占的重叠强制直接边。核查只用这些边能否覆盖全部较大交集。
    forced = [e for e in E if e in counts]
    scores = []
    for tree in bank:
        loss = budget - sum(weight[e] for e, _ in tree)
        add = sum(load[c] for _, c in tree) - budget
        broken = sum(n for s, n in counts.items()
                     if sum((s & e) == e for e, _ in tree) < SIZE[s]-1)
        scores.append((loss, broken, add))
    best = tuple(map(min, zip(*scores)))
    require(optimize_dp(weight, load) == (budget - best[0], budget + best[2]), "两种最优界不符")
    winners = {i for i, z in enumerate(scores) if any(a == b for a, b in zip(z, best))}
    print(label, "总列/共享列/支持集数/独立相等数", len(supports), sum(counts.values()), len(counts), budget)
    print("最少缺项/断列/中转", best, "各自最优树数", tuple(sum(v[k] == best[k] for v in scores) for k in range(3)))
    print("两书独占所迫书对", len(forced), "仅用这些边时仍断开的列数",
          sum(n for s, n in counts.items() if len(parts(s, forced)) > 1))
    for i in sorted(winners):
        tree = bank[i]
        by_piece, by_book = verify_tree(tree, counts, budget, scores[i])
        print("树", " ".join(names(e) for e, _ in tree), scores[i],
              "按分量数", by_piece, "按中转书", by_book)
    if label == "joint":
        require(all(len(parts(s, forced)) == 1 for s in counts), "必要书对仍不充分")
        print("分书列数", [sum(bool(i & s) for s in supports.values()) for i in V])
        print("按出现书数", sorted(Counter(SIZE[s] for s in supports.values()).items()))
        print("书对/共同列/两书独占", [(names(e), weight[e], counts[e]) for e in E])
        for i in sorted(winners):
            print("边/直接共同/该切割所需", [(names(e), weight[e], load[c]) for e,c in bank[i]])
    return counts, scores, winners


def perimeter(s, order):
    """边长为一的正七边形。返回闭边界上三种弦各自的条数，两点时往返。"""
    seq = [i for i, b in enumerate(order) if b & s]
    out = [0, 0, 0]
    for x, y in zip(seq, seq[1:]+seq[:1]):
        gap = abs(x-y)
        out[min(gap, N-gap)-1] += 1
    return tuple(out)


def plane(counts, bank, scores):
    """全查 360 种布局、每种 16,807 棵树。用整数区间比较精确的弦长表达式。"""
    from struct import iter_unpack, pack
    layouts = [(V[0], *xs) for xs in permutations(V[1:]) if xs[0] < xs[-1]]
    require(N == 7 and len(layouts) == 360 and N*sum(counts.values()) < 65536, "平面计数界变动")
    # x = 2cos(π/7) 属于 (3/2, 2)，是下式在该段的唯一根。界限都用整数。
    unit = 10**17
    poly = lambda z: z**3 - unit*z**2 - 2*unit**2*z + unit**3
    lo, hi = 3*unit//2, 2*unit
    while hi-lo > 1:
        mid = (lo+hi)//2
        if poly(mid) < 0:
            lo = mid
        else:
            hi = mid
    require(poly(lo) < 0 < poly(hi), "弦长未隔离")
    third = lo*lo//unit - unit
    # 每条弦向下取整损失小于五个整数单位。不同三元组的比较区间须分离。
    error = 5*N*sum(counts.values())
    def value(z):
        return unit*z[0] + lo*z[1] + third*z[2]

    # 每布局三个 16 位无符号数。上述总数界保证每个分量的加法、数乘都没有进位。
    # 用一个长整数并排处理全部布局，最后对胜者再直接沿凸包重算。
    prices = {s: int.from_bytes(b"".join(pack("<HHH", *perimeter(s, order)) for order in layouts),
                                "little") for s in range(1, FULL+1) if SIZE[s] > 1}
    def all_layouts(table):
        word = sum(n * prices[s] for s, n in table.items())
        return iter_unpack("<HHH", word.to_bytes(6*len(layouts), "little"))

    def check(order, table):
        triples = [(perimeter(s, order), n) for s,n in table.items()]
        return tuple(sum(z[i]*n for z,n in triples) for i in range(3))

    def best(rows):
        current = None
        wins = []
        for i, j, z in rows:
            cost = value(z)
            if current is not None and z != current[1]:
                require(abs(cost-current[0]) > error, "两种弦长代价的区间仍有重叠")
            if current is None or cost < current[0]:
                current = cost, z
                wins = []
            if cost == current[0]:
                wins.append((i,j))
        return current, wins

    direct = list(all_layouts(counts))
    initial, first = best((i, None, z) for i,z in enumerate(direct))
    def expand(tree):
        table = Counter()
        for s, n in counts.items():
            table[subtree(s, tree)] += n
        return table

    def candidates():
        for j, tree in enumerate(bank):
            values = all_layouts(expand(tree))
            for i, z in enumerate(values):
                yield i, j, z

    shared, second = best(candidates())
    for tag, result, wins in [("原布局", initial, first), ("补列布局", shared, second)]:
        print(tag, "最小半周长", result[1], round(result[0]/(2*unit), 9), "并列数", len(wins))
        for i, j in wins:
            order = layouts[i]
            require(result[1] == check(order, counts if j is None else expand(bank[j])), "半周长复核")
            print("顺序", " ".join(names(b) for b in order), "原值", direct[i],
                  "树", " ".join(names(e) for e,_ in bank[j]) if j is not None else "未指定",
                  "缺项/断列/中转", scores[j] if j is not None else "")
    j = min(range(len(bank)), key=scores.__getitem__)
    for i, _ in first:
        z = check(layouts[i], expand(bank[j]))
        print("原布局和最少缺项树固定后", z, round(value(z)/(2*unit), 9))
    return initial[1], shared[1]


def sources(doc, g, support):
    references = [
        ("NJ77.3", 422, "見肝之病，則知肝當傳之與脾", 53431, 33496),
        ("SH06B.44", 406, "微熱消渴", 25382, 36207),
        ("JG13.6", 2319, "微熱消渴", 32328, 36207),
        ("SH07B.47", 715, "舌上乾燥而煩", 26557, 37773),
        ("WB01G.7", 339, "舌乾口渴", 37608, 37773),
        ("JG06.40", 1848, "肌膚甲錯", 30623, 42595),
        ("WB03C.1", 1037, "肌膚甲錯", 42161, 42595),
        ("SH06C.30", 481, "往來寒熱", 25611, 36475),
        ("SH07A.5", 586, "不往來寒熱", 26055, -36475),
        ("JG08.3", 1947, "往來寒熱", 31065, 36475),
        ("SH12B.38", 1263, "下利欲飲水者", 28064, 38234),
        ("WB02G.1", 674, "熱多，欲飲水者", 39726, 38234),
        ("WB02G.1", 674, "寒多，不欲飲水者", 39725, -38234),
        ("JG01A.2", 1502, "四季脾旺不受邪", 28990, -40565),
        ("WB01G.17", 349, "心不受邪，受邪則死", 37664, 40565),
    ]
    rows = {r["key"]: r for r in doc["research"]["locations"]}
    books = {b: (ROOT/"corpus"/(b+".txt")).read_text(encoding="utf-8").splitlines()
             for b in ("温病条辨", "伤寒杂病论","难经")}
    p = g["program"]
    for key, line, text, j, lit in references:
        row = rows[key]
        book = {"WB":"温病条辨", "NJ":"难经"}.get(key[:2], "伤寒杂病论")
        require(line == row["line"] and text in row["text"] == books[book][line-1], ("底本位置改变", key))
        body, _, _, refs = p["laws"][j]
        if j == 53431:
            require(body == [lit] and p["laws"][j][1] == 40559 and
                    any(r["law"] == j and key+"@1" in r["sources"] for r in g["correspondences"]),
                    "见肝病桥的来源改变")
            continue
        require(lit in body and j in g["local"][key[:2]]["active"] and any(
            k.startswith(key+"@") and bits & 4 for k,bits in refs.items()), ("判断方向或归属改变", j))
    for a, label, pair in ((36207, "微热", "SH-JG"), (37773, "舌干", "SH-WB"),
                           (42595, "肌肤甲错", "JG-WB"), (36475, "往来寒热", "SH-JG"),
                           (38234, "欲饮水", "SH-WB"), (40565, "受邪", "JG-WB")):
        require(p["atoms"][a] == ["observed", label] and names(support[a]) == pair, ("共同列改变", a))
    def args(k):
        return g["formulae"][g["citations"][k]["formula"]]["args"]
    require(args("JG01A.2@4")["target"] == "脾" and args("WB01G.17@2")["bearer"] == "心",
            "两处受邪的论元已改变")
    for key,j,token,quote in (("SH07A.45",26283,37401,"可與小柴胡湯"),
                              ("WB01G.12",37636,52066,"最忌用治瘧印板俗例之小柴胡湯")):
        row = rows[key]
        book = "温病条辨" if key.startswith("WB") else "伤寒杂病论"
        require(quote in row["text"] == books[book][row["line"]-1] and p["laws"][j][1] == token
                and token in p["laws"][53719][0], ("规范判断来源改变",key))
    # 抽出两片真实支持。每书两列，每书对一列，三重交集不同。
    require([names(support[a]) for a in (33721,33722,40564,48835)] ==
            ["SH-JG-WB","SH","JG","WB"], "三书读数对照改变")


def valid_frame(g, row):
    fixed = set(g["instantiation"]["profiles"]["joint"]["shared"]["forced_or_selected"])
    shared = set(g["instantiation"]["shared_atoms"])
    return (2503 in row and legal(g["program"]["atoms"], set(row)) and
            {a for a in row if abs(a) in shared} == fixed)


def witnesses(g, support):
    """在同一给定输入下验算仅一列不同的两个满足赋值。所试的列可以是后件。"""
    p = g["program"]
    atoms, laws = p["atoms"], p["laws"]
    active = g["profiles"]["joint"]["active"]
    fixed = set(g["instantiation"]["profiles"]["joint"]["shared"]["forced_or_selected"])
    shared = set(g["instantiation"]["shared_atoms"])
    base = fixed | {2503}
    require(len(active) == 53382 and atoms[2503] == ["scope", "patient"] and
            len(fixed) == 34 and len(shared) == 40, "有据联合的全部规则或共同值改变")
    repeated = {a for a,s in support.items() if SIZE[s] > 1}
    frozen = repeated & (shared | {2503})
    require(frozen == {2503, 4657, 4659} and frozen <= base, "固定列集合改变")
    signs = {a for j in active for a in [*laws[j][0], laws[j][1]]}
    for opt in p["options"]:
        if opt["operator"] == "any" and opt["mask"] & 4:
            signs.add(opt["trigger"])
            signs.update(a for pair in opt["members"] for a in pair)
    variable = repeated - frozen
    tests = sorted(a for a in signs if abs(a) in variable)
    external = relevant(laws, active)[0]
    require({abs(a) for a in tests} == repeated - frozen, "缺少的一列未说明")
    inputs = [list(ordered_codes(base | {a})) for a in tests]
    proposed = _solve(p, active, inputs)
    require(not proposed["bad"], "未能造出单项见证")
    models, diffs = [], {}
    for lit, yes in zip(tests, proposed["model"]):
        no = [x for x in yes if x != lit]
        require(set(yes) - set(no) == {lit}, ("撤项不是单列", lit))
        models.extend((no,yes))
        diffs[lit] = sorted(set(no)-base)
    # 两个三角形。第一组含既有分词上的舌干，第二组以两列明确的原文肯否替代。
    triples = [((0, 36207), (0, 37773), (0, 42595)),
               ((0, 36475, -36475), (0, 38234, -38234), (0, 42595))]
    cubes = {tuple(sorted(x for x in row if x)) for menu in triples for row in product(*menu)}
    require(all(set(row) <= external for row in cubes), "观察试例混入不许外给的后件")
    models.extend(sorted(base | set(row)) for row in sorted(cubes))
    facts = list(ordered_codes(base))
    for xs in models:
        require(valid_frame(g, xs),
                "时间、方次、肯否或共同值不符")
    # 两个见证都只须满足同一份原始输入。不得把求解时所试后件当成另一个给定事实。
    plan = dict(active=active, inputs=[facts]*len(models), model=models, bad=[])
    _audit(p, active, plan)
    replay([(dict(p, inputs=plan["inputs"]), plan, None)])
    single = {abs(a) for a,extra in diffs.items()
              if a in external and not any(abs(x) in repeated for x in extra)}
    print("非固定列/有号试验/其中外给/三列试验去重数", len(repeated-frozen), len(tests),
          len(set(tests)&external), len(cubes))
    print("外给一项后其余跨书列与底行完全一致的列数", len(single))
    return diffs, single


def repair(s, tree, forced):
    """只在原书对中选每列还欠的比较。用同列两端相等连通全部原分量。"""
    graph = [e for e,_ in tree]
    extra = []
    pieces = parts(s, graph)
    for e in forced:
        if e & s == e and not any(e & c == e for c in parts(s, graph + extra)):
            extra.append(e)
    require(len(parts(s, graph+extra)) == 1 and len(extra) == len(pieces)-1, "补核对方案未取等")
    return pieces, extra


def entries(g, support):
    """把全表分成分书已查、合并后才要查、可以直接补值的三部分。"""
    p = g["program"]
    laws, atoms = p["laws"], p["atoms"]
    active = g["profiles"]["joint"]["active"]
    local = {v: set(g["local"][b]["active"]) for v,b in zip(V,BOOK)}
    fixed = set(g["instantiation"]["profiles"]["joint"]["shared"]["forced_or_selected"])
    base = fixed | {2503}
    raw = {abs(x) for j in active for x in [*laws[j][0],laws[j][1]] if x}
    hidden = raw - support.keys()
    require(support.keys() <= raw and len(hidden) == 23, "未显示列改变")
    material = {x for x in hidden if atoms[x][0] == "material_reference"}
    locks = {abs(a) for a in fixed} & hidden
    require(len(material) == 16 and len(locks) == 6 and hidden-material-locks == {38165}
            and all(atoms[a][0] == "common_amount" for a in locks)
            and atoms[38165] == ["forbidden","prescribe","承气汤"], "隐藏列类型")
    opts = [o for o in p["options"] if o["operator"] == "any" and o["mask"] & 4]
    for o in opts:
        v = V[BOOK.index(o["source"][:2])]
        require(all(support[abs(x)] & v for x in [o["trigger"], *(a for pair in o["members"] for a in pair)]),
                "真析取未包含在分书")
    buckets = defaultdict(list)
    for j in active:
        need,h = laws[j][:2]
        xs = {abs(a) for a in [*need,h] if a}
        if xs & hidden:
            if j == 53699:
                require(set(need) == {35970,38165} and not h, "承气汤拒绝律")
                buckets["隐藏禁令"].append(j)
            elif h in material:
                require(xs & hidden == {h} and h not in need and -h not in need, "药物转引回用")
                buckets["药物对应"].append(j)
            else:
                require(xs & hidden == {abs(h)} and h in fixed and abs(h) in locks and
                        all(abs(x) not in hidden for x in need), "隐藏共用量被改写")
                buckets["共用量"].append(j)
            continue
        owners = [v for v in V if all(v & support[x] for x in xs)]
        if any(j in local[v] for v in owners):
            key = "分书已查"
        elif h == 2503:
            key = "受诊者固定"
        else:
            key = "同书可见" if owners else "跨书"
        buckets[key].append(j)
    print("整表归属", {k:len(v) for k,v in buckets.items()}, "分书真析取", len(opts))
    require(len(buckets["分书已查"]) == 53333 and len(opts) == 111 and
            buckets["同书可见"] == [53313,53446,53451] and
            buckets["跨书"] == [53431,53432,53447,53449,53685,53719,53723,53732] and
            len(buckets["受诊者固定"]) == 3, "剩余义务范围变化")
    return base, buckets, opts


def cross_laws(g, support, base, buckets):
    """逐撤 11 条，在同一份给证下复查所有其余律。另核 8 条跨书律的逐书整表来源。"""
    p = g["program"]
    active = g["profiles"]["joint"]["active"]
    rules = p["laws"]
    left = buckets["同书可见"] + buckets["跨书"]
    facts = list(ordered_codes(base))
    def violations(j):
        body,h = rules[j][:2]
        return set(body) | ({-h} if h else set())

    probes = [sorted(base|violations(j)) for j in left]
    rows = _solve(p,[j for j in active if j not in left],probes)
    require(not rows["bad"], "未获撤项赋值")
    blocks = []
    partials = []
    compare = []
    for j, row in zip(left, rows["model"]):
        y = set(row)
        body,h = rules[j][:2]
        require(violations(j) <= y and h not in y and valid_frame(g,y), ("未反驳本项",j))
        keep = [i for i in active if i != j]
        plan = dict(active=keep, inputs=[facts], model=[row], bad=[])
        _audit(p,keep,plan)
        blocks.append((dict(p,inputs=plan["inputs"]),plan,None))
        print("仅撤", j, "较固定输入添加", sorted(y-base))
        if j not in buckets["跨书"]:
            continue
        for book in V:
            outside = next(x for x in sorted(violations(j)) if not support[abs(x)] & book)
            partials.append(sorted(y-{outside}))
            compare.append((book,j,y))
    recovered = _solve(p,active,partials)
    require(not recovered["bad"] and len(compare) == 56, "跨书反例欠缺整表来源")
    for (bit,j,y), row in zip(compare,recovered["model"]):
        require(valid_frame(g,row) and
                all(not support.get(abs(a),0) & bit for a in y ^ set(row)), ("分书投影未恢复",j,bit))
    plan = dict(recovered, active=active, inputs=[facts]*len(compare))
    _audit(p,active,plan)
    blocks.append((dict(p,inputs=plan["inputs"]),plan,None))
    return blocks


def all_unions(p, active, opts, models, pairs):
    """一个二进制位表示一个标记对。直接检查两单列模型并集的每条律和真析取。"""
    for start in range(0,len(pairs),8192):
        contains = defaultdict(int)
        for i,(x,y) in enumerate(pairs[start:start+8192]):
            contains[x] |= 1 << i
            contains[y] |= 1 << i
        cover = defaultdict(int)
        for x, bits in contains.items():
            for a in models[x]:
                cover[a] |= bits
        require(not any(cover[a] & cover.get(-a,0) for a in cover if a>0), "合并出现相反两项")
        for j in active:
            body, h = p["laws"][j][:2]
            bits = cover[body[0]]
            for a in body[1:]:
                bits &= cover[a]
                if not bits:
                    break
            require(not (bits & ~cover[h]), ("合并另触发一律", j))
        for o in opts:
            good = 0
            for a,b in o["members"]:
                good |= cover[a] & ~cover[b]
            require(not (cover[o["trigger"]] & ~good), ("合并破坏真析取", o["source"]))


def frames(g, support, base, opts):
    """不同方本、同一起算点不相交的日次、相反先后。仅计不能在单书同时读到的两项。"""
    p = g["program"]
    active = g["profiles"]["joint"]["active"]
    atoms = p["atoms"]
    tagged = lambda tag: sorted(a for a in support if atoms[a][0] == tag)
    day = {}
    for a in tagged("time"):
        t = atoms[a][1]
        item = dict(t) if t and isinstance(t[0],list) else {}
        if item.get("op") in ("day_in","day_number","day_index","course_day","day_choice"):
            days = set(item.get("days",item.get("choices",[item.get("value",item.get("day"))])))
            require(days and days == set(range(min(days),max(days)+1)), ("日期有缺口",a))
            day[a] = item.get("anchor","illness_onset"),days
    def gaps(xs):
        return [(x,y) for x,y in combinations(xs,2)
                if not support[x] & support[y] and not legal(atoms,{x,y})]
    forms = tagged("formulation")
    first, second = gaps(forms), gaps(day)
    require(not gaps(tagged("before")) and len(first) == 89249 and len(second) == 405, "跨书标记缺口改变")
    require(all(legal(atoms,{x,y}) == (day[x][0] != day[y][0] or bool(day[x][1] & day[y][1]))
                for x,y in combinations(day,2)), "日期口径偏差")
    markers = forms+list(day)
    require(not (set(markers) & base) and all(p["laws"][j][1] not in markers for j in active)
            and all(a not in markers for o in opts for a,_ in o["members"]),
            "标记可能被强制产生，撤一项证明需重做")
    probes = [sorted(base | {a}) for a in markers]
    plan = dict(_solve(p,active,probes), active=active, inputs=probes)
    require(not plan["bad"], "单一标记无解")
    _audit(p,active,plan)
    models = dict(zip(markers,plan["model"]))
    for a, row in models.items():
        require(valid_frame(g,row) and sorted(x for x in row if x > 0 and
                atoms[x][0] in ("formulation","time","before")) == [a], ("混入第二个标记",a))
    all_unions(p, active, opts, models, first+second)
    print("方本/日次标记", len(forms),len(day), "跨书排斥对", len(first),len(second),
          "首对",first[0],second[0])
    return (dict(p,inputs=probes),plan,None)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--columns", action="store_true", help="输出每一共享列的见证、来源、断点和两种补法")
    args = parser.parse_args()
    doc = load(ROOT/"data"/"medical-harness.json")
    g = joined(doc["global"])
    bank = list(trees())
    print("分书顺序", BOOK, "枚举树数", len(bank))
    profile = {}
    for cfg in CONFIGS:
        support, places = scopes(g, cfg)
        profile[cfg] = support
        if cfg == "joint":
            sources(doc, g, support)
            joint_places = places
            counts, scores, winners = summarize(cfg, support, bank)
        elif cfg != "adopted":
            summarize(cfg, support, bank)
    require(profile["joint"] == profile["adopted"], "采用与有据联合的分书范围不同")
    full = profile["joint"]
    atoms = g["program"]["atoms"]
    diffs, single = witnesses(g, full)
    base, buckets, opts = entries(g, full)
    replay([*cross_laws(g, full, base, buckets), frames(g, full, base, opts)])
    variable = {abs(a): full[abs(a)] for a in diffs}
    _, bounds, _ = summarize("非固定见证列", variable, bank)
    summarize("外给相对底行", {a: full[a] for a in single}, bank)
    summarize("观察列", {a: s for a,s in full.items() if atoms[a][0] == "observed"}, bank)
    # 只撤受邪同一列的跨书相等，不改变金匮、温病各自的规则或任何一条原文。
    split_scope = dict(full)
    split_scope.pop(40565)
    split_scope.update({(-40565, v): v for v in V if full[40565] & v})
    summarize("按受邪论元分开", split_scope, bank)
    require(len(winners) == 1, "全表三项指标不再唯一同优")
    selected, = winners
    tree = bank[selected]
    require(scores[selected] == tuple(map(min, zip(*bounds))) == (500,476,708), "真实下界与结构上界不重合")
    forced = sorted(e for e in E if e in counts)
    require(len(forced) == 19 and set(forced) <= set(variable.values()), "强制书对缺少见证")
    require(plane(counts, bank, scores) == ((2535,786,509),(3725,432,381)), "平面代价发生改变")
    added = Counter()
    for a, s in sorted(full.items()):
        if SIZE[s] < 2:
            continue
        pieces, extra = repair(s, tree, forced)
        added.update(extra)
        if args.columns:
            print(compact(dict(atom=a, term=atoms[a], support=names(s),
                  sources={names(v): ids for v,ids in joint_places[a].items()},
                  components=[names(c) for c in pieces], compare=[names(e) for e in extra],
                  relay=names(subtree(s, tree)^s),
                  witnesses={lit: diffs[lit] for lit in (a,-a) if lit in diffs})))
    require(sum(added.values()) == 500 and len(added) == 13, "列级方案未取等")
    print("同时最少的补核对方案", [(names(e), n) for e,n in sorted(added.items())])


if __name__ == "__main__":
    main()
