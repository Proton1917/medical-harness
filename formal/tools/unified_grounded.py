"""同一外给输入，逐书重算最小闭包和所有有据真析取，再同整表投影比较。"""
from argparse import ArgumentParser
from collections import Counter, defaultdict, deque
from itertools import combinations, product

from global_closure import consequences
from global_conflicts import CoverIndex, legal, minimal_keys, residual_indices
from global_ledger import require
from global_math import BOOKS
from global_named import joined
from global_solver_derivations import Search
from global_solver_labels import rows
from global_solver_options import _fan, _options
from lookup import read_document
from unified_projection import package, check_record, var


def union(values):
    bits = 0
    for v in values:
        bits |= v
    return bits


def places(bits):
    while bits:
        low = bits & -bits
        yield low.bit_length() - 1
        bits -= low


def codes(xs):
    return tuple(sorted(xs, key=abs))


class Table:
    def __init__(self, search, book=None):
        self.scope, self.ids, self.opts, _ = package(search.g, "joint", book)
        self.book = book
        self.laws = search.laws
        self.fan = _fan(self.laws, self.ids)
        self.fixed = {x for x in search.fixed if abs(x) in self.scope}
        self.members = {x for o in self.opts for x, _ in o["members"]}

    def solve(self, given, mask):
        """第 i 位代表第 i 份输入。按新发现的事实传递，初值只有当前列实给和固定共享量。"""
        m = defaultdict(int, ((x, w) for x, w in given.items() if abs(x) in self.scope))
        m.update(dict.fromkeys(self.fixed, mask))
        todo = deque(m)
        scheduled = set(m)
        while todo:
            x = todo.popleft()
            scheduled.remove(x)
            for j in self.fan.get(x, ()):
                need, h = self.laws[j][:2]
                new = m[x] & ~m.get(h, 0)
                for y in need:
                    if not new:
                        break
                    new &= m.get(y, 0)
                if new:
                    m[h] |= new
                    if h and h not in scheduled:
                        todo.append(h)
                        scheduled.add(h)
        bad = m.pop(0, 0) | union(v & m.get(-x, 0) for x, v in m.items() if x > 0)
        # 只保留相对闭包变动的析取成员。共同使用的成员不能按不同选择重复计。
        maybe, must = defaultdict(int), defaultdict(int)
        live = mask & ~bad
        for o in self.opts:
            active = live & m.get(o["trigger"], 0)
            if not active:
                continue
            free = [(x, active & ~m.get(b, 0)) for x, b in o["members"]]
            require(union(w for x, w in free) == active, "全阻挡仍有模型")
            for x, bits in free:
                maybe[x] |= bits
                must[x] |= bits & ~union(w for y, w in free if y != x)
        return m, bad, maybe, must


class Audit:
    def __init__(self, g):
        self.s = s = Search(g)
        self.full = Table(s)
        self.tables = {b: Table(s, b) for b in BOOKS}
        self.record = g["label_boundaries"]["profiles"]["joint"]
        self.topic = self.record["topic"]
        self.cols = g["joint_witness"]["profiles"]["joint"]["common_model"]["columns"]
        self.prescribed = [frozenset(s.p["inputs"][i]) for i in self.cols]
        self.external = s.external
        self.atoms = s.p["atoms"]
        self.inspect()

    def inspect(self):
        s, full = self.s, self.full
        require((len(s.active), len(s.external), len(s.fixed), len(s.shared), len(self.prescribed)) ==
                (53382, 20456, 34, 40, 10134), "联合基线改变")
        require(all(x <= s.external and legal(self.atoms, x) for x in self.prescribed), "规定列越域")
        require(self.topic in s.external and -self.topic not in s.external and
                self.atoms[self.topic] == ["scope", "patient"], "受诊者列不符")
        seen = set().union(*(t.scope for t in self.tables.values()))
        require(all(abs(x) in seen for x in s.external), "原外给项有隐藏列")
        hidden = full.scope - seen
        require(len(hidden) == 23 and len(seen) == 71594, "隐藏列改变")
        # 不从联合可行性定义书间条件。先独立读回剩余的可见义务和隐藏列用途。
        tail = set()
        local_ids = set().union(*(t.ids for t in self.tables.values()))
        before = {k for k in full.scope if self.atoms[k][0] == "before"}
        for j in s.active:
            needs, h = s.laws[j][:2]
            require(needs and all(needs), "空前件或拒绝项作前件")
            if h > 0:
                require(self.atoms[h][0] not in ("time", "formulation"), "时标或方本可被新增")
                if h in before:
                    require(all(legal(self.atoms, {h, y}) for y in before), "先后可能被破坏")
            require(abs(h) not in s.shared or h in s.fixed, "后件改变共享量")
            if j in local_ids:
                continue
            if any(abs(x) in hidden for x in needs):
                require(j == 53699 and set(needs) == {35970, 38165} and not h, "隐藏项有新用途")
            elif abs(h) in hidden:
                require(h in s.fixed or self.atoms[abs(h)][0] == "material_reference" and h > 0,
                        "隐藏后件无法补值")
            else:
                tail.add(j)
        require(tail == {53313, 53446, 53451, 53431, 53432, 53447, 53449, 53685, 53719,
                         53723, 53732, 53454, 53455, 53456}, "共同条件的可见部分改变")
        self.tail = tail
        self.base_cues = {s.laws[j][0][0] for j in tail if s.laws[j][1]}
        require(self.base_cues <= s.external and
                all(s.laws[j][1] not in self.base_cues for j in local_ids)
                and all(len(s.laws[j][0]) == 1 for j in tail if s.laws[j][1])
                and all(all(x not in full.members for x in [*s.laws[j][0], s.laws[j][1]]) for j in tail),
                "尾部前件可在分书导出或依赖补值")
        require(not any(abs(a) in hidden for a in s.external) and
                all(s.laws[j][1] != 38165 for j in s.active), "隐藏禁令可被触发")
        require(not ({abs(a) for a in s.external} & s.shared) and
                all(abs(x) not in s.shared and self.atoms[x][0] not in ("time", "before", "formulation")
                    for x in full.members), "补值影响参数或结构")
        require(full.members.isdisjoint(s.external) and set(s.members) == full.members and
                full.opts == list(_options(s.p, "joint", full.ids, None)[0].values()), "真析取范围不一致")
        for t in self.tables.values():
            require(set(t.ids) <= s.active_set and t.opts == [
                o for o in full.opts if o["source"].startswith(t.book)], "分书表超出联合表")
            t.outside = {s.laws[j][1] for j in s.active_set - set(t.ids)
                         if abs(s.laws[j][1]) in t.scope}
            t.foreign = []
            for o in full.opts:
                if o in t.opts:
                    continue
                visible = [a for a, _ in o["members"] if a in t.scope]
                if visible:
                    require(len(visible) == 1 and visible[0] not in t.members, "外来选项与本书重合")
                    t.foreign.append((o, visible[0]))
        for o in full.opts:
            overlap = {a for t in self.tables.values() for p, a in t.foreign if o == p}
            require(len(overlap) <= 1 and len(dict(o["members"])) == len(o["members"]),
                    "同一选择有多个跨书成员或重复成员")
        require(all(h not in self.full.members for h in self.base_cues), "可选项混入共同前件")
        require(sum(len(t.foreign) for t in self.tables.values()) == 5, "跨书选项变动")

    def compare(self, inputs, check=False):
        mask = (1 << len(inputs)) - 1
        given = defaultdict(int)
        for i, xs in enumerate(inputs):
            for x in xs:
                given[x] |= 1 << i
        m, bad, maybe, must = self.full.solve(given, mask)
        ok = mask & ~bad
        result, removed = {}, defaultdict(int)
        base, absent, errors = defaultdict(int), defaultdict(int), 0
        local = {}
        # 同一有号项在至少一书有据的列，且所有看见它的书都容许，才可出现在合并行。
        for b, t in self.tables.items():
            z, error, add, fixed = local[b] = t.solve(given, mask)
            errors |= error
            for x, bits in z.items():
                base[x] |= bits
        for b, t in self.tables.items():
            z, _, add, _ = local[b]
            for x in base.keys() | self.full.members:
                if abs(x) in t.scope:
                    absent[x] |= mask & ~(z.get(x, 0) | add.get(x, 0))
        fail = errors | union(w & absent[x] for x, w in base.items())
        for b, t in self.tables.items():
            z, _, add, _ = local[b]
            for o in t.opts:
                avail = union((z.get(x, 0) | add.get(x, 0)) & ~absent[x] for x, _ in o["members"])
                fail |= z.get(o["trigger"], 0) & ~avail
        tail_bad = 0
        for j in self.tail:
            need, head = self.s.laws[j][:2]
            enabled = mask
            for x in need:
                enabled &= base.get(x, 0)
            tail_bad |= enabled & ~base.get(head, 0)
        drop = mask & ~fail & tail_bad
        # 另按全部可见位比较，不仅核对外来后件。未记录和明否各自保留。
        for b, t in self.tables.items():
            z, error, add, fixed = local[b]
            require(not error & ok and all(w & ~m.get(x, 0) == 0 for x, w in z.items()),
                    ("分书不能嵌入", b))
            diff = outside = forced = 0
            if check:
                all_diff = union(w & ~z.get(x, 0) for x, w in m.items() if abs(x) in t.scope)
                all_outside = union(w & ~(z.get(x, 0) | add.get(x, 0)) for x, w in m.items()
                                    if abs(x) in t.scope)
                all_forced = union(w & ~(z.get(x, 0) | fixed.get(x, 0)) for x, w in m.items()
                                   if abs(x) in t.scope)
            for x in t.outside:
                new = m.get(x, 0) & ~z.get(x, 0)
                diff |= new
                outside |= new & ~add.get(x, 0)
                forced |= new & ~fixed.get(x, 0)
            if check:
                require(not ok & ((all_diff ^ diff) | (all_outside ^ outside) |
                                  (all_forced ^ forced)), "第一处新增后件未覆盖可见差异")
            more = less = 0
            for o, x in t.foreign:
                new = maybe.get(x, 0) & ~z.get(x, 0)
                more |= new
                less |= must.get(x, 0) & ~z.get(x, 0)
                removed[x] |= new
            # project 失败表示有联合行投回去无据，lift 失败表示有独立分书行无法原样扩充。
            project, lift = (outside | more) & ok, (forced | less) & ok
            result[b] = dict(closure=diff & ok, project=project, lift=lift, any=project | lift,
                             disjoint=(outside | less) & ok, conflict=bad & ~error)
        any_book = {k: union(d[k] for d in result.values()) for k in next(iter(result.values()))}
        # 每个析取至多有一个成员在其他书可见。取所有仍能保留的成员，再查各式。
        blocked = 0
        for o in self.full.opts:
            keep = union((m.get(a, 0) | maybe.get(a, 0)) & ~removed[a] for a, _ in o["members"])
            blocked |= m.get(o["trigger"], 0) & ok & ~keep
        require(not blocked & ~any_book["disjoint"], "筛去无据投影造成额外无解")
        require((fail | tail_bad) == (bad | any_book["disjoint"]), "独立拼合与有据联合不符")
        any_book.update(no_overlap=ok & fail, removed_by_tail=ok & drop,
                        all_local=bad & ~errors, overlap_only=bad & ~fail)
        result["ALL"] = any_book
        return bad, result

    def support_inputs(self):
        """每个外来后件及每个跨书析取的触发、隐藏支全阻挡，都取全体极小支持。"""
        s = self.s
        foreign = {o["trigger"]: (o, x) for t in self.tables.values() for o, x in t.foreign}
        goals = set(foreign).union(*(t.outside for t in self.tables.values()))
        terms, laws = s.cone(goals)
        require(not {abs(x) for x in terms} & s.shared, "前驱遇到共享量")
        upper, _ = s._upper(terms, laws, [], s.fixed, set())
        supp = {x: [frozenset(row) for row in rows] for x, rows in upper}
        check_cover(s, supp, laws)
        candidates = {u for x in goals for u in supp[x]}
        hidden = []
        for o, x in foreign.values():
            needs = [o["trigger"], *(b for a, b in o["members"] if a != x)]
            ts, rs = s.cone(needs)
            require(not {abs(a) for a in ts} & s.shared, "隐藏阻挡遇到共享量")
            extra, joint = s._upper(ts, rs, needs, s.fixed, set())
            more = {a: [frozenset(row) for row in items] for a, items in extra}
            check_cover(s, more, rs)
            exact = set(minimal_keys({frozenset.union(*group)
                        for group in product(*(more[y] for y in needs))}))
            require(exact == {facts - {0} for facts, _ in joint}, "阻挡合取丢失极小项")
            candidates.update(exact)
            hidden.extend(exact)
        print("外来目标、依赖列、前驱律、隐藏全阻挡支持、唯一候选",
              len(goals), len(terms), len(laws), len(hidden), len(candidates), flush=True)
        return candidates

    def test(self, samples, title, detail=False, prescribed=False):
        xs = sorted({row for row in samples if legal(self.atoms, row)}, key=lambda x: (len(x), codes(x)))
        require(all(row <= self.external for row in xs), "输入超出原外给域")
        if prescribed:
            require(len(xs) == len(self.cols), "规定共存列缺失或重复")
        batches = defaultdict(lambda: defaultdict(set))
        failed = 0
        for start in range(0, len(xs), 8192):
            block = xs[start:start+8192]
            bad, result = self.compare(block, check=True)
            failed += bin(bad).count("1")
            for b, differences in result.items():
                for kind, w in differences.items():
                    batches[b][kind].update(block[i] for i in places(w))
        print(title, "合法输入、联合不相容", len(xs), failed)
        for b, d in batches.items():
            if prescribed:
                print(b, "闭包差、投回失败、扩充失败、有别、无交、仅投回、仅扩充",
                      *(len(d[k]) for k in ("closure", "project", "lift", "any", "disjoint")),
                      len(d["project"]-d["lift"]), len(d["lift"]-d["project"]))
                if b == "ALL":
                    print("重叠处即失配、B 另排", len(d["no_overlap"]), len(d["removed_by_tail"]))
                if detail:
                    for name in ("any", "project", "lift", "disjoint"):
                        print(b, name, [i for i, x in zip(self.cols, self.prescribed) if x in d[name]])
            else:
                kinds = ("closure", "project", "lift", "any", "disjoint")
                frontier = {k: set(minimal_keys(d[k])) for k in kinds}
                print(b, "极小闭包差、投回失败、扩充失败、有别、无交", *(len(frontier[k]) for k in kinds),
                      "有别的最小组", list(codes(min(frontier["any"], key=lambda u: (len(u), codes(u))))))
                if detail:
                    for k in kinds:
                        print(b, k, sorted((codes(row) for row in frontier[k]), key=lambda x: (len(x), x)))
        return batches

    def bridges(self):
        """在联合相容域上另找 F0 非空但 FB 空的全部极小输入。重叠相符本身不对缩小封闭。"""
        s, wb, sw = self.s, self.tables["WB"], self.tables["SW"]
        markers = {s.laws[j][0][0] for j in self.tail if s.laws[j][1] == self.topic}
        require(markers == {36412, 36414, 36417} and
                all(any(s.laws[j][:2] == [[x], 33957] for j in self.tables["SH"].ids)
                    for x in markers), "三类受诊者不再蕴涵禁汗")
        require(33957 in wb.scope and 33957 not in wb.members | s.external and
                16561 in sw.scope and 16561 not in sw.members | s.external | s.fixed and
                all(s.laws[j][1] != 16561 for j in sw.ids), "禁汗的分书支持改变")
        terms, ids = s.cone([33957])
        local = sorted(set(wb.ids).intersection(ids))
        require(not {abs(a) for a in terms} & s.shared, "禁汗前驱涉及共享量")
        upper, _ = s._upper(terms, local, [], s.fixed, set())
        support = {a: [frozenset(xs) for xs in items] for a, items in upper}
        check_cover(s, support, local)
        cases = {frozenset({x}) for x in self.base_cues - markers}
        for marker in markers:
            for xs in support[33957]:
                row = xs | {marker}
                if self.topic in row or not legal(self.atoms, row):
                    continue
                bad, result = self.compare([row])
                if not bad and not result["ALL"]["removed_by_tail"]:
                    w = wb.solve(dict.fromkeys(row, 1), 1)[0]
                    require(16561 in w, "未能排除较大背景中重叠相符")
                if result["ALL"]["removed_by_tail"]:
                    cases.add(row)
        require(all(self.compare([{marker}])[1]["ALL"]["no_overlap"] for marker in markers),
                "单一受诊者类已经重叠相符")
        require(len(cases) == len(set(minimal_keys(cases))) and
                all(self.compare([r])[1]["ALL"]["removed_by_tail"] for r in cases),
                "桥接排除的输入不极小或无效")
        fixed = [row | {self.topic} for row in cases if not row & markers]
        require(all(self.compare([r])[1]["ALL"]["removed_by_tail"] for r in fixed),
                "补受诊者后桥接失效")
        print("B 另排且联合相容的极小输入，原域、固定患者、温病禁汗极小支持",
              len(cases), len(fixed), len(support[33957]), sorted(codes(row) for row in cases))

    def conflicts(self):
        """在旧验收给定的完整极小冲突表上，重验联合拒绝并区分各书是否独自拒绝。"""
        patient = set(self.record["patient"])
        data = defaultdict(Counter)
        batch = []
        def consume():
            bad, comp = self.compare([row for row, _ in batch])
            require(bad == (1 << len(batch)) - 1, "原冲突有一项未能重现")
            for b, rec in comp.items():
                for j, name in enumerate(("原域", "固定患者")):
                    mask = union(1 << i for i, (_, k) in enumerate(batch) if k == j)
                    data[name][b] += bin(rec["conflict"] & mask).count("1")
                    if b == "ALL":
                        for k in ("all_local", "overlap_only"):
                            data[name][k] += bin(rec[k] & mask).count("1")
        for i, (xs, _, _) in enumerate(rows(self.record)):
            batch.append((xs, 0))
            if i in patient:
                batch.append((set(xs) | {self.topic}, 1))
            if len(batch) >= 8192:
                consume()
                batch.clear()
        if batch:
            consume()
        print("联合无解而指定书有解。ALL 指至少一书有解，all_local 指七书分别有解，overlap_only 指重叠相符", {k: dict(v) for k, v in data.items()})


def restrict(row, scope):
    return frozenset(a for a in row if abs(a) in scope)


def direct(table, cases):
    """另用原工具求闭包，逐个穷举已触发选项子集，不用上界判据。"""
    seeds = [restrict(row, table.scope) | table.fixed for row in cases]
    live, _, bad = consequences(table.laws, table.ids, seeds)
    records = [set() for _ in seeds]
    for a, which in live.items():
        for i in which:
            records[i].add(a)
    out = []
    for i, base in enumerate(records):
        if i in bad:
            out.append(set())
            continue
        active = [{x for x, b in o["members"] if b not in base}
                  for o in table.opts if o["trigger"] in base]
        choices = set().union(*active) - base
        worlds = {frozenset(base.union(extra)) for size in range(len(choices)+1)
                  for extra in combinations(choices, size) if all(group & base or group.intersection(extra)
                                                                for group in active)}
        require(worlds, "闭包相容而没有可选成员")
        out.append(worlds)
    return out


def crosscheck(audit):
    examples = [set(), {3330}, {25157}, {3330, 25157}, {50435}, {71365}, {50435, 71365},
                {34008}, {34008, 721}, {36412,49685}, {36412,49685,2503},
                {2415,3812}, {16555,16557,16558,16560}, {16555,16557,16558,16560,48727}]
    cases = [*audit.prescribed, *map(frozenset, examples)]
    require(all(x <= audit.external and legal(audit.atoms, x) for x in cases), "示例越域")
    joint = direct(audit.full, cases)
    local = {b: direct(t, cases) for b, t in audit.tables.items()}
    bad, estimated = audit.compare(cases)
    stats = Counter()
    tail_drop, losses = [], defaultdict(list)
    for j, key, need, head in [
        (2418,"SW19.40@5",{2415},3786), (2435,"SW19.40@19",{3812},3811),
        (36646,"WB01C.20@6",{50435},50687), (52772,"BC327.4@5",{71365},50687),
        (53451,"link/profuse.implies.sweat",{34008},721), (25544,"SH06C.17@1",{36412},33957),
        (36400,"WB01C.1@1",{49685},33957), (53456,"link/act.淋家",{36412},2503),
        (53416,"link/person.SW17.39@5",{-3337},-25157),
        (53417,"link/person.LS08.8@21",{-20536},-25157),
        (2142,"SW17.39@5",{3330},-3337), (14496,"LS08.8@21",{3330},-20536),
        (11758,"SW74D.31@9",{16555,16557,16558,16560},16559),
        (35980,"WB01A.13@4",{48727},16561)]:
        xs, h, _, refs = audit.s.laws[j]
        require(j in audit.s.active_set and set(xs) == need and h == head and refs[key] & 4,
                ("引文与正式律不符", key, j))
    for i, worlds in enumerate(joint):
        require(bool(worlds) != bool(bad >> i & 1), "有向相容性未对齐")
        views = {tuple(restrict(w, t.scope) for t in audit.tables.values()) for w in worlds}
        independent = [local[b][i] for b in BOOKS]
        f0, fb = set(), set()
        for group in product(*independent):
            combined = frozenset.union(*group)
            if any(restrict(combined, t.scope) != piece
                   for piece, t in zip(group, audit.tables.values())):
                continue
            f0.add(group)
            if legal(audit.atoms, combined) and all(not combined.issuperset(audit.s.laws[j][0])
                    or audit.s.laws[j][1] in combined for j in audit.tail):
                fb.add(group)
        expected = {group for group in views if all(z in avail for z, avail in zip(group, independent))}
        require(expected == fb and (not fb or f0 == fb), "有据投影不符合独立拼合条件")
        if not worlds:
            continue
        for k, b in enumerate(BOOKS):
            ours = {v[k] for v in views}
            theirs = independent[k]
            for name, z in (("project", ours - theirs), ("lift", theirs - ours),
                            ("disjoint", ours.isdisjoint(theirs))):
                require(bool(z) == bool(estimated[b][name] >> i & 1), ("两法不一致", i, b, name))
            if i < len(audit.cols) and fb and {v[k] for v in fb} != theirs:
                losses[b].append(audit.cols[i])
        if i < len(audit.cols):
            stats.update(dict(global_rows=len(worlds), distinct_joint=len(views),
                              independent_rows=sum(map(len, independent)), overlap=len(f0),
                              common=len(fb), overlap_cases=int(bool(f0)), common_cases=int(bool(fb))))
            if f0 and not fb:
                tail_drop.append(audit.cols[i])
    print("独立穷举", dict(stats), "B 排除", tail_drop, "有共同组但分书投影不全", dict(losses))
    require(tail_drop == [audit.s.p["named"]["第五禁刺原引"]] and
            dict(losses) == {"SW": [762,1257]}, "规定输入上的差异改变")
    offset = len(audit.cols)
    require(not joint[offset+3] and restrict(next(iter(joint[offset+1])), {25157}) == {-25157}
            and restrict(next(iter(joint[offset+2])), {25157}) == {25157}
            and not restrict(next(iter(joint[offset])), {25157}), "正、反、未记或冲突错接")
    require(estimated["ALL"]["any"] >> (offset+4) & 1 and not estimated["ALL"]["any"] >> (offset+6) & 1,
            "同一主治的双来源没有恢复")
    require(len(joint[offset+11]) == 9 and len(joint[offset+12]) == 3 and
            {restrict(w,{5567,12779}) for w in joint[offset+13]} == {frozenset({12779})},
            "析取补值或阻挡没有保留")
    # 在同一份输入上，联合读数可以通过开放分书验算，仍可能没有分书来源。
    for b, col, extra in (("BC",offset+4,50687), ("SH",audit.cols.index(762),1628),
                          ("LS",audit.cols.index(1257),3813)):
        scope, _, _, tags = package(audit.s.g, "joint", b)
        record = next(restrict(w,scope) for w in joint[col] if extra in w)
        check_record(audit.atoms, tags, set(map(var, record)))
        require(record not in local[b][col], ("意外的分书支持", b, col))


def check_cover(search, supports, ids):
    """给任意输入的实际证明树归纳，已给有单项支持，每一产生式的支持合取都被覆盖。"""
    # 每个列出的支持也必须能从实给项真正推出该列，避免伪短支持压住合法候选。
    todo = defaultdict(list)
    for x, sets in supports.items():
        for fs in sets:
            todo[fs].append(x)
    fan = _fan(search.laws, ids)
    for fs, goals in todo.items():
        known = set(fs)
        work = list(fs)
        while work:
            for j in fan.get(work.pop(), ()):
                body, head = search.laws[j][:2]
                if head not in known and known.issuperset(body):
                    known.add(head)
                    work.append(head)
        require(known.issuperset(goals), "支持没有实际推导")
    covers = {a: CoverIndex(set(items)) for a, items in supports.items()}
    candidates = {a: residual_indices(items) for a, items in supports.items() if len(items) > 4}
    for x, ys in supports.items():
        index = covers[x]
        require(len(ys) == len(index.keys) and not any(map(index.smaller, ys)) and
                all(fs and fs <= search.external for fs in ys), "外给支持不合要求")
        if x in search.external:
            require(frozenset({x}) in index.keys, "缺外给单项")
    def check(needs, head, prefix):
        if covers[head].covered(prefix):
            return True
        if not needs:
            return False
        x, *rest = needs
        ys = supports[x]
        positions = candidates[x](prefix) if x in candidates else range(len(ys))
        return all(check(rest, head, prefix | ys[i]) for i in positions)
    for j in ids:
        need, head = search.laws[j][:2]
        require(head and check(sorted(need, key=lambda x: len(supports[x])), head, frozenset()),
                ("支持集未覆盖该律", j))


def single(audit, values):
    xs = frozenset(values)
    require(xs <= audit.external and legal(audit.atoms, xs), "须使用原外给域且输入合法")
    print("输入", [(x, audit.atoms[abs(x)]) for x in codes(xs)])
    bad, result = audit.compare([xs], check=True)
    joint = audit.full.solve(dict.fromkeys(xs, 1), 1)[0]
    for table in (audit.full, *audit.tables.values()):
        z, error, maybe, must = table.solve(dict.fromkeys(xs, 1), 1)
        print(table.book or "联合", "无解" if error else "相容")
        if error:
            continue
        print("  直接推出", codes(set(z) - xs - table.fixed))
        print("  可补成员", codes({x for x, w in maybe.items() if w} - z.keys()),
              "其中强制", codes({x for x, w in must.items() if w} - z.keys()))
        print("  每组至少取一项", [(o["source"], [x for x,b in o["members"] if b not in z])
              for o in table.opts if o["trigger"] in z])
        if table.book and not bad:
            print("  联合闭包新增", codes(restrict(joint, table.scope) - z.keys()))
    if not bad:
        print("  各书失败方向", {b: [k for k in ("closure","project","lift") if r[k]]
                               for b, r in result.items() if b != "ALL" and r["any"]})
        print("F0 非空", not result["ALL"]["no_overlap"], "FB 非空", not result["ALL"]["disjoint"])


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--detail", action="store_true", help="打印各组最小反例的实际外给项及规定列号")
    ap.add_argument("--cases", action="store_true", help="只核规定共存列和原文示例")
    ap.add_argument("--input", type=int, nargs="*", help="单独查询一份原外给输入，用有号编号")
    args = ap.parse_args()
    audit = Audit(joined(read_document()["global"]))
    if args.input is not None:
        return single(audit, args.input)
    audit.test(audit.prescribed, "规定列", args.detail, True)
    crosscheck(audit)
    if not args.cases:
        audit.bridges()
        candidates = audit.support_inputs()
        audit.test(candidates, "原域", args.detail)
        audit.test({row | {audit.topic} for row in candidates}, "固定患者", args.detail)
        audit.conflicts()


if __name__ == "__main__":
    main()
