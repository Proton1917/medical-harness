"""同一病程的联合查询。合并有据的同指，逐次求全表闭包，再合验事件和病日。"""
import argparse
from collections import defaultdict
from contextlib import redirect_stdout
from fractions import Fraction
from io import StringIO
from itertools import product
import json
import sys

from global_conflicts import legal
from global_ledger import require
from global_math import CONFIGS
from global_solver_trials import _audit
from unified_case import CANDIDATES, Corpus, Diagnosis, InputError, SUPPLEMENT, parse, profile, shrink, unique
from unified_classification import EXTRA, J, LATER_LOW, LATER_MID, MID, mapping
from unified_clinical_history import ANCHOR, CODES, NEVER, SINGLE, clauses
from unified_event_clock import CUTOFF, NOW, ONSET, constraints, inventory, span, verify_clock


LIMIT = ("限有号离散规则、明列诊次及对应、已知日位和日内次序。时间只加强可定位的约束，"
         "病史只加强已编码的处置事件。不作临床判断。")
KEYS = ("patient", "course", "episode")
DATA = ("observations", "history", "assumptions")
ACTIONS = {"purge": "P", "sweat": "H", "emetic": "T"}
AFTER = {"purge": 34810, "sweat": 35052, "emetic": 40071}
KINDS = {"visit", "thirst", "vomiting", *ACTIONS}
ALPHABET = ("+", "-", "0")
# 以原有术语定位对应，问项和条号不参与规则的触发。
SIGNATURES = {
    **{action: (action, "visit") for action in AFTER},
    "pulse": ("visit", "purge", "visit"),
    "symptoms": ("thirst", "vomiting", "visit"),
    "yangming": ("visit", "visit"),
    "middle": ("visit", "visit"),
    "lower": ("visit", "visit"),
    "review": ("visit",),
}
SOURCES = {
    "purge": ["SH03.20@2", "WB02B.37@1"], "sweat": ["SH05A.7@2"], "emetic": ["SH17.10@2"],
    "pulse": ["SH06A.43@2"], "symptoms": ["JG12B.73@1", "JG17A.3@1", "JG17A.3@2"],
    "yangming": ["SH08A.5@4"], "middle": ["WB02A.5@24"], "lower": ["WB02A.5@25"],
    "review": ["SH13.5@13"],
}


def fields(obj, valid, required=()):
    if type(obj) is not dict or any(x not in obj for x in required):
        raise InputError("缺字段或非对象，应有 " + "、".join(required))
    extra = obj.keys() - set(valid)
    if extra:
        raise InputError("未支持字段 " + "、".join(sorted(extra)), "unsupported")


def name(x):
    return type(x) is str and x and x.strip() == x


def scope(e):
    return tuple(e[k] for k in KEYS)


def request(data, atoms):
    fields(data, {"events", "links", "ask", "together", "readings"}, ["events"])
    events, visits = data["events"], {}
    if type(events) is not dict:
        raise InputError("events 须为以事件标识为键的对象")
    readings = parse({"readings": data.get("readings", ["joint"])}, atoms, candidate=True)["readings"]
    for v, e in events.items():
        fields(e, {*KEYS, *DATA, "time", "kind"}, [*KEYS, "time"])
        if not all(name(k) for k in (v, *scope(e), e.get("kind", "visit"))):
            raise InputError("事件、人、病程、发作和事件类型须有非空标识")
        t = e["time"]
        if type(t) is not list or len(t) != 2 or any(type(x) is not int for x in t):
            raise InputError(v + " 的 time 须为 [整数日位, 整数日内次序]")
        kind = e.get("kind", "visit")
        if kind not in KINDS:
            raise InputError("未支持的事件 " + kind, "unsupported")
        if kind == "visit":
            visits[v] = parse({k: e.get(k, []) for k in DATA}, atoms)
        elif e.keys() & set(DATA):
            raise InputError("观察只可写在诊察事件中")
    if not visits:
        raise InputError("至少需要一次诊察")

    def queries(xs):
        if type(xs) is not list:
            raise InputError("问项须为数组")
        for pair in xs:
            if (type(pair) is not list or len(pair) != 2 or not name(pair[0]) or pair[0] not in visits
                    or not ((type(pair[1]) is int and 0 < abs(pair[1]) < len(atoms))
                            or pair[1] in ("lower", "-lower"))):
                raise InputError("问项须为 [诊察标识, 有号原子编号]")
    ask, together = data.get("ask", []), data.get("together", [])
    queries(ask)
    if type(together) is not list or any(not xs for xs in together):
        raise InputError("together 须为非空问项组的数组")
    for xs in together:
        queries(xs)
    links = data.get("links", [])
    if type(links) is not list:
        raise InputError("links 须为数组")
    bindings, purges = set(), {}
    for i, link in enumerate(links):
        if type(link) is not list or not link or not all(name(x) for x in link):
            raise InputError("每项对应须为非空标识的数组")
        kind, *ids = link
        if kind not in SIGNATURES:
            raise InputError("未支持的对应 " + kind, "unsupported")
        if len(ids) != len(SIGNATURES[kind]) or any(v not in events for v in ids):
            raise InputError(f"对应 {i} 缺少事件或参数数目不符")
        key = kind, ids[-1] if kind in ("pulse", "symptoms", *AFTER) else ids[0]
        if key in bindings:
            raise InputError(f"对应 {i} 重复指定同一位置")
        bindings.add(key)
        path = [events[v] for v in ids]
        if tuple(e.get("kind", "visit") for e in path) != SIGNATURES[kind]:
            raise InputError(f"对应 {i} 的事件种类不合", "not_applicable")
        for k in KEYS:
            if len({e[k] for e in path}) != 1:
                raise InputError(f"对应 {i} 的 {k} 不同", "not_applicable")
        times = [e["time"] for e in path]
        ok = (max(times[:2]) <= times[2] if kind == "symptoms"
              else all(a < b for a, b in zip(times, times[1:])))
        if not ok:
            raise InputError(f"对应 {i} 的已知时点不合", "not_applicable")
        if kind in ("pulse", "purge") and purges.setdefault(ids[-1], ids[-2]) != ids[-2]:
            raise InputError(f"对应 {i} 把同一复诊的下法参照接到两次处置", "not_applicable")
    return visits, links, readings


def connections(events, links, low):
    """每条返回有号传递 (前诊、前件、后诊、后件)，以及两端使用的同一事件。"""
    transitions = {"yangming": (38035, J), "middle": (LATER_MID, MID), "lower": (LATER_LOW, low)}
    for kind, *ids in links:
        a, b = ids[0], ids[-1]
        if kind in AFTER:
            x = AFTER[kind]
            rules = [(None, None, b, x)]
            if kind == "purge" and events[b]["time"][0] - events[a]["time"][0] in (2, 3):
                rules.append((None, None, b, 53744))
            yield rules, {(b, ANCHOR[x][0]): a}
        elif kind == "pulse":
            # 同一原始测量的两处记载。两面均可回查，不从缺记推出明否。
            rules = [(a, s*33816, b, s*35942) for s in (1, -1)]
            rules.extend((b, s*35942, a, s*33816) for s in (1, -1))
            rules.append((None, None, b, 35215))
            yield rules, {(b, "course/下"): ids[1], (b, "下前诊"): a}
        elif kind == "symptoms":
            t, v = events[a]["time"], events[ids[1]]["time"]
            rules = [] if t == v else [(None, None, b, 44649 if t < v else 45773)]
            yield rules, {(b, "episode/thirst"): a, (b, "episode/vomiting"): ids[1]}
        elif kind == "review":
            yield [(a, -39670, b, -J)], {}
        else:
            x, y = transitions[kind]
            yield [(a, x, b, y)], {}


def interpolate(day, slot, pins):
    """日内标号只表次序。保留每个已知整数位置，缺位可按有理数插入。"""
    by_day = defaultdict(dict)
    for k, (_, rank) in pins.items():
        require(by_day[day[k]].setdefault(slot[k], rank) == rank, "已知时标不一致")

    def exact(d, r):
        values = by_day[d]
        if r in values:
            return Fraction(values[r])
        lo = max((x for x in values if x < r), default=None)
        hi = min((x for x in values if x > r), default=None)
        if lo is None or hi is None:
            p = lo if hi is None else hi
            return Fraction(r if p is None else r - p + values[p])
        return values[lo] + Fraction((r-lo)*(values[hi]-values[lo]), hi-lo)
    return {v: (d, exact(d, slot.get(v, 0))) for v, d in day.items()}


def calendar(events, facts, anchors, parts, negative):
    """整数日差、日内次序和既往事件共用同一组点。局部匿名端点不跨诊合并。"""
    points = {}
    def node(*key):
        return points.setdefault(key, len(points))
    pin = {node("event", v): e["time"] for v, e in sorted(events.items())}
    origin = node("zero")
    days, order, excluded = [], [], []
    for v, (day, _) in pin.items():
        days.extend(span(origin, v, day, day))
    ranked = sorted(pin, key=pin.get)
    for a, b in zip(ranked, ranked[1:]):
        order.extend([(a, b, 1)] if pin[a] != pin[b] else span(a, b, 0, 0))

    def ref(v, key):
        if key == NOW:
            return node("event", v)
        if (v, key) in anchors:
            return node("event", anchors[v, key])
        if key == ONSET:
            return node(ONSET, *scope(events[v]))
        if key == CUTOFF and (v, "course/下") in anchors:
            return node(CUTOFF, anchors[v, "course/下"])
        return node("local", v, key)

    # 仅已明确同病程的“未经吐下”跨发作生效。其余限本次发作。
    bans = [(v, x, NEVER[x]) for v in facts for x in sorted(facts[v] & NEVER.keys())]
    def excludes(v, code):
        for b, x, c in bans:
            n = 2 if x in (-33831, -33830) else 3
            if c == code and scope(events[v])[:n] == scope(events[b])[:n]:
                yield b, x

    actions, words = [], []
    def record(v, c, p):
        actions.append((v, c, p))
        for b, _ in excludes(v, c):
            order.append((ref(b, NOW), p, 0))
    for v, e in sorted(events.items()):
        code = ACTIONS.get(e.get("kind"))
        if code:
            record(v, code, ref(v, NOW))
    for v, m in facts.items():
        now = ref(v, NOW)
        days.append((ref(v, ONSET), now, 0))
        for x in sorted(m & parts.keys()):
            lt, bounds, equal = parts[x]
            days.extend((ref(v, a), ref(v, b), d) for a, b, d in bounds)
            order.extend((ref(v, a), ref(v, b), 1) for a, b in lt)
            for a in equal:
                same = span(now, ref(v, a), 0, 0)
                days.extend(same)
                order.extend(same)
        for x in sorted(m & negative):
            lt, bounds, _ = parts[-x]
            if lt:
                a, b = lt[0]
                order.append((ref(v, b), ref(v, a), 0))
            else:
                (a, _, lo), (_, _, minus_hi) = bounds
                excluded.append((ref(v, a), now, lo, -minus_hi))
        past, later, _ = clauses(m)
        # 有指定参照点的既往串仅有一支，把末件落到原表所指的那一次。
        single = sorted(m & SINGLE.keys())
        by_index = {i: ANCHOR[x] for i, x in enumerate(single) if x in ANCHOR}
        if 35215 in single and (v, "下前诊") in anchors:
            by_index[single.index(35215)] = ("course/下", "P")
        for i, alternatives in enumerate(past + later):
            prior = i < len(past)
            blocked = {c: [b for b, _ in excludes(v, c) if events[b]["time"] >= events[v]["time"]]
                       for c in sorted(set("".join(alternatives)))} if prior else {}
            word = next((w for w in alternatives if not any(blocked.get(c) for c in w)), None)
            if not word:
                return dict(status="incompatible", reason="history", visit=v, alternatives=alternatives,
                            exclusions=blocked, bans=bans)
            path = []
            for j, c in enumerate(word):
                k = None
                if i in by_index and j == len(word)-1:
                    k, expected = by_index[i]
                    require(len(alternatives) == 1 and c == expected, "单端事件与处置串不同")
                if (v, "下前诊") in anchors and word in ("M", "MP"):
                    k = "下前诊" if c == "M" else "course/下"
                p = ref(v, k) if k else node("step", v, i, j)
                path.append(p)
                record(v, c, p)
            if prior:
                path.append(now)
            order.extend((a, b, 1) for a, b in zip(path, path[1:]))
            words.append((v, "prior" if prior else "by_end", alternatives, word, path))

    order.extend((i, i, 0) for i in range(len(points)))
    edges = days + [(a, b, 0) for a, b, _ in order]
    graph = dict(points=list(points), days=days, order=order, actions=actions, words=words,
                 bans=bans, excluded=excluded)
    slots = verify_clock(order)
    if "cycle" in slots:
        return dict(graph, status="incompatible", reason="order", cycle=[order[i] for i in slots["cycle"]])
    # 明否某病日区间，必须在上界之后或下界之前。只对当前见证违反的项分支。
    pending, failures = [[]], []
    while pending:
        decisions = pending.pop()
        table = edges + decisions
        dates = verify_clock(table)
        if "cycle" in dates:
            failures.append(dict(decisions=decisions, cycle=[table[i] for i in dates["cycle"]]))
            continue
        t = dates["clock"]
        missed = next((e for e in excluded if e[2] <= t[e[1]]-t[e[0]] <= e[3]), None)
        if missed is None:
            break
        a, b, lo, hi = missed
        pending.extend([decisions + [(a, b, hi+1)], decisions + [(b, a, 1-lo)]])
    else:
        return dict(graph, status="incompatible", reason="day", failures=failures)
    date = dates["clock"]
    stamps = interpolate({k: d-date[origin] for k, d in date.items()}, slots["clock"], pin)
    require(all(stamps[v] == tuple(t) for v, t in pin.items())
            and all(stamps[a][0]+d <= stamps[b][0] for a, b, d in days)
            and all((stamps[a] < stamps[b] if d else stamps[a] <= stamps[b]) for a, b, d in order)
            and all(not lo <= stamps[b][0]-stamps[a][0] <= hi for a, b, lo, hi in excluded),
            "已知时点、先后或日差丢失")
    for v, code, pt in actions:
        require(all(stamps[pt] >= stamps[ref(b, NOW)] for b, _ in excludes(v, code)), "既往明否失效")
    return dict(graph, status="model", stamps=[[stamps[i][0], str(stamps[i][1])] for i in range(len(points))])


class Solver(Diagnosis):
    def __init__(self, corpus, cfg, reading):
        super().__init__(corpus, cfg, reading)
        # 两个跨诊专用位置接在本读法的词表之后。下焦仅由独立指明的跨诊对应传入。
        self.low = len(self.atoms) + 1
        self.atoms = self.atoms + list(EXTRA)
        n = CONFIGS.index(cfg)
        with redirect_stdout(StringIO()):
            _, _, indexed = inventory(self.table, n, None)
        self.parts, ordinal = constraints(self.table, n, indexed)
        self.negative = set()
        for x, (lt, bounds, equal) in self.parts.items():
            if x in ordinal and not lt and len(bounds) == 2 and not equal:
                a, lo, hi = ordinal[x]
                require(bounds == span(a, NOW, lo-1, hi-1), "日序位置已变")
                self.negative.add(-x)
            if (self.atoms[x][0] in ("before", "time") and len(lt) == 1
                    and not bounds and not equal):
                self.negative.add(-x)
        members = {x for o in self.options.values() for x, _ in o["members"]}
        require(members.isdisjoint(CODES | self.parts.keys() |
                {33816, 35942, 38035, LATER_MID, LATER_LOW, -39670}), "析取会改变病史、时间或跨诊前件")
        for j, key, xs, head in (
                (25159, "SH06A.43@2", [2503, 33721, 35215, 35942, 35943], 33957),
                (32300, "JG17A.3@2", [2503, 2971, 6434, 44649], 44648),
                (33164, "JG17A.3@1", [2503, 2971, 6434, 45773], 45772)):
            require(j in self.indices and self.laws[j][:2] == [xs, head]
                    and self.laws[j][3][key] & self.mask, ("语义编号已变", key))
        require(self.atoms[33816] == ["observed", "浮数"] and
                self.atoms[35942] == ["pulse_history", "before_purgation", "浮数"] and
                self.atoms[35215] == ["observed", "after_purgation"], "下前后脉诊位置已变")
        for action, x in AFTER.items():
            anchor, c = ANCHOR[x]
            require(ACTIONS[action] == c and self.parts[x] == ([(anchor, NOW)], [], []), "处置对应已变")
        require(self.parts[53744] == ([("course/下", NOW)], span("course/下", NOW, 2, 3), []),
                "下后二三日约束已变")

    def local(self, facts, omit, selected):
        key = (frozenset(facts), frozenset(omit), selected)
        if key not in self.cache:
            self.cache[key] = len(self.rows)
            self.rows.append(self.checked_row(facts, omit, selected))
        return self.cache[key]

    def trial_history(self, givens, extra=(), omit=(), selected=None):
        facts = {v: set() for v in self.visits}
        absent = defaultdict(set)
        for v, x in extra:
            facts[v].add(x)
        for v, x in omit:
            absent[v].update((x, -x))
        rules, pins = [], {}
        for v, x in sorted(givens):
            if v:
                facts[v].add(x)
            else:
                wires, bindings = self.bridges[x]
                rules.extend((x, *w) for w in wires)
                pins.update(bindings)
        # 新前件只来自上一轮已经核实的闭包。双向同指亦不允许无据自启。
        rounds = []
        while True:
            models, stage, additions = {}, {}, []
            rounds.append(dict(rows=stage, insertions=additions))
            for v in facts:
                i = self.local(facts[v], absent[v], selected)
                stage[v] = i
                row = self.rows[i]
                if row["status"] != "model":
                    return dict(status="incompatible", rounds=rounds, reason="local", visit=v)
                models[v] = set(row["model"])
            for i, a, x, b, y in rules:
                if (a is None or x in models[a]) and y not in models[b] and y not in facts[b]:
                    facts[b].add(y)
                    additions.append((i, a, x, b, y))
            if not additions:
                break
        require(all((a is not None and x not in models[a]) or y in models[b]
                    for _, a, x, b, y in rules), "对应遗漏")
        clock_key = (tuple((v, tuple(sorted(m & self.temporal))) for v, m in models.items()),
                     tuple(sorted(pins.items())))
        if clock_key not in self.times:
            self.times[clock_key] = len(self.clocks)
            self.clocks.append(calendar(self.events, models, pins, self.parts, self.negative))
        k = self.times[clock_key]
        record = self.clocks[k]
        result = dict(status=record["status"], rounds=rounds, clock=k)
        if "reason" in record:
            result["reason"] = record["reason"]
        return result

    def cause(self, givens, extra=()):
        """固定身份和事件表。先撤输入或对应，再逐一撤整组同来源的规则。"""
        def run(xs, rules=None):
            return self.trial_history(xs, extra, selected=rules)
        def bad(row):
            return row["status"] == "incompatible"
        small = shrink(givens, lambda xs: bad(run(xs)))
        proof = run(small)
        require(bad(proof), "退缩后反证失效")
        def drop(keys, trial):
            out = []
            for key in sorted(keys):
                model = trial(keys-{key})
                require(model["status"] == "model", "撤项后未恢复")
                out.append(dict(remove=key, result=model))
            return out
        full = dict(givens=sorted(small), proof=proof, drops=drop(small, run))
        needed = set()
        for r in proof["rounds"]:
            for i in r["rows"].values():
                row = self.rows[i]
                needed.update(row["trace"])
                needed.update(row["fired"])
                needed.update(self.options[o]["denial"] for o in row["available"])
        groups, owners, origins = self.groups
        def laws(gs):
            return frozenset(j for k in gs for j in groups[k])
        selected = shrink({min(owners[j]) for j in needed}, lambda gs: bad(run(small, laws(gs))))
        original = laws(selected)
        self.used.update(original)
        both = run(small, original)
        require(bad(both), "所取来源不能证明冲突")
        grouped = dict(proof=both, groups={k: list(groups[k]) for k in sorted(selected)},
                       origins={k: origins[k] for k in sorted(selected) if k in origins},
                       drop_input=drop(small, lambda xs: run(xs, original)),
                       drop_group=drop(selected, lambda gs: run(small, laws(gs))))
        return dict(full=full, grouped=grouped)

    def history(self, data, visits, links):
        self.used = {j for _, j, _, _ in self.info["edits"]}
        self.used_options, self.terms, self.checked = set(), set(self.background), []
        self.events, self.visits = data["events"], sorted(visits)
        self.cache, self.rows, self.times, self.clocks = {}, [], {}, []
        self.temporal = CODES | self.parts.keys() | self.negative
        self.bridges = list(connections(self.events, links, self.low))
        given = {("", i) for i in range(len(links))}
        for v in self.visits:
            case = visits[v]
            ext, extra = set(case["observations"] + case["history"]), set(case["assumptions"])
            invalid = {x for x in extra if x in self.external or -x not in self.external
                       or self.atoms[abs(x)][0] not in SUPPLEMENT}
            if ext - self.external or invalid:
                return dict(status="invalid_input", visit=v, outside_external=sorted(ext-self.external),
                            invalid_assumptions=sorted(invalid))
            facts = (ext | extra) - {self.person}
            if not legal(self.atoms, facts | self.background):
                bad = shrink(facts, lambda xs: not legal(self.atoms, xs | self.background))
                return dict(status="invalid_input", visit=v, binding_conflict=sorted(bad))
            given.update((v, x) for x in facts)
        base = self.trial_history(given)
        out = dict(self.info, status=base["status"], base=base, rows=self.rows, clocks=self.clocks,
                   time_atoms=len(self.parts), negative_time_atoms=len(self.negative),
                   history_atoms=len(CODES), lower=self.low, links=[])
        for (rules, bindings), (kind, *_) in zip(self.bridges, links):
            self.terms.update(x for _, a, _, b in rules for x in (a, b) if x is not None)
            out["links"].append(dict(rules=rules, bind=[[*k, v] for k, v in sorted(bindings.items())],
                                     sources={k: self.corpus.item(k, self.cfg) for k in SOURCES[kind]}))
        if base["status"] == "incompatible":
            out["core"] = self.cause(given)
        else:
            def resolve(xs):
                return [(v, self.low if x == "lower" else -self.low if x == "-lower" else x)
                        for v, x in xs]
            ask = resolve(data.get("ask", []))
            tests, feasible = {}, []
            for vector in product(ALPHABET, repeat=len(ask)):
                extra, omit = [], []
                for (v, q), value in zip(ask, vector):
                    if value == "0":
                        omit.append((v, q))
                    else:
                        extra.append((v, q if value == "+" else -q))
                word = "".join(vector)
                test = self.trial_history(given, extra, omit)
                tests[word] = test
                if test["status"] == "model":
                    model = test["rounds"][-1]["rows"]
                    for (v, q), value in zip(ask, vector):
                        xs = self.rows[model[v]]["model"]
                        require(value == ("+" if q in xs else "-" if -q in xs else "0"), "联合读数失真")
                    feasible.append(word)
            require(feasible, "联合试验与基础模型不一致")
            answers = []
            for i, (v, x) in enumerate(ask):
                values = [c for c in ALPHABET if any(w[i] == c for w in feasible)]
                state = {"+": "forced", "-": "forced_opposite", "0": "both_excluded"}
                status = state[values[0]] if len(values) == 1 else "insufficient"
                answers.append(dict(query=data["ask"][i], status=status, feasible=values,
                                    supplied=next((y for y in (x, -x) if (v, y) in given), None)))
            out.update(answers=answers, feasible=feasible, tests=tests, together=[])
            for xs in data.get("together", []):
                extra = resolve(xs)
                result = self.trial_history(given, extra)
                if result["status"] == "incompatible":
                    result["core"] = self.cause(given, extra)
                out["together"].append(dict(trial=xs, result=result))
        # 所有完整模型一次竖排，查原表每条律、每个真析取和每一份初值。
        if self.checked:
            _audit(dict(self.p, atoms=self.atoms), self.active, dict(bad=[], model=[r["model"] for r in self.checked],
                   inputs=[sorted(set(r["input"]) | self.background) for r in self.checked]), self.cfg)
        return self.annotate(out)


class Histories:
    def __init__(self):
        self.corpus = Corpus()
        mapping(self.corpus.g, False)
        self.solvers = {}

    def run(self, data):
        visits, links, readings = request(data, self.corpus.input_atoms(data))
        used = {abs(x) for case in visits.values() for key in DATA for x in case[key]}
        # lower 是各读法各自分配的内部标识，不能把别的词表中的同号整数当作下焦。
        for row in (data.get("ask", []), *data.get("together", [])):
            used.update(abs(x) for _, x in row if type(x) is int)
        results = {}
        for r in readings:
            error = self.corpus.key_error(r, used)
            if error:
                results[r] = error
                continue
            cfg = profile(r)
            meta = self.corpus.g["joint_witness"]["profiles"][cfg]
            if meta["overall"] != "model":
                results[r] = dict(status="no_common_model", blocked_by=meta["blocked_by"])
                continue
            if r not in self.solvers:
                self.solvers[r] = Solver(self.corpus, cfg, r)
            results[r] = self.solvers[r].history(data, visits, links)
        return dict(format="unified_history/1", limit=LIMIT, history=data, results=results)


def brief(data):
    for r, out in data["results"].items():
        if out["status"] == "model":
            data["results"][r] = dict(status="model", answers=out["answers"], feasible=out["feasible"],
                together=[dict(trial=t["trial"], status=t["result"]["status"]) for t in out["together"]])
        if out["status"] == "incompatible":
            core = out["core"]
            data["results"][r] = dict(status="incompatible", reason=out["base"]["reason"],
                givens=core["full"]["givens"], groups=core["grouped"]["groups"])
            if r in CANDIDATES:
                data["results"][r]["trials"] = {key: ref for key, ref in core["grouped"]["origins"].items()
                                                if ref.get("kind") == "trial"}
    data["format"] = "unified_history/brief"
    return data


def controls(engine):
    """先核原句，再逐项调换时点、作用域、明否和读法。样例均由同一入口处理。"""
    from unified_event_clock import sources

    refs = {k for keys in SOURCES.values() for k in keys} | {
        "SH06A.45@2", "SW31.6@1", "SW31.6@4", "SW31.6@11",
        "SH01.20@4", "JG03.17@1", "WB02B.37@2"}
    sources({"research": {"locations": engine.corpus.locations.values()}}, refs)

    def visit(day, *obs, kind="visit", pos=0):
        event = dict(patient="甲", course="一", episode="初", time=[day, pos])
        return dict(event, observations=list(obs)) if kind == "visit" else dict(event, kind=kind)
    def run(events, links=(), ask=(), together=()):
        return engine.run(dict(events=events, links=[list(x) for x in links], ask=[list(x) for x in ask],
                               together=list(together)))["results"]["joint"]

    pulse = [["pulse", "a", "p", "b"]]
    patient = dict(a=visit(0, 33816), p=visit(1, kind="purge"), b=visit(2, 33721, 35943))
    first = run(patient, pulse, [("b", 33957), ("b", 33816), ("b", 34667)])
    require(first["feasible"] == ["++-", "++0", "+--", "+-0", "+0-", "+00"]
            and not any(a["supplied"] for a in first["answers"]), "第49条前后错接")
    question = [("a", 33816), ("b", 33957)]
    partial = dict(patient, a=visit(0))
    pair = run(partial, pulse, question)
    expected = ["".join(w) for w in product(ALPHABET, repeat=2) if w[0] != "+" or w[1] == "+"]
    require(pair["feasible"] == expected and len(run(partial, ask=question)["feasible"]) == 9,
            "整组答案或撤去对应的对照失效")
    require(run(partial, pulse, [("a", 33816), ("b", 35942)])["feasible"] == ["++", "--", "00"]
            and run(partial, pulse, [("a", -33816), ("a", 33816)])["feasible"] == ["+-", "-+", "00"],
            "同一读数被分开")
    assumed = dict(partial, a=dict(visit(0), assumptions=[-33816]))
    require(run(assumed, pulse, [("b", 35942)])["feasible"] == ["-"], "明否未保留")
    for changed in [*(dict(patient["b"], **{k: "另"}) for k in KEYS),
                    visit(1), visit(0), visit(2, kind="sweat")]:
        try:
            engine.run(dict(events=dict(patient, b=changed), links=pulse, readings=["joint", *CANDIDATES]))
        except InputError as e:
            require(e.status == "not_applicable", "错位未判不适用")
        else:
            raise ValueError("错误的对应仍可启用")
    for facts in ((6434, -6434), (33957,)):
        require(run(dict(a=visit(0, *facts)))["status"] == "invalid_input", "误收观察")

    conflict = dict(patient, b=visit(2, 33721, 35943, 3289))
    comparison = engine.run(dict(events=conflict, links=pulse, ask=[["b", 33957]],
                                 readings=["original", "adopted", "joint", "strict", "indication", "candidate"]))["results"]
    require(all(comparison[r]["status"] == "incompatible" for r in CONFIGS[:3])
            and comparison["strict"]["status"] == "no_common_model"
            and comparison["indication"]["feasible"] == comparison["candidate"]["feasible"] == ["+"],
            "读法按诊次漂移")
    core = comparison["joint"]["core"]
    require(len(core["full"]["drops"]) == 5
            and {j for js in core["grouped"]["groups"].values() for j in js} == {25159, 25168, 53688},
            "第49、51条的反证或逐撤条件变化")
    transfer = [["yangming", "a", "b"]]
    start = visit(0, 34927, 34973)
    cases = dict(a=start, b=visit(2, 35965, 39671, 39672))
    review = [["review", "b"]]
    require(run(cases, transfer, [("b", J)])["feasible"] == ["+"]
            and run(cases, review, [("b", J)])["feasible"] == ["-"]
            and run(cases, transfer+review)["status"] == "incompatible", "转属和复核没有合验")
    warm = dict(a=visit(0, 52418, 3759), b=visit(1, 50185, 3759), c=visit(2))
    require(run(warm, [["middle", "a", "b"], ["lower", "b", "c"]],
                [("b", MID), ("c", "lower")])["feasible"] == ["++"], "上中下传变错位")
    def candidate(events, links=(), ask=(), together=()):
        return engine.run(dict(events=events, links=list(links), ask=list(ask),
                               together=list(together), readings=["candidate"]))["results"]["candidate"]
    rerun = candidate(warm, [["middle", "a", "b"], ["lower", "b", "c"]], [["b", MID], ["c", "lower"]])
    require(rerun["feasible"] == ["++"] and rerun["lower"] != first["lower"] and
            (rerun["time_atoms"], rerun["history_atoms"], rerun["negative_time_atoms"]) ==
            (first["time_atoms"], first["history_atoms"], first["negative_time_atoms"]),
            "候选新号遮住下焦或改变时间、病史约束")
    # 阳明温病仅能推出同诊温病和中焦。后诊溢饮不能借用前诊诊断。
    apart = dict(a=visit(0, 53140), b=visit(1, 3191))
    later = candidate(apart, ask=[["a", MID], ["b", MID]], together=[[["b", 53140]]])
    clash = later["together"][0]["result"]
    require(later["feasible"] == ["++", "+-", "+0"] and clash["status"] == "incompatible"
            and clash["core"]["full"]["givens"] == [("b", 3191)] and
            any(row.get("kind") == "trial" for row in clash["core"]["grouped"]["origins"].values()),
            "异诊诊断串用或同诊试设失去来源")
    c = engine.corpus.candidate
    for patient_key in KEYS:
        separated = dict(conflict, b=dict(conflict["b"], **{patient_key: "另"}))
        require(candidate(separated, ask=[["b", 35942]])["feasible"] == ["+", "-", "0"],
                ("异人、异病程或另次发作借得下前脉史", patient_key))
    gait, flow = (c["slots"][30960, label] for label in ("病人行走", "疟中气行"))
    test = engine.run(dict(events=dict(a=visit(0, gait), b=visit(1, flow)),
                           readings=["joint", "candidate"], ask=[["a", 34193], ["b", 34193]]))["results"]
    require(test["joint"].get("candidate_only") == sorted([gait, flow]) and
            test["candidate"]["feasible"] == ["++", "+-", "+0"] and
            candidate(apart, together=[[["b", -30960]]]).get("retired") == [30960],
            "候选受事与原词未隔离")
    # 吴鞠通梁案初四明确温热，初六只给该诊温病，不把上次诊断作为本诊观察。
    from unified_reading_cases import EPIDEMIC
    require("溫熱自汗，脈浮" in EPIDEMIC[129] and "溫病脈浮自汗" in EPIDEMIC[131],
            "温疫门梁案所据两诊有变")
    liang = dict(L129=visit(4, 49219, 3289, 35505), L131=visit(6, 48727, 3289, 35505))
    bans = engine.run(dict(events=liang, readings=list(CANDIDATES),
                           ask=[["L129", 33957], ["L131", 33957]],
                           together=[[["L129", 721], ["L131", 721]]]))["results"]
    require(bans["candidate"]["feasible"] == ["++"] and bans["scoped"]["feasible"] == ["++", "+-", "+0"]
            and all(x["together"][0]["result"]["status"] == "model" for x in bans.values()),
            "梁案两诊误用同一病名或将自汗当主动发汗")
    days = dict(a=visit(10, 5548, 5549), b=visit(11, 5548, 5553), c=visit(12, 5548, 5561))
    require(run(days, ask=[("a", 5547), ("b", 5552), ("c", 5560)])["feasible"] == ["+++"],
            "素问三日没有同解")
    gap = dict(a=visit(11, 5553), b=visit(13, 5561))
    miss = run(gap)
    require(miss["base"]["reason"] == "day" and len(miss["core"]["full"]["drops"]) == 2 and
            run(dict(gap, b=dict(gap["b"], episode="再")))["status"] == "model", "起病日或分次错误")
    day_query = run(dict(a=visit(10, 5549), b=visit(11)), ask=[("b", 5553), ("b", 5549)])
    require(day_query["feasible"] == ["+-", "+0", "0-", "00"], "病日区间及其补集错误")
    for i, j, dest in ((1, 2, 44648), (2, 1, 45772), (1, 1, None)):
        e = dict(t=visit(0, kind="thirst", pos=i), v=visit(0, kind="vomiting", pos=j),
                 a=visit(0, 2971, 6434, pos=3))
        paired = run(e, [["symptoms", "t", "v", "a"]], [("a", 44648), ("a", 45772)])
        require([a["query"][1] for a in paired["answers"] if a["status"] == "forced"] ==
                ([dest] if dest else []), "先呕与先渴混淆")

    require(run(dict(a=visit(0, 35215), b=visit(3, -33831)))["base"]["reason"] == "history" and
            run(dict(a=visit(0, -33831), b=visit(3, 35215)))["status"] == "model",
            "既往明否的时间窗丢失")
    require(run(dict(a=visit(1, -33831), p=visit(0, kind="purge")))["base"]["reason"] == "order",
            "已知下法被隐藏")
    for day, status in ((2, "incompatible"), (3, "model"), (4, "model"), (5, "incompatible")):
        require(run(dict(patient, b=visit(day, 53744)), pulse)["status"] == status, "下后二三日错位")
        result = run(dict(patient, b=visit(day, 53140, 53745, 5329, 53747)),
                     [["purge", "p", "b"]], [("b", 53744), ("b", 53743), ("b", 53749)])
        require((result["feasible"] == ["+++"]) == (status == "model") and
                (status == "model" or all(w[0] != "+" for w in result["feasible"])),
                "日距不足或超窗时仍触发第十六条")
    for action, x in AFTER.items():
        event = dict(a=visit(0, kind=action), b=visit(0, pos=1))
        require(run(event, [[action, "a", "b"]], [("b", x)])["feasible"] == ["+"],
                "同日实际处置未接至复诊")
    options = run(dict(patient, a=visit(0, 2415, 33816)), pulse,
                  [("a", 3787), ("a", 1628), ("b", 33957)], [[["a", -3787], ["a", -1628]]])
    require(options["feasible"] == ["+++", "+-+", "+0+", "-++", "0++"] and
            options["together"][0]["result"]["status"] == "incompatible", "多诊漏验析取")
    return dict(status="checked", sources=len(refs), active_laws=first["active_laws"],
                required_columns=first["required_columns"], shared=len(first["shared"]),
                fixed=len(first["fixed"]), time_atoms=first["time_atoms"], history_atoms=first["history_atoms"],
                negative_time_atoms=first["negative_time_atoms"], open_pair=expected, aligned=first["feasible"],
                misaligned=6, conflict_drops=len(core["full"]["drops"]),
                group_drops=len(core["grouped"]["drop_group"]),
                candidate=dict(active_laws=rerun["active_laws"], required_columns=rerun["required_columns"],
                               aligned=comparison["candidate"]["feasible"], separate_sites=later["feasible"]),
                scoped=dict(required_columns=bans["scoped"]["required_columns"],
                            liang_bans=bans["scoped"]["feasible"]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    cmd = parser.add_mutually_exclusive_group(required=True)
    cmd.add_argument("--history", metavar="JSON", help="多诊对象。readings 默认 joint，可加 candidate、scoped。用 - 从标准输入读取")
    cmd.add_argument("--replay", action="store_true", help="从标准输入读完整结果并逐字段重算")
    cmd.add_argument("--check", action="store_true", help="重放原句、整组答案、时轴、撤项和错位反例")
    parser.add_argument("--brief", action="store_true", help="仅列联合答案或核心障碍，省略证书")
    args = parser.parse_args()
    try:
        if args.brief and args.history is None:
            raise InputError("--brief 仅用于 --history")
        if args.check:
            out = controls(Histories())
        else:
            obj = json.loads(sys.stdin.read() if args.replay or args.history == "-" else args.history,
                             object_pairs_hook=unique)
            if args.replay:
                if type(obj) is not dict or obj.get("format") != "unified_history/1" or "history" not in obj:
                    raise InputError("请提供含完整证书的联合结果")
                fresh = Histories().run(obj["history"])
                if json.dumps(obj, sort_keys=True) != json.dumps(json.loads(json.dumps(fresh)), sort_keys=True):
                    raise InputError("证书与重算结果不符", "replay_mismatch")
                out = dict(status="replayed", results={k: v["status"] for k, v in fresh["results"].items()})
            else:
                out = Histories().run(obj)
                if args.brief:
                    out = brief(out)
    except (InputError, json.JSONDecodeError) as e:
        out = dict(status=getattr(e, "status", "invalid_input"), reason=str(e), limit=LIMIT)
    except (ValueError, OSError, KeyError, IndexError, RecursionError) as e:
        out = dict(status="undetermined", reason=str(e), limit=LIMIT)
    print(json.dumps(out, ensure_ascii=False, separators=(",", ":"), allow_nan=False))
    if out.get("status") == "undetermined":
        return 3
    if out.get("status") in ("invalid_input", "unsupported", "replay_mismatch") or (
            "history" in out and any(r["status"] == "invalid_input" for r in out["results"].values())):
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
