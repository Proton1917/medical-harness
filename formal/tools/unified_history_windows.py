"""用七分书跨诊入口核对同一笔下法的续诊答案，并与一份独立医案对照。"""
from collections import Counter
from itertools import combinations, product
from outline import FORMAL
from global_ledger import require
from unified_cases import load_cases
from unified_history import Histories, InputError


J = 38031
BAN = 33957
BEFORE = 33816
HEAVY, PALPITATION = 33721, 35943
TRIAD = [38037, 38038, 6933]
LATER = [53140, 53745, 5329, 53747]
ANSWERS = (53743, 53749)
ALL = {"".join(w) for w in product("+-0", repeat=2)}


def visit(day, slot, *facts, person="设例", kind="visit"):
    e = dict(patient=person, course="同一病程", episode="本次", time=[day, slot])
    if kind == "visit":
        e["observations"] = list(facts)
    else:
        e["kind"] = kind
    return e


def scenario(lag, days):
    # 日期从末诊算起。前诊位置只须严格早于下法。
    events = dict(a=visit(-max(6, lag+1), 0, BEFORE), p=visit(-lag, 1, kind="purge"),
                  b=visit(0, 2, HEAVY, PALPITATION, *TRIAD))
    links = [["pulse", "a", "p", "b"]]
    ask = []
    for i, day in enumerate(days):
        k = "c" + str(i)
        events[k] = visit(day, 3+i, *LATER)
        links.append(["purge", "p", k])
        ask.extend([k, q] for q in ANSWERS)
    return dict(events=events, links=links, ask=ask or [["b", J], ["b", BAN]])


def record(out, visit_id, vector=None):
    result = out["base"] if vector is None else out["tests"][vector]
    i = result["rounds"][-1]["rows"][visit_id]
    return out["rows"][i]


def powerset(items):
    return [frozenset(u) for i in range(len(items)+1) for u in combinations(items, i)]


def minimal(items):
    return frozenset(x for x in items if not any(y < x for y in items))


def window(lag, first=0):
    return frozenset(n-lag for n in (2, 3) if n-lag >= first)


def quotient(first):
    times = powerset(range(first, 4))
    possible = powerset(range(5))[1:]
    def code(s):
        return minimal([window(r, first) for r in s])
    states = {code(s) for s in possible}
    def test(state, z):
        return any(not z & f for f in state)
    def read(state, menu):
        return tuple(test(state, z) for z in menu)
    def size(menu):
        return len({read(q, menu) for q in states})
    # 同一分支要承担全部问题。每次只看一天，会错过日期选择的相关性。
    for s in possible:
        for z in times:
            actual = any(all(r+d not in (2, 3) for d in z) for r in s)
            require(actual == test(code(s), z), ("候选区间丢失", s, z))
        for d in range(first, 5):
            for both in (True, False):
                keep = {min(4, r+d) for r in s if both or r+d not in (2, 3)}
                shifted = minimal([frozenset(i-d for i in f if i-d >= first)
                                   for f in code(s) if both or d not in f])
                require(shifted == code(keep), ("更新改变联合答案", s, d, both))
    require(size(times) == len(states), "有不同表示却无法区分")
    pair_cost = Counter(next(len(z) for z in times if test(a,z) != test(b,z))
                        for a,b in combinations(states,2))
    singles = size([z for z in times if len(z) <= 1])
    print("首个可问日差", first, "日距已知", len({window(i,first) for i in range(5)}),
          "日期不定，逐诊及联合类别", singles, len(states), "异类最短见证", dict(sorted(pair_cost.items())))
    return singles, len(states), pair_cost


def source_check():
    corpus = FORMAL.parent / "corpus"
    sh = (corpus / "伤寒杂病论.txt").read_text().splitlines()
    wb = (corpus / "温病条辨.txt").read_text().splitlines()
    require("若下之，身重心悸者，不可發汗" in sh[334] and
            "不更衣，內實，大便難者，此名陽明也。" in sh[768] and
            "陽明溫病，下後二、三日，下證復現，脈下甚沉，或沉而無力，止可與增液，不可與承氣。" in wb[514],
            "原条位置改变")
    name, visits = load_cases()["W16"]
    require(name == "吳" and [(v.ref, v.signs) for v in visits] ==
            [("W149", "+-"), ("W153", "+-"), ("W154", "-+")] and
            visits[0].quotes == ("壯熱無汗",) and
            visits[1].quotes == ("下後結胸之硬滿已消", "壯熱無汗") and
            visits[2].quotes == ("戰而得汗，脈靜身涼",), "王书段号或原文有变")


def replay(engine, reading):
    def run(data):
        out = engine.run(dict(data, readings=[reading]))["results"][reading]
        require(out["status"] == "model", (data, out.get("status"), out.get("outside_external")))
        return out
    def answers(data):
        return set(run(data)["feasible"])
    initial = []
    for lag in range(5):
        prefix = scenario(lag, [])
        now = run(prefix)
        v = record(now,"b")
        require(now["feasible"] == ["++"] and {25159, 26781, 53293} <= set(v["fired"])
                and {2503, HEAVY, PALPITATION, 35215, 35942} <= set(v["model"]),
                ("末诊禁汗或阳明缺前提", lag))
        initial.append(frozenset(v["model"]))
    require(len(set(initial)) == 1, "末诊选定的有号赋值不同")
    for lag in (0,1):
        data = scenario(lag,[])
        data["ask"] = [["b",x] for x in (J,53140,32218)]
        labels = answers(data)
        require(labels == {"+" + w for w in ALL}, ("三系末诊分类改变", lag, labels))
    # 正常、单撤资料和错位对照都走 Histories.run，由原求解器回代每诊模型。
    for v, x in [("a",BEFORE), ("b",HEAVY), ("b",PALPITATION), ("b",None)]:
        data = scenario(1,[])
        if x is None:
            data["links"].clear()
        else:
            data["events"][v]["observations"].remove(x)
        require(answers(data) == {"++","+-","+0"}, ("第49条撤项",v,x))
    for key in ("patient","course","episode"):
        data = scenario(1,[1])
        data["events"]["c0"][key] = "另"
        try:
            run(data)
        except InputError as e:
            require(e.status == "not_applicable", key)
        else:
            raise ValueError("跨人或跨病程误接")
    table = engine.solvers[reading]
    # 单诊有号见证中的时间和处置只允许下列位置。其余本地事实不会给续接加边。
    def timing(row):
        return set(row["model"]) & table.temporal
    print(reading, "末诊阳明与禁汗仅++，分类联合9组，历日位变化时同一见证",
          sorted(initial[0] - set(now["fixed"])), flush=True)
    for lag, day in product(range(5), repeat=2):
        data = scenario(lag, [day])
        out = run(data)
        hit = day in window(lag)
        require(set(out["feasible"]) == ({"++"} if hit else ALL), (lag, day, out["feasible"]))
        for word in out["feasible"]:
            c = record(out,"c0",word)
            require(({38832,38835} <= set(c["fired"])) == hit, "增液、承气触发位置不符")
            require(timing(record(out,"a",word)) == set()
                    and timing(record(out,"b",word)) == {35942,35215}
                    and timing(c) == ({34810,53744} if hit else {34810}),
                    ("存在其他时序约束",timing(record(out,"a",word)),timing(record(out,"b",word)),timing(c)))
    for drop in [*LATER,None]:
        data = scenario(1,[1])
        if drop is None:
            data["links"].pop()
        else:
            data["events"]["c0"]["observations"].remove(drop)
        require(answers(data)==ALL, ("吴氏复诊撤项",drop))
    # 同两次下法、同一后诊。只换被指明的那次，不能自动挑有利的一次。
    for which in ("p", "q"):
        data = scenario(0,[1])
        data["events"]["q"] = visit(-1,1,kind="purge")
        data["links"][-1][1] = which
        require(answers(data)==(ALL if which=="p" else {"++"}), ("回指错误",which))
    by_lag = {r: answers(scenario(r,[1,2])) for r in (0,2,4)}
    uncertain = by_lag[0] | by_lag[2]
    require(uncertain == {"++"+w for w in ALL} | {w+"++" for w in ALL}
            and by_lag[4] == {w+x for w,x in product(ALL,repeat=2)}, "两诊选择了不同日期")
    print(reading, "25个日期组合、逐撤和错位通过，两诊合问",len(uncertain),len(by_lag[4]),flush=True)

    # 只给王案原诊肯否。试加的“从未下”仅问模型是否容许，绝非医家实录。
    for same_day in (True,False):
        for keep in (False,True):
            dates = [0,0,0] if same_day else [0,1,2]
            w = {k:visit(d,i,*obs,person="王书吴案")
                 for i,(k,d,obs) in enumerate(zip(("W149","W153","W154"),dates,
                    ([34563,-721],[34563,-721]+([35215] if keep else []),[721])))}
            out = run(dict(events=w,ask=[["W154",-33831]]))
            require(set(out["feasible"]) == ({"-","0"} if keep else {"+","-","0"}), "下后史被抹去")
            require(not out["answers"][0]["supplied"], "实际未提供试问项")
    print(reading, "王书吴案，末诊试问同程从未下，遮下后为+、−、0，恢复为−、0。")


if __name__ == "__main__":
    source_check()
    require(quotient(0)==(7,12,{1:51,2:15}) and quotient(1)==(5,6,{1:14,2:1}), "日期续答类数改变")
    engine = Histories()
    for reading in ("joint","candidate","scoped"):
        replay(engine,reading)
        engine.solvers.clear()
