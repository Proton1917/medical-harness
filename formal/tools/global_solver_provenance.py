"""按完整分支组而非引文或展开后的单支核验冲突。
非零有符号原子是输入开关。组号从 len(atoms) 起，单支沿用原规则下标，
多支按全组有序下标编号。各配置独立生成。组号不作跨版本词义标识。
grouped 每项为组号、律号、支持来源、附带条件引证，单支单引无附带条件直接回查律表。
cores 每项为选择列表、反证律号序列、按选择顺序给出的逐删模型下标。
models 只存补入项，须并回该次保留的外给输入。upper 是各结论的支持上界。
"""
from collections import Counter, defaultdict
from itertools import chain, product
import io

from global_closure import accepted
from global_conflicts import CoverIndex, minimal_keys, residual_indices, legal, propagate, relevant
from global_ledger import require
from global_math import CONFIGS
from global_replay import invoke


def grouping(program, profile, citations):
    """两处分项的展开序列相同才合并。部分相交时，交集的律可从任一组获得。
    同一完整命题的条件分项只随该命题进入引证表，不单独启用命题。
    """
    laws = program["laws"]
    mask = 1 << CONFIGS.index(profile)
    base = len(program["atoms"])
    emitted, parameters = defaultdict(set), defaultdict(set)
    active = list(accepted(laws, profile))
    for j in active:
        for source, bits in laws[j][3].items():
            if not bits & mask:
                continue
            name = source.removeprefix("options/")
            if citations.get(name, {}).get("use") == "parameter":
                parameters[j].add(name)
                continue
            if name in ("norms", "strict_order"):
                name = f"{name}/{j}"
            emitted[name].add(j)
    references = defaultdict(list)
    for key, js in emitted.items():
        references[tuple(sorted(js))].append(key)
    groups, owners, rows = {}, defaultdict(list), []
    next_key = base + len(laws)
    for js, sources in sorted(references.items()):
        if len(js) == 1:
            key = base + js[0]
        else:
            key = next_key
            next_key += 1
        groups[key] = js
        for j in js:
            owners[j].append(key)
        extra = sorted(set().union(*(parameters.get(j, ()) for j in js)))
        if len(js) > 1 or len(sources) > 1 or extra:
            rows.append([key, list(js), sorted(sources), extra])
    require(set(owners) == set(active), "分组后出现遗漏或多出的生效规则")
    return active, groups, owners, rows


def _projection(labels, base, owners):
    facts = frozenset(x for x in labels if x < base)
    paths = [owners[x-base] for x in sorted(labels) if x >= base]
    for keys in product(*paths):
        yield facts.union(keys)


def _deletions(laws,groups,keys,base):
    """同一核心的第 i 位恰好撤第 i 个开关，组有多支时同进同出。
    正向传播的初值只有保留的输入。重复出现的律只需有一个所属组未撤。
    """
    full=(1<<len(keys))-1
    live={}
    enabled={}
    for i,k in enumerate(keys):
        mask=full^(1<<i)
        if k<base:
            live[k]=mask
        else:
            for j in groups[k]:enabled[j]=enabled.get(j,0)|mask
    given=live.copy()
    rules=[(laws[j][0],laws[j][1],mask) for j,mask in enabled.items()]
    while True:
        changed=False
        for body,head,mask in rules:
            mask &= ~live.get(head,0)
            for a in body:
                if not mask:break
                mask &= live.get(a,0)
            if mask:
                require(head and not mask & live.get(-head,0),("撤项后仍冲突",head))
                live[head]=live.get(head,0)|mask
                changed=True
        if not changed:break
    # 仅将未给而得到的项补回相应见证，包括撤掉后又能推出的原输入。
    rows=[[] for _ in keys]
    for a in sorted(live):
        bits=live[a] & ~given.get(a,0)
        while bits:
            last=bits & -bits
            rows[last.bit_length()-1].append(a)
            bits-=last
    return rows


def build(program, profile, citations, conflicts, propagated=None):
    """原始逐支支持先映射到所有能使该支成立的语义组，再在新包含序中收缩。"""
    active, groups, owners, rows = grouping(program, profile, citations)
    families, external, cone = propagate(program, active) if propagated is None else propagated
    require(conflicts["external"] == sorted(external) and conflicts["cone"] == cone,
            "原冲突域和语义组冲突域不一致")
    base = len(program["atoms"])
    upper, cores, models = [], [], []
    numbers = {}
    for x, frontier in sorted(families.items()):
        candidates={}
        for labels,steps in frontier.items():
            for support in _projection(labels,base,owners):
                candidates.setdefault(support,steps)
        if x:
            upper.append([x,sorted(sorted(keys) for keys in minimal_keys(candidates))])
            continue
        for keys in sorted(minimal_keys(candidates),key=sorted):
            steps=candidates[keys]
            ordered=sorted(keys)
            refs = []
            for added in _deletions(program["laws"],groups,ordered,base):
                model=tuple(added)
                if model not in numbers:
                    numbers[model]=len(models)
                    models.append(added)
                refs.append(numbers[model])
            cores.append([ordered, list(steps), refs])
    return dict(groups=len(groups), grouped=rows, upper=upper, cores=cores, models=models,
                deletions=sum(len(c[0]) for c in cores), uncovered=0,
                scope="同一配置的外给观察与完整语义组同时可撤，逐删见证满足剩余组的每一分支。固定全表只撤输入另见 conflicts。")


def _law_ids(groups, keys):
    return set(chain.from_iterable(groups[k] for k in keys if k in groups))


def review(program, profile, citations, conflicts, cert):
    """不调用生成器。核验全体极小组、反证依赖、逐项删减赋值和支持上界。"""
    active, groups, owners, rows = grouping(program, profile, citations)
    laws, atoms = program["laws"], program["atoms"]
    external, signed, targets, cone = relevant(laws, active)
    require(cert["groups"] == len(groups) and cert["grouped"] == rows and
            cert["uncovered"] == 0 and conflicts["cone"] == cone and
            conflicts["external"] == sorted(external), "规则归组或选择范围")
    all_keys = external.union(groups)
    cores = set()
    additions=cert["models"]
    used=bytearray(len(additions))
    for model in additions:
        require(model==sorted(set(model)) and
                all(type(a) is int and 0<abs(a)<len(atoms) for a in model),"补入表编号或次序")
    for keys, steps, refs in cert["cores"]:
        root = frozenset(keys)
        require(keys == sorted(root) and root <= all_keys and root not in cores and
                len(keys) == len(refs) and legal(atoms, root & external), "冲突选择或删除数")
        cores.add(root)
        selected = _law_ids(groups, keys)
        known = set(root & external)
        conflict = False
        for j in steps:
            require(j in selected and not conflict, ("反证依赖未启用", j))
            needs, head = laws[j][:2]
            require(known.issuperset(needs), ("前件没有成立", j))
            conflict = not head
            if head:
                known.add(head)
        require(conflict or any(-a in known for a in known), "无反证")
        # 独立核验每次撤项的原赋值，不由生成器重算最小闭包。先按见证号归并列，
        # 再按原子收集其成立的撤项位置。各组各律都检查所有未撤的位置。
        complete=(1<<len(keys))-1
        masks={}
        holds={}
        for pos,(k,i) in enumerate(zip(keys,refs)):
            require(type(i) is int and 0<=i<len(additions),"模型编号")
            used[i]=1
            bit=1<<pos
            masks[i]=masks.get(i,0)|bit
            if k in external:holds[k]=complete^bit
        for i,bits in masks.items():
            for x in additions[i]:
                prev=holds.get(x,0)
                require(not (prev|holds.get(-x,0))&bits,"撤项见证重复给定或正反错误")
                holds[x]=prev|bits
        for pos,k in enumerate(keys):
            if k in external:continue
            for j in groups[k]:
                need,head=laws[j][:2]
                failed=complete & ~(holds.get(head,0)|(1<<pos))
                for x in need:
                    if not failed:break
                    failed &= holds.get(x,0)
                require(not failed,("遗漏保留的同组分支",j))
    require(cert["deletions"] == sum(map(len, cores)) and all(used),
            "撤项见证总数")
    # 固定所有组后，投影的极小输入必须与全表只撤输入所得的边界相同。
    observed={core & external for core in cores}
    fixed={frozenset(conflicts["cores"][i][0]) for i,_ in conflicts["inputs"]}
    require(set(minimal_keys(observed))==fixed,"固定全部语义组后输入投影与全表不同")
    del observed,fixed
    families = {x: [frozenset(xs) for xs in xslist] for x, xslist in cert["upper"]}
    require(len(families) == len(cert["upper"]) and set(families) == targets - {0}, "证明锥缺失")
    require(all(s <= all_keys for family in families.values() for s in family), "上界引用无效开关")
    for a in external & targets:
        require(frozenset([a]) in families[a], ("遗漏输入", a))
    checks={x:CoverIndex(set(sets)) for x,sets in families.items()}
    checks[0]=CoverIndex(cores)
    # 除去同列的重复及真超集必须保留相同覆盖。先核实已给上界确为反链，
    # 才能在比较剩余选择时跳过未与前缀相交的行。
    columns={}
    for x,items in families.items():
        require(len(checks[x].keys)==len(items) and all(items) and
                not any(map(checks[x].smaller,items)),("上界非极小",x))
        if len(items)>1:columns[x]=residual_indices(items)
    def covers_all(needs,selected,head):
        # 与生成端的逐层归并分开，逐前缀查核饱和。上界命中或输入已不合法时，
        # 后续均为超集，不能出现漏掉的极小支持。
        if not legal(atoms,selected & external) or checks[head].covered(selected):return True
        if not needs:return False
        x,*rest=needs
        items=families[x]
        choices=columns[x](selected) if x in columns else range(len(items))
        return all(covers_all(rest,selected|items[i],head) for i in choices)
    for j in cone + [None]:
        branches = ((laws[j][0], laws[j][1], [frozenset([k]) for k in owners[j]]),) if j is not None else (
            ([x, -x], 0, [frozenset()]) for x in signed)
        for needs, head, labels in branches:
            ordered=sorted(needs,key=lambda x:len(families[x]))
            for label in labels:require(covers_all(ordered,label,head),("支持未封闭",j,sorted(label)))
    del covers_all  # 释放递归闭包引用的大表，不留给下一配置。
    return len(cores), cert["deletions"]


def _restrictions(atoms, external):
    """现表明列的日数是非空整数区间。有限区间两两相交即有公共日。
    若后续引入不连续日期集合，拒绝用区间外包，另行证明该输入约束。
    """
    forms, events, clocks = {}, {}, {}
    for a in sorted(external):
        if a < 0:
            continue
        atom = atoms[a]
        if atom[0] == "formulation":
            yield [a, 1, forms.setdefault(atom[1], len(forms)), 0]
        if atom[0] == "before":
            yield [a, 2, *(events.setdefault(v, len(events)) for v in atom[1:3])]
        if atom[0] == "time" and atom[1] and isinstance(atom[1][0], (list, tuple)):
            data = dict(atom[1])
            if data.get("op") in ("day_in","day_number","day_index","course_day","day_choice"):
                if "days" in data:days=set(data["days"])
                elif "choices" in data:days=set(data["choices"])
                else:days={data["day"] if "day" in data else data["value"]}
                require(days and len(days) == max(days) - min(days) + 1, ("日期非连续区间", a))
                # 类型码 3 起，只有同一计日原点才要求区间相交。
                clock=clocks.setdefault(data.get("anchor","illness_onset"),3+len(clocks))
                yield [a, clock, min(days), max(days)]


def emit(g, names=CONFIGS, *, reviewed=False):
    """逐组输出回放数据。只有主核验入口已对同一批原表逐一 review 后传 reviewed。
    未在证明锥内的普通结论用恒真上界，Lean 始终检查全部分支、撤项与支持封闭性。
    """
    p = g["program"]
    buf = io.StringIO()

    def write(xs):
        buf.write(" ".join(map(str, xs)) + "\n")

    write([len(names)])
    for name in names:
        proof = g["conflicts"][name]
        cert = g["provenance"][name]
        if not reviewed:review(p, name, g["citations"], proof, cert)
        _, groups, _, _ = grouping(p, name, g["citations"])
        facts = set(proof["external"])
        limits = list(_restrictions(p["atoms"], facts))
        write([len(limits), len(facts), sum(map(len, groups.values())),
               len(cert["upper"]), len(cert["cores"]), len(cert["models"])])
        for row in limits:
            write(row)
        write(sorted(facts))
        sizes={x:len(ys) for x,ys in cert["upper"]}
        for key, js in groups.items():
            for j in reversed(js):
                need, head = p["laws"][j][:2]
                write([key, head, *sorted(need,key=lambda a:sizes.get(a,1))])
        for x, family in cert["upper"]:
            write([x, len(family)])
            for support in family:
                write(support)
        for delta in cert["models"]:
            write(delta)
        frequencies = Counter(k for ks, _, _ in cert["cores"] for k in ks)
        for ks, steps, refs in cert["cores"]:
            write(ks)
            write([min(ks, key=frequencies.__getitem__)])
            slots, seeds = {}, []
            n = 0
            for key in ks:
                if key in facts:
                    seeds.append(n)
                    n += 1
                else:
                    for j in groups[key]:
                        slots[j] = n
                        n += 1
            write([*seeds, *(slots[j] for j in steps)])
            write(refs)
    return buf.getvalue()


def replay(g, *, reviewed=False):
    print(invoke(["--run", "ReplayProvenance.lean"], emit(g,reviewed=reviewed), len(CONFIGS)), flush=True)


def controls():
    """甲乙同引两支，丙仅与它们共用首支，丁相反。逻辑对照不进入正式事实。"""
    from copy import deepcopy
    from global_conflicts import certificate
    from controls import reject

    # 横跨多个桶，含负项、列内公共项、前缀扣除后相同的两行与严格包含。
    terms=[frozenset({-5,10+i,30+j}) for i in range(7) for j in range(8)]
    selector=residual_indices(terms)
    for prior in (set(),{-5},{10},{10,11,12,34},{30,36},{-5,10,11,30,31}):
        first={}
        for n,row in enumerate(terms):first.setdefault(row-prior,n)
        expected=[n for row,n in first.items() if not any(other<row for other in first)]
        require(list(selector(prior))==expected,"剩余开关的包含或首项次序改变")
        require(list(minimal_keys(first))==[row for row,n in first.items() if n in expected],
                "分桶漏掉短支持")

    p = dict(atoms=[None] + [["observed", str(i)] for i in range(1, 6)], laws=[
        [[1], 3, "direct", {"甲": 15, "乙": 15, "丙": 15, "条件": 15}],
        [[2], 3, "direct", {"甲": 15, "乙": 15, "条件": 15}],
        [[4], 3, "direct", {"丙": 15}],
        [[5], -3, "direct", {"丁": 15}]])
    raw = certificate(p, list(range(4)))
    args = p, "joint", {"条件": {"use": "parameter"}}, raw
    cert = build(*args)
    require(review(*args, cert) == (4, 16) and cert["groups"] == 3, "相交分支或共用引文")
    require([set(r[2]) for r in cert["grouped"]] == [{"甲", "乙"}, {"丙"}], "共用引文拆开")
    single = deepcopy(p)
    for law in single["laws"]:
        law[3].pop("甲", None)
    kept = build(single, *args[1:])
    require(kept["cores"] == cert["cores"], "撤去一处引文误作撤整组")
    choice = deepcopy(p)
    choice["laws"].append([[3, 4], 0, "integrity", {"options/甲": 15, "options/乙": 15}])
    _, groups, _, _ = grouping(choice, "joint", args[2])
    require((0, 1, 4) in groups.values() and len(groups) == 3, "析取拒绝条件被拆成独立假设")
    for f, label in [
            (lambda c: c["grouped"][0][1].pop(), "漏掉析取分支"),
            (lambda c: c["cores"].pop(), "漏反证"),
            (lambda c: c["cores"][0][2].pop(), "漏撤项见证"),
            (lambda c: next(m for m in c["models"] if m).clear(), "剩余分支未满足"),
            (lambda c: next(v for x, v in c["upper"] if x == 3).clear(), "上界遗漏分支")]:
        bad = deepcopy(cert)
        f(bad)
        reject(lambda: review(*args, bad), label)
