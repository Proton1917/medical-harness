"""脉名、取脉特征、规范判断的联合支撑。按固定分组求最小盒覆盖与独立核验。"""
from itertools import product, combinations
from functools import lru_cache
import unified_pulse as u


def project(pool, parts):
    return frozenset(tuple(z & group for group in parts) for z in u.index(pool))


def maximal_boxes(rel):
    # 每一维先合并同纤维的坐标。每个极大盒必同时取或同时不取等价的坐标。
    fibers = []
    for i in range(len(next(iter(rel)))):
        d = {}
        for point in rel:
            d.setdefault(point[i], set()).add(point[:i]+point[i+1:])
        groups = {}
        for x, fiber in d.items():
            groups.setdefault(frozenset(fiber), set()).add(x)
        fibers.append(list(groups.values()))
    order = sorted(range(len(fibers)), key=lambda j:len(fibers[j]))
    last = order[-1]
    def subsets(gs):
        return [set.union(*[gs[j] for j in u.index(m)]) for m in range(1,1 << len(gs))]
    domains = [subsets(fibers[i]) for i in order[:-1]]
    boxes = set()
    for choices in product(*domains):
        sides = dict(zip(order,choices))
        sides[last] = set()
        for group in fibers[last]:
            candidate = dict(sides)
            candidate[last] = group
            if all(pt in rel for pt in product(*(candidate[i] for i in range(len(fibers))))):
                sides[last].update(group)
        if sides[last]:
            boxes.add(frozenset(product(*(sides[i] for i in range(len(fibers))))))
    return sorted((b for b in boxes if not any(b < t for t in boxes)),
                  key=lambda b:(-len(b),sorted(b)))


def solve(rel):
    boxes = maximal_boxes(rel)
    choices = {pt: tuple(j for j,b in enumerate(boxes) if pt in b) for pt in rel}
    @lru_cache(None)
    def cover(missing):
        if not missing:
            return ()
        point = min(missing,key=lambda x:(len(choices[x]),x))
        return min(((j,*cover(missing - boxes[j])) for j in choices[point]),key=len)
    selected = [boxes[j] for j in cover(rel)]
    # 下界另找一组两两不能同盒的点。若找不到则只用上述完整分枝。
    def pack(available, remaining):
        if not remaining:
            return ()
        if len(available) < remaining:
            return None
        for point in sorted(available,key=lambda x:(len(choices[x]),x)):
            available = available - {point}
            tail = pack(available.difference(*(boxes[j] for j in choices[point])), remaining-1)
            if tail is not None:
                return (point,*tail)
        return None
    return selected, pack(rel,len(selected))


def certify(rel):
    cover, separated = solve(rel)
    # 复核每个盒恰等于各处可见值的全积。下界不调用极大盒枚举。
    u.check(frozenset().union(*cover) == rel, "覆盖不全")
    for box in cover:
        u.check(frozenset(product(*map(set, zip(*box)))) == box, "局部变换偷看了别处")
    u.check(separated is not None and len(set(separated)) == len(cover) and
            set(separated) <= rel, "缺同数下界")
    for x,y in combinations(separated, 2):
        u.check(any(t not in rel for t in product(*zip(x,y))), ("可以同盒", x,y))
    return cover,separated


def measure(cells, show=False):
    rel = project(cells, (7,56,1984))
    hidden = project(cells, (7,56,1792))
    cover, separated = certify(rel)
    small = certify(hidden)
    # 切割仅限于合并其中两处，合并后二元组可由一个局部关系整组产生。
    costs = [len(certify(frozenset((p[j],p[:j]+p[j+1:]) for p in rel))[0]) for j in range(3)]
    if show:
        print("完整输出的盒，各维均按十一列型原位掩码")
        for box in cover:
            print([sorted(set(row)) for row in zip(*box)])
        print("两两不能同盒的下界", separated)
    return len(cover), len(small[0]), costs


def trial(pool, req, sb, sc):
    if sb:
        pool &= ~(u.B & ~(u.F & u.N))
    if sc:
        pool &= ~(u.C & ~(u.F & u.T))
    if sb == 2:
        pool &= u.H[3]
    if sc == 2:
        pool &= u.H[4]
    u.check(all(pool & r for r in req), ("规定列无见证",sb,sc))
    return pool


def main():
    import unified_pulse_joint as joint
    g = joint.joined(joint.load(joint.DATA)["global"])
    active = g["profiles"]["joint"]["active"]
    fixed = set(g["joint_witness"]["profiles"]["joint"]["common_model"]["common"])
    shared = set(g["instantiation"]["shared_atoms"])
    required = joint.expand(g, "joint")
    u.check((len(active),len(fixed),len(shared),len(required[0])) == (53382,34,40,10134), "表有变")
    pools = {}
    for case in (("A","FN"),("A","B"),("K","FN")):
        for raw in (True,False):
            roles = joint.projection(g, case, raw, active, required, fixed, shared)
            joint.exact_phase_masks(case, raw, roles)
            pools[case,raw] = roles
    for raw in (True,False):
        roles = pools[("A","FN"),raw]
        req = u.background(u.PRIOR["open"][0])[1]
        needs = [*req.values(),roles["after"],roles["chi"] & u.C,roles["dry"],
                 *(r for n,r in roles.items() if n.isdigit())]
        for sb,sc in product(range(3),repeat=2):
            cells = trial(roles["ordinary"], needs, sb, sc)
            cost1, cost2, cut = measure(cells, show=(sb,sc,raw) == (0,2,False))
            u.check(cost1 == 4 * (1 + bool(sc)) and cost2 == (2 + bool(sb)) * (1 + bool(sc)),
                    ("未达到理论最优",sb,sc,raw))
            print("原表" if raw else "试读", sb,sc,u.count(cells),cost1,cost2,cut)
        # 同位浮紧两特征且尺中迟，不给合名。正向分解仍有许可真例，H5 迫使禁令。
        first = trial(roles["ordinary"],needs,1,1) & roles["chi"] & u.F & u.T
        full = first & u.H[4]
        u.check(first & u.P and full and full & ~u.X == 0, "第50条合名对照")
        print("浮且紧，另尺中迟", u.count(first),u.count(first & u.P),u.count(full),u.count(full & u.P))
    for name, (case,_,_) in u.PRIOR.items():
        pool, req = u.background(case)
        for raw in (True,False):
            roles = pools[case[:2],raw]
            cells = pool & roles["ordinary"]
            needs = [*req.values(),*(r for n,r in roles.items() if n.isdigit())]
            print(name, "原表" if raw else "试读",
                  measure(cells) if all(cells & r for r in needs) else "整组无模型")


if __name__ == "__main__":
    main()
