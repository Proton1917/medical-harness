"""四门热汗病史的共同分类。分门检索完整续诊，另查原两门最少分类加门时的细分代价。"""
from collections import Counter, defaultdict
from itertools import combinations, product

from unified_progression import DISPUTED, check_lean, load_cases, require, residual, segments, signature

# A、B、C 用于检验相容性传递。四个参照历史均在张、王两门。空元组为段首之前。
A = ("+.", "+.")
B = ("..", ".+", "..")
C = (".+", "..", "..")
D = ("..",)*5
G = ("+.", "..")
L = ("..",)*6
E = ("..",)*4
F = ("..", ".+")


def collect(parts, books, cases=None):
    # 一切前后缀切割先在原案段内完成。查询的门名只在解码时使用。
    tables, refs = [], defaultdict(list)
    for book in books:
        local = [row for row in parts if row[0][0] == book]
        tables.append(residual(local))
        for _, seq, where in local:
            for i in range(1, len(seq)+1):
                refs[seq[:i]].append((where[i-1], seq[i:]))
    if cases is not None:
        cuts=sorted(DISPUTED,key=lambda p:int(p[1:]))
        for mask in range(1<<len(cuts)):
            taken={x for i,x in enumerate(cuts) if mask&(1<<i)}
            tables.append(residual(segments(cases,"C",taken)))
        require(len(tables)==131,"固定三门与128套断接须分别作答")
    histories = sorted(set().union(*tables), key=lambda h:(len(h),h))

    def read(weighted):
        answers = [signature(rows, weighted) for rows in tables]
        return {h:tuple(r.get(h) for r in answers) for h in histories}

    def relation(p):
        return {(x,y) for x,y in combinations(histories,2) if conflict(p[x],p[y])}

    freq, support = read(True), read(False)
    require(relation(freq)==relation(support) and
            all((freq[x]==freq[y])==(support[x]==support[y]) for x,y in combinations(histories,2)),
            "在本表支持与频率不再给出同一划分")
    return freq, refs


def conflict(a,b):
    return any(x is not None and y is not None and x!=y for x,y in zip(a,b))


def verify(profile, code):
    require(profile.keys()==code.keys(), "未给全体已见历史编码")
    decoder = {}
    for h,row in profile.items():
        for i,answer in enumerate(row):
            if answer is not None:
                require(decoder.setdefault((i,code[h]),answer)==answer, ("同门同码不同答",h,i))
    return len(set(code.values()))


def paint(profile,anchors=()):
    code = {h:i for i,h in enumerate(anchors)}
    todo = set(profile)-code.keys()
    while todo:
        blocked = {h:{c for k,c in code.items() if conflict(profile[h],profile[k])} for h in todo}
        h = max(todo,key=lambda x:(len(blocked[x]),sum(conflict(profile[x],q) for q in profile.values()),x))
        code[h] = next(i for i in range(len(code)+1) if i not in blocked[h])
        todo.remove(h)
    return code


def training(profile):
    """只用张、王两门，先取31个两两冲突的代表，再附上逐对验证的同数编码。"""
    groups = {}
    for h,row in profile.items():
        if row[0] is not None:
            groups.setdefault(row[0],h)
    require(len(groups)==29 and profile[D][0]==profile[G][0] and profile[E][0]==profile[F][0],
            "张书的两组重复续答变化")
    anchors = [D,G,E,F]+[h for answer,h in groups.items()
                         if answer not in (profile[D][0],profile[E][0])]
    require(len(anchors)==31 and all(conflict(profile[x],profile[y]) for x,y in combinations(anchors,2)),
            "31个参照历史不能两两分开")
    code=paint(profile,anchors)
    require(verify(profile,code)==31,"原两门上界失效")
    for x in (A,B):
        require({h for h in anchors if not conflict(profile[h],profile[x])}=={D,G},
                "原两门未强制二选一")
    # 构造不同的原最优分类。选择空闲码时只查王书的可见范围。
    spare = next(i for i in range(31) if all(profile[h][1] is None for h,c in code.items() if c==i))
    old = []
    for a,b,l in product((0,1),(0,1),(1,spare)):
        candidate = {**code,A:a,B:b,L:l}
        require(verify(profile,candidate)==31,"该原两门分类不可用")
        old.append(candidate)
    return anchors, old


def check_cases(refs):
    expected = {
        A: [("Z76",()),("Z117",()),("C84",("..","+.","..",".."))],
        B: [("Z97",()),("F58",("..",".."))],
        C: [("F25",("..","..")),("C29",("..",)*5)],
    }
    for h,row in expected.items():
        require(sorted(refs[h])==sorted(row), ("分门后缀或诊次变化",h,refs[h]))


def compare(old, profile, anchors, choices, split):
    # 从既有资料对的逐对比较求差集。原31类各含一个参照，A、B仅能落入D或G所在类。
    changed = [(x,y) for x,y in combinations(old,2)
               if not conflict(old[x],old[y]) and conflict(profile[x],profile[y])]
    possible = set()
    for x,y in changed:
        if y in (A,B):
            x,y = y,x
        require(x in (A,B) and y not in (A,B), "还有不经过两段指定历史的新增冲突")
        if any(not conflict(old[y],old[z]) for z in (D,G)):
            possible.add((x,y))
    require(possible==set(product((A,B),(D,L))) and conflict(old[D],old[L]),
            "新冲突可落入的原类改变")
    require(all({h for h in anchors if not conflict(profile[h],profile[x])}=={G} for x in (A,B)),
            "新增两门后仍有其他最少分类位置")
    require(not conflict(profile[A],profile[B]) and not conflict(profile[B],profile[C])
            and conflict(profile[A],profile[C]), "未检出相容但不传递的三段病史")
    # 若每个旧类只能细分，符合条件的原组各只需一刀。剩下的新历史借未在吴氏两门占用的码。
    overlap = [h for h in old if any(profile[h][2:])]
    new = {h:v for h,v in profile.items() if h not in old}
    needed = len(set(new.values()))
    ids=dict(zip(dict.fromkeys(new.values()),range(needed)))
    assign = {h:ids[v] for h,v in new.items()} if len(overlap)+needed<=31 else paint(new)
    width_new = verify(new,assign)
    require(len(overlap)+width_new<=31, "必须重新检查新增历史的分配")
    strict = defaultdict(set)
    for h,r in old.items():
        require(profile[h][:2]==r,"旧案出现跨门改动")
        strict[r].add(profile[h])
    grown = sum(map(len,strict.values()))
    require(grown+needed==len(set(profile.values())), "新增状态分解失败")
    samples, widths = {}, set()
    for prior in choices:
        code = prior.copy()
        split_labels = {prior[x] for x,y in possible if prior[x]==prior[y]}
        for c in sorted(split_labels):
            fresh = len(set(code.values()))
            for h in (A,B):
                if prior[h]==c:
                    code[h]=fresh
        unused = sorted(set(code.values())-{code[h] for h in overlap})
        code.update((h,unused[i]) for h,i in assign.items())
        width = verify(profile,code)
        require(width==31+len(split_labels) and all(
                code[h]!=code[k] or prior[h]==prior[k] for h,k in combinations(old,2)), "细分不符")
        widths.add(width)
        samples[width]=code
    require(widths=={31,32,33}, "未给出三种细分费的实例")
    best = samples[31]
    # 张书中这段只在贾案末诊出现。可落入两个不同的已占用类别，保持最少类数。
    movable = ("+-","++")
    second = {**best,movable:best[G] if best[movable]==best[D] else best[D]}
    require(verify(profile,second)==31 and (best[movable]==best[D])!=(second[movable]==second[D]),
            "未见两个不同的最优分组")
    # B、C虽可单独合并，但31类时A和B均被迫与G合并，C与A冲突。新设一类即达到32。
    tied = {**best,B:31,C:31}
    require(verify(profile,tied)==32, "强令B、C同码的上界未达")
    result = (len(profile),len(set(profile.values())),len(changed),len(overlap),needed)
    expected = {True:(92,67,9,14,10),False:(101,73,8,13,16),None:(108,90,9,14,33)}[split]
    require(result==expected and grown==57, ("原序或去疑边界变化",result))
    print({True:"四门去疑",False:"原序对照",None:"128种断接共用"}[split],
          "已见病史、兼判可达、新增旧史冲突、吴氏见过的旧史、新史类别",result,"新史实际借码",width_new)
    print("旧史兼判可达",len(strict),"→",grown,"先筛后查",verify(profile,best),
          "原类只许细分",sorted(widths),"强令B与C同码",verify(profile,tied))
    return best


def main():
    cases=load_cases()
    check_lean(cases)
    train=list(segments(cases,"ZW",set()))
    old,_=collect(train,"ZW")
    require((len(train),len(old),len(set(old.values())))==(55,75,54), "训练两门边界变化")
    anchors,choices=training(old)
    print("张、王两门的已见历史、兼判可达、先筛后查",len(old),len(set(old.values())),len(anchors))
    for split in (True,False):
        follow=list(segments(cases,"FC",DISPUTED if split else set()))
        require({x[0] for x in train}.isdisjoint(x[0] for x in follow), "重用同一案组")
        profile,refs=collect(train+follow,"ZWFC")
        if split:
            check_cases(refs)
        compare(old,profile,anchors,choices,split)
    all_profiles,_=collect(train+list(segments(cases,"F",set())),"ZWF",cases)
    compare(old,all_profiles,anchors,choices,None)


if __name__=="__main__":
    main()
