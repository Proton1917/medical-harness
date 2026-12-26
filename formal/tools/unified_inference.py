"""只读联合表。枚举正向三步转用，撤项时重新闭包，并回代同一套共用量和真析取。"""
import argparse
from collections import ChainMap, Counter, defaultdict
from itertools import product
from pathlib import Path

from global_closure import accepted
from global_conflicts import legal, relevant
from global_document import load
from global_ledger import require
from global_math import BOOKS
from global_named import joined
from global_solver_options import _options, _fan, search
from global_solver_trials import _audit, _solve
from global_witness import check_expanded, expand

DATA = Path(__file__).resolve().parents[2] / "data" / "medical-harness.json"
TOPIC = 2503


def origins(r):
    return {k[:2] for k,b in r[3].items() if b&4 and k[:2] in BOOKS}

def routes(laws,active):
    heads=defaultdict(list)
    needs=defaultdict(list)
    for i in active:
        b,y,k,_=laws[i]
        if k=="direct" and y and origins(laws[i]):
            heads[y].append(i)
            for x in b:
                needs[x].append(i)
    for i in active:
        b,y,k,_=laws[i]
        if k!="bridge" or len(b)!=1:
            continue
        for j in heads[b[0]]:
            for l in needs[y]:
                if origins(laws[j]).isdisjoint(origins(laws[l])):
                    yield j,i,l

class Examiner:
    """已给列不变。禁用一条规则时在原规则子表上重求见证。"""
    def __init__(self, p, active, fixed, shared, book=None):
        self.atoms = p["atoms"]
        self.laws = p["laws"]
        self.active = active
        self.fixed, self.shared = fixed, shared
        self.fan = _fan(self.laws,active)
        self.choices = _options(p,"joint",active,book)[0]
        require(all(self.laws[i][0] for i in active), "含无前件规则")
        self.adjusted = {}

    def model(self, seed, cut=None):
        """只由强制步推出冲突。选支仅用于构造可满足的完整解释。"""
        known = set()
        pending = list(seed | self.fixed | {TOPIC})
        while pending:
            a = pending.pop()
            if a in known:
                continue
            if not a or -a in known:
                return None
            known.add(a)
            for j in self.fan.get(a,()):
                body,head = self.laws[j][:2]
                if j != cut and head not in known and known.issuperset(body):
                    pending.append(head)
        fan = self.fan
        if cut is not None:
            if cut not in self.adjusted:
                body,head,role,_ = self.laws[cut]
                # 仅撤一条正向律。即使删除了某析取的触发来源，仍保留该析取本身的要求。
                require(role in ("direct","bridge") and head, ("只能撤正向律",cut))
                self.adjusted[cut] = {x:[i for i in fan[x] if i != cut] for x in body}
            fan = ChainMap(self.adjusted[cut],fan)
        model = search(self.laws,fan,self.choices,known)
        require(model is not None and model.issuperset(seed) and model.issuperset(known),
                ("缺析取见证",seed,cut))
        require({x for x in model if abs(x) in self.shared} == self.fixed, "共用量改变")
        # 没有空前件，任何触发的律至少有一项落在本列。用反向表覆盖所有可能的律。
        for a in model:
            require(a and -a not in model, ("模型冲突",a))
            for j in fan.get(a,()):
                body,head = self.laws[j][:2]
                require(head in model or not model.issuperset(body), ("回代失败",j))
        for o in self.choices.values():
            require(o["trigger"] not in model or any(a in model and b not in model
                    for a,b in o["members"]), ("析取阻断",o["source"]))
        return model

    def status(self, seed, query, cut=None):
        """双边试验。明否见证比不取目标更强，先区别未取与明否。"""
        if self.model(seed,cut) is None:
            return "矛盾"
        yes = self.model(seed|{query},cut)
        no = self.model(seed|{-query},cut)
        if yes is None:
            return "排除"
        if no is not None:
            return "两可"
        # 排除明否尚不足以证明必然。须另见一份不含任选步的正向推导。
        require(query in self.forced(seed,cut),("仅排除明否",query,cut,seed))
        return "必然"

    def forced(self, seed, cut, steps=None):
        pending = list(seed | {TOPIC})
        known = set()
        while pending:
            a = pending.pop()
            if a in known:
                continue
            known.add(a)
            for j in self.fan.get(a,()):
                body,head = self.laws[j][:2]
                if j != cut and head and head not in known and known.issuperset(body):
                    if steps is not None:
                        steps.setdefault(head,j)
                    pending.append(head)
        return known


def minimal_sets(seed, test):
    """从整组向下寻找真子组。一个假组的任意子组均假。
    若找到一个极小真组，其他极小真组至少缺它的一项。"""
    seen, found = set(), set()
    def visit(xs):
        if xs in seen:
            return
        seen.add(xs)
        if not test(xs):
            return
        minimal=xs
        for x in sorted(xs):
            if test(minimal-{x}):
                minimal=minimal-{x}
        found.add(minimal)
        for x in sorted(minimal):
            visit(xs-{x})
    visit(frozenset(seed))
    return found


def check_cases(full, locals_, detail):
    # 外给只包括观察和独立局部条件。接收项由原表读取，用于另源对照。
    # 每行依次为来源律、对应、目标律、进入本家定义前即能直读的前件、是否还须来源律。
    cases=[
        (23488,53431,28983,"JG",{5039,33496,-40564},False),
        (23488,53431,28985,"JG",{5039,33496,40565},False),
        (23488,53431,28987,"JG",{5039,33496,-40566},False),
        (28980,53432,23489,"NJ",{5039,40559},False),
        (6458,53446,17043,"LS",{10163},False),
        (569,53447,35493,"WB",{317,884,-968},False),
        (11636,53449,45989,"WB",{16383,63273,63274},False),
        (3618,53325,17012,"LS",{5561,5645},True),
        (3650,53329,33212,"JG",{5692,5695,39637,45839},True),
        (33071,53440,40127,"WB",{5874,45659,45660,45661,55570},True),
        (3663,53332,17087,"LS",{5706,5713,6937},True),
    ]
    controls=0
    for src,bridge,dst,book,seed,need in cases:
        source,term=full.laws[src][:2]
        before,after=full.laws[bridge][:2]
        other,q=full.laws[dst][:2]
        require(all(i in full.active for i in [src,bridge,dst]) and after in other and
                len(before)==1 and (before==[term] if need else before[0] in seed),
                ("路径变动",src,bridge,dst))
        require(not {after,q,term}.intersection(seed) and legal(full.atoms,seed|{TOPIC}),
                ("输入混入答案",src,seed))
        local=locals_[book]
        result=[full.status(seed,q),local.status(seed,q),full.status(seed,q,bridge),
                full.status(seed,q,src),full.status(seed,q,dst)]
        require(result==["必然","两可","两可","两可" if need else "必然","两可"],
                ("撤律",src,bridge,dst,result))
        for x in seed:
            require(full.status(seed-{x},q)=="两可",("非极小",dst,x))
            controls+=1
        # 局部条件只留在目标列，来源资料放到另一个独立列，不跨患者或诊次传递。
        left = (set(source)-{TOPIC}) if need else set(before)
        right = seed-left
        require(full.model(left) is not None and full.status(right,q)=="两可" and
                full.status(right|{after},q,bridge)=="必然" and
                local.status(right|{after},q)=="必然", ("另列或独立补给",dst))
        if detail:
            print("逐案",src,bridge,dst,book,sorted(seed),result,"独立补给",after)
    # 痉兼项强的湿归属不是“湿因”。从公式外的治法、施用、方名均不可倒推。
    for seed,q in [({16383,16384,16363,63273},63271),({317,884},967),
                   ({5039,33496},40560),({5706,5713},24064)]:
        require(full.status(seed,q)=="两可",("越界",seed,q))
    require(full.status({16383,16384,16363,63273},16382)=="必然","痉属湿依据丢失")
    require(full.status({317,884},883)=="必然","素问原预断丢失")
    require(full.status({5039,33496,40564,-40565,40566},40567)=="必然","脾旺勿补丢失")
    print("逐案",len(cases),"逐撤",controls,"四组越界检验通过")


def common(g,full):
    """规定列共同解释的逐条回代和第109条候选新律的局部对照。"""
    n = check_expanded(g,"joint")
    cols,sel,run=expand(g,"joint")
    require(len(cols)==10134 and all(36794 not in v for v in run["model"]), "旧列已有触发")
    extra = [[36794],1469,"bridge",{"trial/SH109":4}]
    alt = dict(sel,laws=sel["laws"]+[extra])
    active = list(accepted(alt["laws"],"joint"))
    _audit(alt,active,dict(run,inputs=sel["inputs"]))
    # 给新列四个前件的所有子集和腹满、按痛各三种证据状态。
    k,b=full.laws[25853][:2]
    require(b==36794 and k==[33836,34120,35115,36795], "109 分项发生变化")
    rows=[sorted(full.fixed|{TOPIC}|{x for j,x in enumerate(k) if mask>>j & 1}|
                 {x for x in (f,p) if x})
          for mask,f,p in product(range(16),(0,-1469,1469),(0,-43401,43401))]
    for test,sub in [(sel,full.active),(alt,active)]:
        plan=_solve(test,sub,rows)
        _audit(test,sub,dict(plan,inputs=rows))
        for v in plan["model"]:
            require(not v or {x for x in v if abs(x) in full.shared}==full.fixed, "新列共用量变化")
        bad={r["input"] for r in plan["bad"]}
        require(bad==(set() if test is sel else {138,139,140}), ("109冲突变动",bad))
        print("共存",len(sub),"旧列",len(cols),"旧列取值",n,
              "可增列",len(rows)-len(bad),"新列冲突",sorted(bad))


def site_control(p,full):
    """仅在反事实对照中比较未注明部位的自由投影与分别绑定，正式表保持原状。"""
    for i,key,xs,y in [(3663,"SW31.22@7",[5706,5713],5712),
                       (53332,"link/observation.SW31.22@7",[5712],6920),
                       (17087,"LS26.3@19",[6920,6937],24064),
                       (17092,"LS26.3@24",[6937,24075],24074)]:
        require(p["laws"][i][:2]==[xs,y] and p["laws"][i][3][key]&4,("部位对照",i))
    trial=dict(p,laws=p["laws"]+[[[5712],6937,"bridge",{"trial/腰痛":4}]])
    alt=Examiner(trial,list(accepted(trial["laws"],"joint")),full.fixed,full.shared)
    lumbar={5706,5713}
    neck={24075}
    mixed=lumbar|neck
    require(all(full.status(mixed,q)=="两可" for q in (24064,24074)), "原表已连通")
    require(all(alt.status(mixed,q)=="必然" for q in (24064,24074)), "未检出部位外溢")
    require(alt.status(lumbar,24064)=="必然" and alt.status(neck,24074)=="两可" and
            alt.status(neck|{6937},24074)=="必然", "分部核验失败")
    print("不可俯仰，原表两支未定，无部位投影两支均得，分部仅腰支有据")


def witness(full, locals_, path, seed):
    """按规则号输出可直接核对的正向证明及回代过的完整正反模型。"""
    src, bridge, dst = path
    q = full.laws[dst][1]
    steps = {}
    require(q in full.forced(seed,None,steps),("未得所查目标",path))
    seen=set(seed)|{TOPIC}
    def explain(a):
        if a in seen:
            return
        j=steps[a]
        for x in full.laws[j][0]:
            explain(x)
        print("证明",j,full.laws[j])
        seen.add(a)
    print("给定",sorted(seen),"公共量",sorted(full.fixed))
    explain(q)
    def show(title,tab,xs,cut=None):
        answer = tab.status(xs,q,cut)
        print(title,answer,"给证",sorted(xs),"停用",cut)
        for bit in [q,-q]:
            m=tab.model(xs|{bit},cut)
            print("试加",bit,"模型除公共量",sorted(m-tab.fixed) if m is not None else "冲突")
    show("联合",full,seed)
    for book in sorted(origins(full.laws[dst])):
        show(book,locals_[book],seed)
    for j in path:
        show("撤规则",full,seed,j)
    for x in sorted(seed):
        show("撤输入",full,seed-{x})


def scan(p, full, locals_, detail, request):
    laws = p["laws"]
    external = relevant(laws,full.active)[0]
    counts = Counter()
    targets = defaultdict(set)
    pairs = Counter()
    total = Counter()
    strict = set()
    unique = set()
    conflicts = set()
    excluded = Counter()
    found = False
    for src,bridge,dst in routes(laws,full.active):
        body,x = laws[src][:2]
        y = laws[bridge][1]
        rest,q = laws[dst][:2]
        seed = (set(body) | (set(rest)-{y}))-{TOPIC}
        receivers = origins(laws[dst])
        if not seed <= external or not legal(p["atoms"],seed|{TOPIC}):
            result = "输入不合法"
        elif {abs(x),abs(y),abs(q)} & {abs(z) for z in seed} or len({abs(x),abs(y),abs(q)})<3:
            result = "重复输入或回路"
        elif full.status(seed,q) == "矛盾":
            result = "联合冲突"
        else:
            require(full.status(seed,q)=="必然",("未实际转用",src,bridge,dst))
            control = {locals_[book].status(seed,q) for book in receivers}
            if control != {"两可"}:
                result = "本书另验" + "/".join(sorted(control))
            elif full.status(seed,q,bridge) != "两可":
                result = "去对应仍有据"
            elif full.status(seed,q,src) != "两可":
                result = "去来源仍有据"
            elif any(full.status(seed-{v},q) != "两可" for v in seed):
                result = "输入非极小"
            else:
                result = "逐撤均两可"
                pairs[tuple(sorted(origins(laws[src]))),tuple(sorted(receivers))]+=1
        if result == "联合冲突":
            cores = minimal_sets(seed,lambda xs: full.model(xs) is None)
            conflicts.update(cores)
            total["冲突组出现"]+=len(cores)
            for c in cores:
                require(all(full.model(c-{a}) is not None for a in c),("冲突非极小",c))
            if detail:
                print("冲突组",src,bridge,dst,sorted(sorted(c) for c in cores))
        if result in ("输入非极小","逐撤均两可"):
            def positive(xs):
                # 此处 seed 有模型，各子集也有模型。阴性界须回代明否。
                if q in full.forced(xs,None):
                    return True
                require(full.model(xs|{-q}) is not None, ("缺少反例",q,xs))
                return False
            cores = minimal_sets(seed,positive) if result=="输入非极小" else {frozenset(seed)}
            require(bool(cores),("漏极小组",seed))
            total["非极小输入的极小组出现" if result=="输入非极小" else "极小输入出现"]+=len(cores)
            for c in cores:
                # 删给证、删对应或删来源后的双边模型可沿输入包含向下复用。
                if result=="输入非极小":
                    require(all(full.status(c-{z},q)=="两可" for z in c),("撤项",c,q))
                if request == [src,bridge,dst]:
                    witness(full,locals_,request,c)
                    found = True
                left = set(body)&c
                right = set(rest)&c
                gate = full.status(c,q,dst)
                unique.add((c,q))
                separate = full.model(left) is not None and full.status(right,q)=="两可"
                alternative = full.status(right|{y},q,bridge)
                restored = full.status(set(c)|{y},q,bridge)
                total["保留原列独立补回仍必然"] += restored=="必然"
                total["去目标律仍必然"] += gate=="必然"
                total["分列后两可"] += separate
                total["独立补回仍必然"] += alternative=="必然"
                if gate=="两可" and separate and alternative=="必然":
                    total["完整对照通过"]+=1
                    strict.add((c,q))
                else:
                    excluded[gate,separate,alternative]+=1
                if detail:
                    print("极小",src,bridge,dst,sorted(c),q,"撤目标律",gate,
                          "分列",separate,"独立补回",alternative)
        counts[result]+=1
        targets[result].add(q)
        if detail:
            print("路径",src,bridge,dst,"给证",sorted(seed),"目标",q,result)
    require(request is None or found,("未找到满足首轮转用条件的路径",request))
    print("三步路径",sum(counts.values()),dict(counts))
    print("全核不同有号目标",len({q for c,q in strict}),"全核不同给证",len({c for c,q in strict}))
    print("各组不同有号目标",{k:len(v) for k,v in targets.items()})
    print("逐撤均两可的分书方向",dict(pairs))
    print("极小组核验",dict(total),"按输入和目标去重",len(unique),"冲突去重",len(conflicts))
    print("冲突见证",sorted(sorted(c) for c in conflicts))
    print("其他对照",dict(excluded),"全核去重",len(strict))
    require(sum(counts.values())==832 and counts["逐撤均两可"]==724 and
            len(unique)==801 and len(strict)==759 and len(conflicts)==6,
            "核对范围或极小组发生变化")


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--detail",action="store_true",help="列出每条自动拼接路径和原规则号")
    parser.add_argument("--witness",nargs=3,type=int,metavar=("来源律","对应","目标律"),
                        help="给出通过首轮转用检验的路径的极小输入、证明和正反模型")
    args=parser.parse_args()
    g = joined(load(DATA)["global"])
    p = g["program"]
    active = list(accepted(p["laws"],"joint"))
    fixed = set(g["clinical"]["profiles"]["joint"]["common"])
    shared = set(g["instantiation"]["shared_atoms"])
    require(len(active)==53382 and active==g["profiles"]["joint"]["active"] and
            len(fixed)==34 and fixed==set(g["instantiation"]["profiles"]["joint"]["shared"]["forced_or_selected"]),
            "输入版本或配置变化")
    full = Examiner(p,active,fixed,shared)
    locals_ = {b: Examiner(p,list(accepted(p["laws"],"joint",{b})),fixed,shared,b)
               for b in BOOKS}
    check_cases(full,locals_,args.detail)
    common(g,full)
    site_control(p,full)
    scan(p,full,locals_,args.detail,args.witness)


if __name__=="__main__":
    main()
