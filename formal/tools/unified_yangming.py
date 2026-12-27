"""《伤寒论》〔233〕两种条件位置，复算原十支、余表与外给见证。"""
from argparse import ArgumentParser
from collections import Counter
from itertools import product
from outline import ROOT
from lookup import read_document
from global_conflicts import legal, relevant
from global_ledger import require
from global_named import joined
from global_solver_trials import _audit, _solve
from unified_layers import SupportTable

P, S, F, U, Y, D, Z = 2503,35505,34973,37001,38031,38418,71989
J, A, M, G, B = 38416,33966,38417,38419,38420
GOALS = (J,A,M,G,B)
ENTRY = "SH08D.16"
HEADS = {
    J:["actual","mechanism","病机","阳明","津液内竭",None],
    A:["forbidden","act","攻"],
    M:["advised","导法","阳明","蜜煎导",None],
    G:["permitted","导法","阳明","土瓜根",None],
    B:["permitted","导法","阳明","大猪胆汁",None],
}


def sources(g, p, active, external):
    book = (ROOT / "corpus/伤寒杂病论.txt").read_text(encoding="utf-8").splitlines()
    require(book[881]=="〔233〕陽明病，自汗出，若發汗，小便自利者，此為津液內竭，雖鞕不可攻之，當須自欲大便，宜蜜煎導而通之，若土瓜根及大豬膽汁，皆可為導。" and
            book[885:887]==["土瓜根方","已佚"] and "不可發汗，當自汗出乃解" in book[334] and
            "本自汗出，醫更重發汗" in book[812] and "若本小便日三四行，今日再行" in book[812] and
            "陽明病，心下鞕滿者，不可攻之" in book[816], "引文或篇内对照位置改变")
    expect = {P:["scope","patient"],S:["observed","自汗"],F:["observed","induced_sweating"],
              U:["observed","小便自利"],Y:["class","SH","阳明"],D:["observed","自欲大便"],
              721:["observed","perspiration"],38145:["observed","心下硬满"],**HEADS}
    for x,term in expect.items():
        require(p["atoms"][x]==term, ("原项改变",x,p["atoms"][x]))
    require({P,S,F,U,-U,Y,D,38145}<=external and not set(GOALS)&external,
            "原外给项范围改变")
    laws = p["laws"]
    ids = {i for i in active if any(k.startswith(ENTRY+"@") for k in laws[i][3])}
    require(ids==set(range(27038,27048)) and ids<=set(g["local"]["SH"]["active"]),"分书分支不全")
    for k,h in enumerate(GOALS):
        key = f"{ENTRY}@{k+1}"
        pair = [27038+2*k,27039+2*k]
        meta = g["citations"][key]
        form = g["formulae"][meta["formula"]]
        require(meta["laws"]==pair and form["strength"]==HEADS[h][0] and
                form["when"]==["and",["or","自汗","发汗"],"小便自利"]+(["自欲大便"] if k>=2 else []),
                ("原前件或语气改变",key))
        if k>=2:
            require(form["args"]["concurrent_use_required"] is False, ("不应强令兼用",key))
        if k>=3:
            require(meta["anchors"]==["SH.882.1"], ("两导法校案改变",key))
        for i,x in zip(pair,(S,F)):
            b,z,kind,refs=laws[i]
            require(set(b)=={Y,x,U}|({D} if k>=2 else set()) and z==h and
                    kind=="direct" and refs.get(key,0)&4, ("分项映射改变",key,i))
    for j,b,h in [(26843,{Y,38145},A),(53413,{S},721)]:
        require(j in active and set(laws[j][0])==b and laws[j][1]==h,("对照律改变",j))
    return ids


def fold(keys,goals):
    """入口固定阳明与两种汗证之一，决定把小便自利放在入口还是每个出口。"""
    require(keys<={Y,U},"越出共用条件")
    front = frozenset(keys)
    return {(Z,front|{x}) for x in (S,F)} | {
        (h,frozenset({Y,U,Z}-keys)|({D} if k>=2 else set())) for k,h in enumerate(goals)}


def expand(block):
    return {(h,(out-{Z})|base) for h,out in block if Z in out for m,base in block if m==Z}


def all_values(raw):
    """固定任意可见赋值，求非空的隐扩充。两侧的其他律不读标记。"""
    letters=(Y,S,F,U,D,*GOALS)
    blocks = [fold(keys,GOALS) for keys in ({Y},{Y,U})]
    def holds(rules,v):
        return all(not b<=v or h in v for h,b in rules)
    total = different = 0
    for bits in product((False,True),repeat=len(letters)):
        v={a for a,on in zip(letters,bits) if on}
        valid=holds(raw.values(),v)
        variants=[[yes for yes in (False,True) if holds(rule,v|({Z} if yes else set()))]
                  for rule in blocks]
        require(all(bool(xs)==valid for xs in variants),("存在量投影失配",v))
        if valid:
            total+=1
            different+=variants[0][0]!=variants[1][0]
    require((total,different)==(859,192),"十项投影数量改变")
    print("十项局部完整赋值1024，原表与甲乙可见模型",total,"其中最小标记不同",different)


def replay_reduced(raw, t, r):
    """由完整归约程序传入真实的 441 律余表。"""
    piece = {row for row in r if row[0]==Z or Z in row[1]}
    require(piece==fold(set(),GOALS[:-1]),"441余表中标记的完整出入改变")
    left = {j for j in raw if j in t}
    require(left==set(range(27038,27046)) and all(raw[j]==t[j] for j in left),"余表保留项改变")
    for keys in (set(),{Y},{U},{Y,U}):
        other=fold(keys,GOALS[:-1])
        require(expand(other)==set(t[j] for j in left) and len((r-piece)|other)==378,
                ("折叠改变余表",keys))
    print("原分项5、原支10，441保留",sorted(left),"共同标记",Z,"两入口四出口，另给原支",sorted(raw.keys()-left))


def test(g, detail=False):
    p = g["program"]
    active = g["profiles"]["joint"]["active"]
    fixed = set(g["instantiation"]["profiles"]["joint"]["shared"]["forced_or_selected"])
    shared = set(g["instantiation"]["shared_atoms"])
    external = relevant(p["laws"],active)[0]
    choices = [o for o in p["options"] if o["operator"]=="any" and o["mask"]&4]
    require((len(active),len(external),len(shared),len(fixed),len(choices))==(53382,20456,40,34,111),
            "原表配置改变")
    ids = sources(g,p,active,external)
    rules = {i:(p["laws"][i][1],frozenset(p["laws"][i][0])) for i in active}
    raw = {i:rules[i] for i in ids}
    all_values(raw)
    require(Z>=len(p["atoms"]),"标记与原项冲突")
    rest = {j:r for j,r in rules.items() if j not in ids}
    private = set(g["local"]["SH"]["active"])
    local = SupportTable({i:r for i,r in rules.items() if i in private},len(p["atoms"]))
    initial = SupportTable(rules,len(p["atoms"]))
    variants = []
    for keys in ({Y},{Y,U}):
        block = fold(keys,GOALS)
        require(expand(block)==set(raw.values()) and len(block)==7,"十支逆展改变")
        candidate = rest | dict(enumerate(block,max(active)+1))
        variants.append(SupportTable(candidate,len(p["atoms"])))
    # 受诊者给定，汗证两支可分别给、兼给或都不录。小便自利另验明否。
    cases = [{P}|{x for x,yes in zip((Y,S,F,D),bits) if yes}|({u} if u else set())
             for bits in product((False,True),repeat=4) for u in (None,U,-U)]
    cross = [{P,Y,S,38145},{P,Y,F,38145}]
    examples = cases + cross
    for x in examples:
        require(x<=external and legal(p["atoms"],x),("外给项不合法",x))
    rows = [x|fixed for x in examples]
    # 后续明否只问目标能否在模型内取值，不作为临床观察预填。
    tests = [sorted(v|extra) for v in rows for extra in (set(),{J},{-J})]
    solved = _solve(p,active,tests)
    _audit(p,active,dict(solved,inputs=tests))
    failed = {x["input"] for x in solved["bad"]}
    for i,model in enumerate(solved["model"]):
        if i not in failed:
            require(legal(p["atoms"],set(model)) and {x for x in model if abs(x) in shared}==fixed,
                    ("见证绑定或共同参数改变",i))
    # 专门检验更强的解释。把甲标记直接读成津液内竭，因而撤掉了原来的小便自利前提。
    stronger = dict(p,laws=p["laws"]+[[[x,Y],J,"direct",{"trial/early":4}] for x in (S,F)])
    more = list(active)+[len(p["laws"]),len(p["laws"])+1]
    rival = _solve(stronger,more,tests)
    _audit(stronger,more,dict(rival,inputs=tests))
    extra = {x["input"] for x in rival["bad"]}-failed
    require(failed<={x["input"] for x in rival["bad"]},"补律反而消除冲突")
    stat=Counter()
    for i,(x,seeds) in enumerate(zip(examples,rows)):
        closed = initial.close(seeds)
        partial = local.close(x)
        require(closed is not None and partial is not None,"预期外的原表冲突")
        got = [q.close(seeds) for q in variants]
        for q in got:
            require(q is not None and q-{Z}==closed,"重写改变了可见推导")
        entered = Y in x and bool(x&{S,F})
        full = entered and U in x
        wanted = ({J,A} if full else set()) | ({M,G,B} if full and D in x else set())
        if 38145 in x:
            wanted.add(A)
        require((Z in got[0],Z in got[1])==(entered,full) and
                set(GOALS)&closed==set(GOALS)&partial==wanted,"标记或局部结论改变")
        require((721 in closed)==(S in x), "把施汗记录自动当作汗出实见")
        require(3*i not in failed and 3*i+1 not in failed and (3*i+2 in failed)==full,
                ("目标明否与可补性不符",x))
        require((3*i+2 in extra)==(entered and not full) and 3*i not in extra and 3*i+1 not in extra,
                ("撤小便自利后的强读未能区分",x))
        modelset=set(solved["model"][3*i])
        require(set(GOALS)&modelset==wanted,"本例有额外选择触发")
        if i<len(cases):
            stat.update(dict(legal=1,hidden_diff=int(entered and not full),
                             forced=int(full),methods=int(full and D in x)))
        if detail or x in cross or x in ({P,Y,S},{P,Y,S,-U},{P,Y,S,U},{P,Y,S,U,D},{P,Y,F,U}):
            print("外给",sorted(x),"最小标记甲乙",int(entered),int(full),"五项推得",sorted(wanted),
                  "汗出",int(721 in closed),"津液内竭", "必得" if full else "两向均可补")
    require(tuple(stat[k] for k in ("legal","hidden_diff","forced","methods"))==(48,12,6,3),"分组改变")
    print("局部外给",dict(stat),"另有独立禁攻对照",len(cross),"整表见证",len(tests)-len(failed),"反证",len(failed))
    print("试将甲标记直接读成津液内竭，原本两可改为必得",sum(i<3*len(cases) for i in extra),"另有对照",sum(i>=3*len(cases) for i in extra))
    return stat


if __name__=="__main__":
    args=ArgumentParser(description=__doc__)
    args.add_argument("--detail",action="store_true")
    opts=args.parse_args()
    test(joined(read_document()["global"]),opts.detail)
