"""在完整表上直接改变各个入口的条件。读取共同见证，另检原前件与可复核的外给见证。"""
from argparse import ArgumentParser, Namespace
from collections import Counter, defaultdict
from contextlib import redirect_stdout
from io import StringIO
from itertools import combinations, product
from math import prod
from mmap import ACCESS_READ, mmap
from global_conflicts import legal
from global_document import MARK, Sections
from global_ledger import require
from global_named import joined
from global_solver_trials import _audit
from global_witness import expand
from unified_irredundance import DATA, Table, conflict, original
from unified_layers import SupportTable, first_layer, rewrite, subsets


def archive(g):
    cols,p,m=expand(joined(g),"joint")
    _audit(p,m["active"],dict(m,inputs=p["inputs"]))
    return cols,p["inputs"],m["model"]


class Moves:
    def __init__(self,t,upper):
        self.t=t
        self.rules=set(upper)
        self.first=len(t.atoms)
        self.hidden={h for h,b in upper if h>=self.first}
        labels=self.hidden
        self.inputs={y:[] for y in labels}
        self.outlets={y:[] for y in labels}
        for h,b in sorted(upper,key=lambda e:(e[0],sorted(e[1]))):
            require(len(b&labels)<=1 and not {-x for x in b|{h}}&labels,"不应有反号标记读写")
            if h in labels:
                self.inputs[h].append(b)
            for y in b&labels:
                self.outlets[y].append((h,b-{y}))
        self.guards={y:frozenset.intersection(*(v for h,v in rs)) for y,rs in self.outlets.items()}
        self.mobile={y for y,c in self.guards.items() if c}
        self.base=SupportTable(dict(enumerate(upper)),self.first)
        require((len(upper),len(labels),len(self.mobile))==(52908,59,21),"上界形状变化")
        for y in self.mobile:
            C=self.guards[y]
            require(C.isdisjoint(labels) and all(h not in labels for h,c in self.outlets[y])
                    and all(not b&C and not b&self.mobile for b in self.inputs[y]),"不同换位相互影响")
            for b in self.inputs[y]:
                for d in subsets(C):
                    for h,r in self.outlets[y]:
                        # 若各入口都采用某个条件，可以从出口删去。未删的重复条件不另计律。
                        require(b|r==(b|d)|(r-d) and b|r==(b|d)|r,"展开不等价")
        # 可以把二者作为同一隐符号的两面。原表明文互斥的两个后件已经保证它们不共真。
        require(all((x,frozenset({y})) in upper for x,y in ((12779,71997),(16562,71999)))
                and (0,frozenset({12779,16562})) in upper and
                not self.mobile&{71997,71999},"配对缺相斥根据")
        atoms={x for y in labels for b in self.inputs[y] for x in b-labels}
        atoms.update(set().union(*self.guards.values()))
        require(not atoms.intersection(a for o in t.choices.values() for a,b in o["members"]),
                "可选后件意外成为入口的资料")
        require((sum(map(len,self.guards.values())),sum(len(self.guards[y])*len(v)
                for y,v in self.inputs.items()))==(50,141),"可移动位置改变")

    def plan(self,move,compact=True):
        """键为（标记，原入口集合）。各入口共同移入的条件从每个出口同时去掉。"""
        require(all(y in self.mobile and b in self.inputs[y] for y,b in move),"标记或入口不存在")
        rows=set(self.rules)
        for y in {q for q,b in move}:
            source=self.inputs[y]
            chosen=[frozenset(move.get((y,b),())) for b in source]
            require(all(d<=self.guards[y] for d in chosen),"越界条件")
            common=frozenset.intersection(*chosen) if compact else frozenset()
            for b in source:
                rows.remove((y,b))
            rows.update((y,b|d) for b,d in zip(source,chosen))
            for h,c in self.outlets[y]:
                rows.remove((h,c|{y}))
            rows.update((h,(c-common)|{y}) for h,c in self.outlets[y])
            require(all((b|d)|(c-common)==b|c for b,d in zip(source,chosen)
                        for h,c in self.outlets[y]),"条件移动未保留逐支前件")
        require(len(rows)==52908,"改写增加费用")
        return SupportTable(dict(enumerate(rows)),self.first)

    def marks(self,v,form=None):
        """只取最小隐扩充，原有号项不得新增或丢失。"""
        z=(self.base if form is None else form).close(v)
        require(z is not None and z-self.hidden==set(v) and not {71997,71999}<=z,
                "可见赋值或相反项不符")
        return z&self.hidden

    def grow(self,b,d,patient):
        # 两项诊断不是外给。回到原规则的实际脉色前件。若入口只读上游标记，取其中一路。
        given=set(d)
        if patient:
            given.add(2503)
        for x in b:
            if x in (5797,5807):
                j={5797:3726,5807:3731}[x]
                require(j in self.t.all and self.t.head[j]==x,"脉色原律改变")
                given.update(self.t.body[j])
            elif x in self.hidden:
                known={72030:33831,72008:49490}[x]
                require(frozenset({known}) in self.inputs[x],"前层来源有变")
                given.add(known)
            else:
                given.add(x)
        require(given<=self.t.domain and legal(self.t.atoms,given),"测试不是原外给")
        model=self.t.model(given)
        self.t.check(model,background=True,choices=True)
        return frozenset(given),frozenset(model)

    def separate(self,patient,detail):
        # 当一次只激活本标记的一条入口，其他入口的选法不可能影响该问。
        witnesses={};different=set()
        group,arms,balanced,private={},{},{},{}
        for y in sorted(self.hidden):
            C=self.guards[y]
            together={}
            for b in self.inputs[y]:
                readings={}; sampled={}
                for d in subsets(C):
                    given,v=self.grow(b,d,patient)
                    require(given not in witnesses or witnesses[given]==v,"同一外给补值不一致")
                    witnesses[given]=v
                    z=self.marks(v)
                    require([s for s in self.inputs[y] if s<=v|z]==[b] and d<=v,"未隔开入口")
                    readings[d]=v&C
                    sampled[d]=given
                    # v 已给齐本标记全部可移项时，它在所有方案均取真。
                    if C<=v:
                        different.update((y,k) for k in self.hidden-z)
                for d,x in readings.items():
                    # 证明所有合并都是有根据的。一个来自上工见肝病必知传脾，另一个是预给受诊者。
                    forced=set(d)
                    if patient and 2503 in C:
                        forced.add(2503)
                    if y==71986 and {5039,40559}<=forced:
                        forced.add(40561)
                    require(forced==x,("闭包改变条件",y,b,d,x))
                    if detail:
                        print("受诊者固定",patient,"标记",y,"原入口",sorted(b),
                              "移入",sorted(d),"外给",sorted(sampled[d]),
                              "实见条件",sorted(x))
                # 若两种闭合后的条件集不同，取不包含另一组条件的那一份自身见证就能分开。
                values=set(readings.values())
                require(all(x<=readings[x] for x in values) and
                        all(not x<=readings[z] or not z<=readings[x] for x,z in combinations(values,2)),
                        "不同取值没有分离见证")
                arms[y,b]=len(values)
                private[y,b]=len({x for d,x in readings.items() if len(d)==len(C)//2})
                together[b]=readings
            group[y]=len({tuple(r[d] for r in together.values()) for d in subsets(C)})
            balanced[y]=len({tuple(r[d] for r in together.values()) for d in subsets(C)
                             if len(d)==len(C)//2})
        require(all((y,z) in different or (z,y) in different for y,z in combinations(self.hidden,2)),
                "两个标记不能排除改名")
        totals={y:prod(arms[y,b] for b in bs) for y,bs in self.inputs.items()}
        print("固定受诊者",patient,"外给见证",len(witnesses),"已分标记对",len(self.hidden)*(len(self.hidden)-1)//2,
              "各入口选择数分布",sorted(Counter(arms.values()).items()))
        print("单个隐函数、整组同移向量、入口独立向量",sum(totals.values()),prod(group.values()),prod(totals.values()))
        print("每组取半数向下取整，各自同宽的两族，齐移时从出口去掉已移条件，分移时出口照留",
              prod(balanced.values()),prod(private.values()))
        require(prod(balanced.values())==24494400 and prod(private.values())==1700542130696478720000,
                "同宽候选数改变")
        return len(witnesses),prod(group.values()),prod(totals.values())

    def patterns(self,info,name,detail):
        """同一批真实输入逐入口合并响应向量，只数实际出现的函数限制。"""
        vectors=defaultdict(int)
        for i,(k,v) in enumerate(info):
            z=self.marks(v)
            for x in set(v)|z:
                vectors[x]|=1<<i
        def hit(b):
            out=(1<<len(info))-1
            for x in b:
                out&=vectors[x]
            return out
        outputs={}; common={}
        for y,bs in self.inputs.items():
            partial={0}
            for b in bs:
                part={hit(b|d) for d in subsets(self.guards[y])}
                partial={z|w for z,w in product(partial,part)}
            outputs[y]=partial
            common[y]={vectors[y]&hit(d) for d in subsets(self.guards[y])}
            require(common[y]<=partial,"齐移不在分支试验中")
        require(all(not ((outputs[y]&outputs[z])-{0}) for y,z in combinations(outputs,2)),
                "有非空签名与另一标记重合")
        result=prod(map(len,common.values())),prod(map(len,outputs.values()))
        print(name,"核查行",len(info),"整组同移、入口独立",*result,"可变项",
              {x:len(v) for x,v in sorted(outputs.items()) if len(v)>1})
        if detail:
            for y in sorted(outputs):
                if len(outputs[y])>1:
                    print(name,y,"原始激活编号",[k for i,(k,v) in enumerate(info) if vectors[y]>>i&1])
        return result


def run(t,upper,archived,detail=False):
    family=Moves(t,upper)
    require((len(t.all),len(t.fixed),len(t.choices))==(53382,34,111),"基线改变")
    require(40561 in t.close({5039,40559})[0],"缺上工见肝病知传脾的推导")
    for j,b,h in ((53432,{40559},33496),(23488,{5039,33496},33495),(53429,{33495},40561)):
        require(j in t.all and set(t.body[j])==b and t.head[j]==h,("肝病分支有变",j))
    for patient,expected in ((False,(801,7*2**47,343*2**132)),(True,(689,7*2**43,343*2**120))):
        require(family.separate(patient,detail)==expected,"入口种数变化")
    cols,inputs,values=archived
    require(len(cols)==len(inputs)==len(values)==10134,"规定输入数变化")
    for n,x,v in zip(cols,inputs,values):
        require(set(x)<=set(v),"给证在原见证中丢失")
        t.check(set(v),background=True,choices=True)
    require(family.patterns(list(zip(cols,values)),"规定列",detail)==(8,16),"规定列签名变化")
    unedited={};bad=[]
    for j in sorted(t.all):
        if t.origin[j][2]=="direct":
            unedited.setdefault(t.body[j],j)
    verified={}
    for b,j in unedited.items():
        require(set(b)<=t.domain and legal(t.atoms,set(b)),("原前件越外给域",j))
        v=t.close(set(b)|t.fixed)[0]
        if conflict(v) is not None:
            bad.append((j,t.reason(b)))
            continue
        model=t.realize(v)
        require(family.marks(v)==family.marks(model),"选择补入影响隐标记")
        verified[b]=model
    print("原前件",len(unedited),"无模型及所据律",bad)
    require(len(verified)==18588 and {j for j,e in bad}=={27001,46450},"原前件覆盖变化")
    require(family.patterns([(unedited[b],v) for b,v in verified.items()],"未改原前件",detail)==
            (41472,1528823808),"原前件签名变化")
    entries=family.inputs
    early={(71989,b):{38031} for b in entries[71989]}
    late={(71989,b):{38031,37001} for b in entries[71989]}
    a,b=family.plan(early),family.plan(late)
    urine=family.plan({(71989,r):{37001} for r in entries[71989]})
    width=lambda form: Counter((h,len(v)) for h,v in form.rules.values())
    require(width(a)==width(urine),"同宽两式的后件或宽度有别")
    c=family.plan(late | {(72027,r):{36475} for r in entries[72027]})
    for i in range(27038,27048):
        require(t.origin[i][3].get(f"SH08D.16@{(i-27038)//2+1}")==15 and
                t.head[i] in (38416,33966,38417,38419,38420),"〔233〕出处或结论有变")
        v=verified[t.body[i]]
        require(family.marks(v,a)==family.marks(v,b)==family.marks(v,urine) and 71989 in family.marks(v,a),"〔233〕漏支")
    require(t.origin[26991][3].get("SH08D.1@10")==15,"〔221〕支有变")
    v=verified[t.body[26991]]
    first,second=family.marks(v,a),family.marks(v,b)
    require(second==family.marks(v,urine) and first-second=={71989} and second<=first and len(second)==4
            and not {37001,38416,33966}&v,"原句外给不能区分")
    print("〔221〕26991",sorted(t.body[26991]),"甲、乙及同宽移尿式隐值",sorted(first),sorted(second),
          "甲与同宽式总前件数",sum(n*count for (h,n),count in width(a).items()))
    require(all(family.marks(x,a)==family.marks(x,b) for x in values),"规定列出现甲乙差异")
    require(not any(family.marks(x,a)&{71989} for x in values),"规定列已含甲入口")
    require(38416 not in v and (38416,frozenset({71989})) in b.rules.values(),"观察到的病机不能排除乙标记")
    require(len(width(a)) and sum(n*cnt for (h,n),cnt in width(a).items())==76953,"同宽式文字数变化")
    delta=[]
    for i,x in zip(cols,values):
        left,right=family.marks(x,b),family.marks(x,c)
        if left!=right:
            delta.append((i,sorted(left),sorted(right)))
    require([i for i,x,y in delta]==[7379,13103,13366],"规定列改动超出渴或腹痛")
    require([x for i,x,y in delta]==[[72027]]*3 and not any(y for i,x,y in delta),"规定列标记数变化")
    require({i:sorted(set(x)-t.fixed) for i,x in zip(cols,inputs) if i in (7379,13103,13366)}==
            {7379:[2503,24128],13103:[2503,2971,6434,44649],13366:[2503,2971,6434,45773]},
            "原输入被改动")
    print("原规定列乙、丙隐值有别",delta)


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("--detail",action="store_true")
    args=ap.parse_args()
    with DATA.open("rb") as f,mmap(f.fileno(),0,access=ACCESS_READ) as data:
        ix=data.find(MARK)
        require(ix>=0 and data[-3:]==b'}}\n',"统一数据分区错误")
        g=Sections(data,(),ix+len(MARK),len(data)-2)
        t=Table(g)
        saved=archive(g)
    with redirect_stdout(StringIO()):
        base=original(t,Namespace(law=None,list=False))
        upper=rewrite(t,base,first_layer(t,base))
    run(t,upper,saved,args.detail)
