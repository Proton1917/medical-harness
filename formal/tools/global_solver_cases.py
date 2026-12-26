"""多个分类判断在同一固定输入上的共同延拓。保留全部有据联合规则和共享量。
每套判断的投影由必需项组成。未提及的判断仍可补全，不要求任选的模型完全相等。
"""
from collections import Counter, defaultdict
from copy import deepcopy
from itertools import product

from global_books.wb_classes import _forward
from global_closure import accepted, consequences
from global_conflicts import legal
from global_ledger import require
from global_math import freeze
from global_program import TOPIC, ordered_codes, sign
from global_solver_trials import _audit, _solve
from global_replay import emit, invoke

ATTACK=("SH08C.1@6","WB02H.51@2")
PROOFS=["MedicalHarness.Global.Solver.Agreement."+x for x in (
    "joint_iff","preserve","necessary_outputs","separate","obstruction","not_converse",
    "fixed_conflict","deletion_minimal","alignment_iff","release_one")]


def _ordered(xs):
    return list(ordered_codes(xs))


class Study:
    def __init__(self,g):
        self.g=g
        self.p=p=g["program"]
        self.a=g["profiles"]["joint"]["active"]
        require(self.a==list(accepted(p["laws"],"joint")), "生效配置改变")
        self.laws=p["laws"]
        self.symbols={freeze(x):i for i,x in enumerate(p["atoms"]) if i}
        self.active=set(self.a)
        self.public=g["instantiation"]["profiles"]["joint"]["shared"]
        require(self.public["extension"],"共同量未能统一")
        self.fixed=set(self.public["forced_or_selected"])
        self.requirements={}
        self.cases=[]
        self.classes=g["classifications"]

    def laws_of(self,key):
        js=[j for j in self.g["citations"][key].get("laws",()) if j in self.active
            and self.laws[j][3].get(key,0)&4 and self.laws[j][2] in ("direct","existence","record")]
        require(js,("归属或处置没有对应的生效主律",key))
        return js

    def head(self,key):
        ys={self.laws[j][1] for j in self.laws_of(key)}
        require(len(ys)==1,("同一输出未唯一确定",key))
        return ys.pop()

    def literal(self,word,yes):
        a,b=sign(word,yes)
        return self.symbols[a]*(1 if b else -1)

    def probe(self,inputs):
        values=ordered_codes(self.fixed.union(inputs))
        return self.requirements.setdefault(values,len(self.requirements))

    def split(self,inputs):
        # 区分病者观测与某体系适用的假设。主体为普通病者时，各方案使用同一主体。
        facts={i for i in inputs if self.p["atoms"][abs(i)][0] in ("observed","before","time","exam")
               or freeze(self.p["atoms"][abs(i)])==TOPIC}
        return facts,set(inputs)-facts

    def registry(self):
        catalog={}
        for row in self.classes["sh"]["rules"]:
            if row["phase"]!="current":continue
            key=row["item"]
            js=self.laws_of(key)
            require(len(js)==1 and row["positive"]==(self.head(key)>0),key)
            body=self.laws[js[0]][0]
            require({self.literal(x,True) for x in row["conditions"]}<=set(body),key)
            catalog[key]=dict(system="sh",label=row["category"],required=[key],body=list(body),
                              proposed=[],sources=[key],time="current")
        for label,row in sorted(self.classes["nj"]["profiles"].items(),key=lambda pair:pair[1]["id"]):
            key=row["id"]
            targets=[key]+[r["id"] for r in row["adopted"]]
            js=self.laws_of(key)
            require(len(js)==1,key)
            body=self.laws[js[0]][0]
            require(all(any(set(self.laws[j][0])<=set(body) for j in self.laws_of(x))
                        for x in targets),("五十八难方向或读法错误",key))
            catalog[key]=dict(system="nj",label=label,required=targets,body=list(body),
                              proposed=[],sources=targets,time="current")
        rules=self.classes["wb"]["rules"]
        seen=set()
        for r in rules:
            if not r["positive"] or r["scope"]!="current":continue
            signature=tuple(r["present"]),tuple(r["absent"])
            if signature in seen:continue
            seen.add(signature)
            key=r["source"]
            # 只取完整命中本支的律，不能将两个脉候分支的条件拼成一个。
            terms={self.literal(x,True) for x in r["present"][1:]}
            possible_bodies={a for j in self.laws_of(key) for a in self.laws[j][0]}
            for x in r["absent"]:
                label = self.symbols.get(("class","WB",x))
                terms.add(-label if label and -label in possible_bodies else self.literal(x,False))
            candidates=[j for j in self.laws_of(key) if terms<=set(self.laws[j][0])]
            require(len(candidates)==1,("三焦判据与表中具体分支不符",key))
            body=self.laws[candidates[0]][0]
            trace=_forward(rules,r["present"],r["absent"])
            needed=list(trace)
            # 命名后所述病初位置只作带阶段的输出。注文中的否定也必须保留。
            # 仅当分书判据完整命中才提出该投影，不能回填为现时观测或补造过去的病例。
            projected=[k for k in needed if not any(set(self.laws[j][0])<=set(body)
                       for j in self.laws_of(k))]
            name=key+"."+str(1+sum(k.startswith(key+".") for k in catalog))
            catalog[name]=dict(system="wb",label=r["value"],required=needed,body=list(body),
                               proposed=projected,sources=needed,time="current",trace=trace)
        return catalog

    def add(self,kind,facts,views,**meta):
        require(legal(self.p["atoms"],facts),("输入本身冲突",views))
        row=dict(kind=kind,clinical=_ordered(facts),views=views,base=self.probe(facts),**meta)
        for view in views:
            view["seed"]=self.probe(facts.union(view["scope"],view["submitted"]))
        self.cases.append(row)

    def coexisting(self,catalog):
        choices=[[k for k,r in catalog.items() if r["system"]==system] for system in ("sh","wb","nj")]
        require(all(choices),"遗漏分书方案")
        for keys in product(*choices):
            clinical=set()
            views=[]
            for key in keys:
                rule=catalog[key]
                facts,scope=self.split(rule["body"])
                clinical.update(facts)
                required=[self.head(k) for k in rule["required"]]
                submitted=[self.head(k) for k in rule["proposed"]]
                views.append(dict(key=key,system=rule["system"],scope=_ordered(scope),
                                  submitted=_ordered(submitted),expected=_ordered(required)))
            self.add("classification",clinical,views)
            if keys[0]=="SH09.4@1" and "WB02A.3@2" in catalog[keys[1]]["required"]:
                # 只在此试验中把第265条所称伤寒也读成吴氏发汗条的伤寒。
                transferred=deepcopy(views)
                refs=self.laws_of("WB01D.17@2")
                require(len(refs)==1,"伤寒同名试验的来源不唯一")
                switch=self.laws[refs[0]][0]
                require(len(switch)==1,"伤寒同名转用不得携入其他条件")
                transferred.append(dict(key="WB01D.17@2",system="assumption",scope=list(switch),
                                        submitted=[],expected=[self.head("WB01D.17@2")]))
                self.add("aligned",clinical,transferred,previous=len(self.cases)-1,
                         transfer=dict(source="SH09.4@1",target="WB01D.17@2",label=switch[0]))

    def organ_cases(self,catalog):
        # 仅使用主表中已经明确接入的假令判断，不把设例加入一般前件。
        reference=["SH08A.5@5",next(k for k,r in catalog.items() if "WB02A.27@2" in r["required"])]
        require(len(self.classes["nj"]["classes"])==5,"十六难五脏脉例未齐")
        for record in self.classes["nj"]["classes"]:
            positive=record["positive"]
            label=self.symbols["class","NJ16",record["label"]]
            yes=[j for j in self.a if self.laws[j][1]==label and self.laws[j][2]=="bridge"]
            neg=self.laws_of(record["negative"])
            require(len(yes)==len(neg)==1,("设例未唯一指向所得脉",positive))
            for on,law in ((True,yes[0]),(False,neg[0])):
                key=positive if on else record["negative"]
                clinical=set()
                views=[]
                for k in reference:
                    spec=catalog[k]
                    facts,scope=self.split(spec["body"])
                    clinical.update(facts)
                    views.append(dict(key=k,system=spec["system"],scope=_ordered(scope),
                                      submitted=[],expected=_ordered(self.head(x) for x in spec["required"])))
                signs,context=self.split(self.laws[law][0])
                clinical.update(signs)
                pressure=next(s["site"] for s in record["signs"] if s["site"])
                press=self.symbols["exam","pressure",pressure,"按之牢若痛"]
                require((press if on else -press) in signs,key)
                views.append(dict(key=key,system="nj",scope=_ordered(context),submitted=[],
                                  expected=[label if on else -label]))
                self.add("pulse",clinical,views,present=on,site=pressure,
                         removed=self.probe(clinical.union(context)-{press,-press}))

    def attack(self):
        """从已验的固定全表极小输入中取两条主律实际共同出现的反证。"""
        prior=self.g["conflicts"]["joint"]
        sh,wb=(set(self.laws_of(k)) for k in ATTACK)
        heads=[self.head(k) for k in ATTACK]
        require(all(self.p["atoms"][h][0]==mode for h,mode in zip(heads,("permitted","forbidden")))
                and tuple(self.p["atoms"][heads[0]][1:])==tuple(self.p["atoms"][heads[1]][1:])
                ==("act","攻里"),"两方治法或语气未对应")
        for i,_ in prior["inputs"]:
            given,steps=prior["cores"][i]
            if not sh.intersection(steps) or not wb.intersection(steps):continue
            denial=self.laws[steps[-1]]
            require(denial[1]==0 and set(denial[0])==set(heads) and "norms" in denial[3],
                    ("反证并非攻里",i))
            # 一项归类若已由完整观察推得，不能把它当作可自由撤掉的外给标签。
            # 淋家、疮家、衄家只沿原有桥接取得普通病者的资格，不改写成阳明。
            sh_used=next(j for j in steps if j in sh)
            wb_used=next(j for j in steps if j in wb)
            wet=set(given).intersection(self.split(self.laws[wb_used][0])[1])
            yang=set(given).intersection(self.split(self.laws[sh_used][0])[1])
            facts=set(given)-wet-yang
            require(len(wet)==1 and len(yang)<=1 and not wet&yang,("适用条件未拆清",i))
            views=[dict(key=key,system=system,scope=_ordered(scope),submitted=[],expected=[h])
                   for key,system,scope,h in zip(ATTACK,("sh","wb"),(yang,wet),heads)]
            self.add("attack" if yang else "derived",facts,views,core=i,steps=steps,identity=dict(
                action=heads,exclusion=steps[-1],time="same_decision",
                keys=["同一患者病程","同一次处置决定","同义的攻里","许可和禁令均约束最终资格"]),
                deletions=[[x,self.probe(set(given)-{x})] for x in given],
                fixed_both=self.probe(given))

    def compile(self):
        catalog=self.registry()
        self.coexisting(catalog)
        self.organ_cases(catalog)
        self.attack()
        require(any(row["kind"]=="attack" for row in self.cases),"未提取同一决定的攻里对照")
        # 在共用的临床输入上先取每个视图的必需输出，绝不选任一自由补值作为另一视图的前提。
        inputs=list(self.requirements)
        holds,_,_=consequences(self.laws,self.a,inputs)
        forced=[set() for _ in inputs]
        for x,where in holds.items():
            for i in where:forced[i].add(x)
        for row in self.cases:
            facts=set(row["clinical"])
            for view in row["views"]:
                mandatory=forced[view["seed"]]
                require(mandatory.issuperset(view["expected"]),("输出未由判据或所提投影支持",view["key"]))
                view["required"]=_ordered(mandatory-facts-self.fixed)
                view["choices"]=[i for i,o in enumerate(self.p["options"]) if o["operator"]=="any" and
                                 o["mask"]&4 and o["trigger"] in mandatory]
            targets=[]
            for mask in range(1<<len(row["views"])):
                keep=[v for j,v in enumerate(row["views"]) if mask&(1<<j)]
                seeds=set(facts)
                projections=set(facts)
                for view in keep:
                    seeds.update(view["scope"])
                    seeds.update(view["submitted"])
                    projections.update(view["required"])
                targets.append([self.probe(seeds),self.probe(projections)])
            row["tests"]=targets
            if row["kind"] in ("attack","derived"):
                both=facts.union(*(v["required"] for v in row["views"]))
                row["erase_output"]=[[h,self.probe(both-{h})] for h in row["identity"]["action"]]
                if row["kind"]=="derived":
                    continue
                row["different_decisions"]=[targets[1][1],targets[2][1]]
                # 同一临床资料上的局部同一性对照。若有一个判断索引不同，仅得到两个局部赋值。
                # 不将它们拼成同一次、同一作用对象的共同见证。
                row["identity"]["release"]=[
                    dict(axis=k,indices=[[0]*4,[int(i==k) for i in range(4)]],
                         models=row["different_decisions"]) for k in range(4)]
        return dict(profile="joint",fixed=sorted(self.fixed),catalog=catalog,cases=self.cases,
                    inputs=[list(x) for x in self.requirements],proofs=PROOFS)


def _results(plan):
    bad={r["input"]:r for r in plan["bad"]}
    counts=defaultdict(Counter)
    for row in plan["cases"]:
        views=row["views"]
        tests=row["tests"]
        statuses=[]
        for seed,full in tests:
            require((seed in bad)==(full in bad),"提取必需输出前后延拓性不同")
            statuses.append(full not in bad)
        if not statuses[0]:status="输入冲突"
        elif not all(statuses[1<<i] for i in range(len(views))):status="单项失败"
        elif not statuses[-1]:status="各自可延拓但不能共同延拓"
        else:status="有共同延拓"
        if row["kind"] in ("attack","derived"):
            expected="各自可延拓但不能共同延拓" if row["kind"]=="attack" else "单项失败"
            require(status==expected and row["fixed_both"] in bad and
                    all(i not in bad for _,i in row["deletions"]),("攻里未取得真极小输入",row["core"]))
        row["minimal_views"]=[m for m,possible in enumerate(statuses) if not possible and
                              all(statuses[m^(1<<k)] for k in range(len(views)) if m>>k&1)]
        if row["kind"] in ("attack","derived"):
            require(all(i in bad for _,i in row["erase_output"]),"删去必然后件不能视作撤去规则")
        row["feasible"]=statuses
        row["status"]=status
        counts[row["kind"]][status]+=1
    return {k:dict(v) for k,v in counts.items()}


def build(g):
    plan=Study(g).compile()
    plan.update(_solve(g["program"],g["profiles"]["joint"]["active"],plan["inputs"]))
    plan["summary"]=_results(plan)
    plan["scope"]=("同一临床输入和共同参数下的分类投影。分类条件和观察分开，不要求不同系统互斥。"
                   "输入同给是模型试验，不断言症候可在真实患者身上同时出现。")
    return plan


def _closures(g,plan):
    """逐列从根重放。禁止把某个自由补全的附加判断冒充所有模型都必须接受的判断。"""
    p=g["program"]
    rules=p["laws"]
    active=g["profiles"]["joint"]["active"]
    dependencies=defaultdict(list)
    for j in active:
        for x in rules[j][0]:
            dependencies[x].append(j)
    checked={}
    def close(i):
        if i not in checked:
            known=set(plan["inputs"][i])
            todo=list(known)
            while todo:
                x=todo.pop()
                for j in dependencies[x]:
                    need,head=rules[j][:2]
                    if head and head not in known and known.issuperset(need):
                        known.add(head)
                        todo.append(head)
            checked[i]=known
        return checked[i]
    return close


def _check(g,d):
    p=g["program"]
    fixed=set(d["fixed"])
    params=set(g["instantiation"]["shared_atoms"])
    require(all({x for x in m if abs(x) in params}==fixed for m in d["model"] if m),
            "存在逐例偷换的公共参数")
    close=_closures(g,d)
    def facts(i):
        return set(d["inputs"][i])
    unsat={r["input"] for r in d["bad"]}
    for row in d["cases"]:
        base=fixed.union(row["clinical"])
        require(facts(row["base"])==base,"临床观察变动")
        for v in row["views"]:
            require(facts(v["seed"])==base.union(v["scope"],v["submitted"]),"投影之间输入不一致")
            require(set(v["required"])==close(v["seed"])-base and
                    set(v["expected"])<=close(v["seed"]),"投影未保留必需项")
        for mask,(seed,full) in enumerate(row["tests"]):
            chosen=[v for bit,v in enumerate(row["views"]) if mask>>bit&1]
            required=base.union(*(v["required"] for v in chosen))
            initial=base.union(*(facts(v["seed"]) for v in chosen))
            require(facts(seed)==initial and facts(full)==required and
                    initial<=required<=close(seed), ("同域前件或完整投影不符",mask))
            if seed not in unsat:
                require(set(d["model"][seed])>=required, "原见证未保留完整投影")
        if row["kind"]=="pulse":
            output=row["views"][-1]["expected"][0]
            require(abs(output) not in {abs(x) for x in close(row["removed"])},"漏按诊处仍能直接归属")
        if row["kind"] in ("attack","derived"):
            conflict=row["fixed_both"]
            require(conflict in unsat and facts(conflict)==facts(row["tests"][3][0]),
                    "背景冲突与投影冲突混同")
            for x,i in row["deletions"]:
                require(i not in unsat and facts(i)==facts(conflict)-{x}, "撤项改变其余前提")
            if row["kind"]=="derived":
                require(row["minimal_views"]==[2],"忽略观察本身已推出阳明")
                continue
            for release in row["identity"]["release"]:
                left,right=release["indices"]
                require([i for i in range(4) if left[i]!=right[i]]==[release["axis"]]
                        and release["models"]==row["different_decisions"],"偷换多个判断对象")
            for v,i in zip(row["views"],row["different_decisions"]):
                require(i not in unsat and base.union(v["required"])<=set(d["model"][i]),
                        "没有各自的完整模型")
    _audit(p,g["profiles"]["joint"]["active"],d)


def verify(g):
    data=g["agreement"]
    rebuilt=Study(g).compile()
    rebuilt["bad"]=data["bad"]
    counts=_results(rebuilt)
    require(counts==data["summary"] and all(data[key]==v for key,v in rebuilt.items()),
            "共同延拓目录、前件或出处错位")
    _check(g,data)
    return counts


def replay(g):
    d=g["agreement"]
    p=dict(g["program"],inputs=d["inputs"])
    results=dict(active=g["profiles"]["joint"]["active"],model=d["model"],bad=d["bad"])
    print(invoke(["--run","Replay.lean"],emit([(p,results,None)]),1),flush=True)


def controls(g):
    from controls import reject
    d=g["agreement"]
    attack=next(r for r in d["cases"] if r["kind"]=="attack")
    item=d["cases"].index(attack)
    for alter,label in [
            (lambda r:r["clinical"].pop(),"不同观察投影"),
            (lambda r:r["views"][0]["required"].pop(),"漏必需输出"),
            (lambda r:r["tests"][3].__setitem__(1,r["tests"][1][1]),"单例冒充共同模型"),
            (lambda r:r["deletions"][0].__setitem__(1,r["deletions"][1][1]),"换撤项证书")]:
        copy=list(d["cases"])
        copy[item]=deepcopy(attack)
        alter(copy[item])
        reject(lambda:_check(g,dict(d,cases=copy)),label)
    require(any(r["kind"]=="classification" and r["status"]=="有共同延拓"
                and {v["system"] for v in r["views"]}=={"nj","sh","wb"} for r in d["cases"]),
            "未提供三体系同时共存模型")
