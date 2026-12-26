"""有据联合的包含极小充分输入。外部输入、固定共享量、试验增补和输出严格分开。
对一组目标要求同一个模型同时满足。只有相容的输入才可证明目标。
正向证明的支持上界覆盖全部候选；真析取不擅取某支。"""
from collections import Counter, defaultdict, deque
from itertools import chain
import io

from global_class_keys import NJ_CONTEXT
from global_closure import accepted
from global_conflicts import Frontier, conjunction, legal, relevant
from global_ledger import require
from global_math import freeze
from global_program import STOPS, ordered_codes
from global_replay import emit, invoke
from global_solver_options import _options, _structure
from global_solver_trials import _solve, _audit

PROOFS = ["MedicalHarness.Global.Solver.Derivations."+name for name in
          ("trace_sound","upper_complete","forced_iff","minimal_inputs")]


def _labels(values):
    return list(ordered_codes(values))


class Search:
    def __init__(self,g):
        self.g=g
        self.p=g["program"]
        self.laws=self.p["laws"]
        self.active=g["profiles"]["joint"]["active"]
        require(self.active==list(accepted(self.laws,"joint")),"有据联合生效清单改变")
        self.active_set=set(self.active)
        self.external=set(g["conflicts"]["joint"]["external"])
        require(self.external==relevant(self.laws,self.active)[0],"外部输入域与主表不同")
        shared=g["instantiation"]["profiles"]["joint"]["shared"]
        require(shared["extension"],"固定共享量没有共同模型")
        self.fixed=set(shared["forced_or_selected"])
        self.shared=set(g["instantiation"]["shared_atoms"])
        options,self.each,self.members=_options(self.p,"joint",self.active,None)
        _structure(self.p,self.active,options,self.members)
        require(not any(-a in self.members for a in self.fixed),"共享量给出了候选反面")
        self.producers=defaultdict(list)
        for j in self.active:
            self.producers[self.laws[j][1]].append(j)
        self.ids={freeze(x):i for i,x in enumerate(self.p["atoms"]) if i}
        self.probes={}

    def probe(self,facts):
        key=ordered_codes(self.fixed.union(facts))
        return self.probes.setdefault(key,len(self.probes))

    def cone(self,goals):
        pending=list(goals)
        terms=set()
        rules=set()
        while pending:
            x=pending.pop()
            if x not in terms:
                terms.add(x)
                for j in self.producers[x]:
                    rules.add(j)
                    pending.extend(self.laws[j][0])
        return terms,sorted(rules)

    def _upper(self,terms,rules,goals,basis,additional):
        # 0 只在内部表示固定背景的空支持，绝不当作医学事实送验。
        columns=defaultdict(Frontier)
        for x in terms:
            if x in basis:columns[x].insert(frozenset([0]),())
            elif x in self.external or x in additional:columns[x].insert(frozenset([0,x]),())
        fan=defaultdict(list)
        for j in rules:
            for x in self.laws[j][0]:fan[x].append(j)
        todo=deque(rules)
        scheduled=set(todo)
        while todo:
            j=todo.popleft()
            scheduled.remove(j)
            need,head=self.laws[j][:2]
            require(need,("前件为空",j))
            for labels,path in conjunction([columns[x] for x in need]):
                if columns[head].insert(labels,tuple(dict.fromkeys((*path,j)))):
                    for k in fan[head]:
                        if k not in scheduled:
                            scheduled.add(k)
                            todo.append(k)
        supports=conjunction([columns[x] for x in goals])
        return [[x,sorted(_labels(ks-{0}) for ks in columns[x])] for x in sorted(terms)],supports

    def _alternatives(self,rules,given,goals):
        """保存从输入能实际到达的全部相关前驱。存在环时以 trace 为无循环的正证。"""
        known=set(given)
        pending=list(rules)
        fired=defaultdict(list)
        while pending:
            next_pass=[]
            for j in pending:
                need,head=self.laws[j][:2]
                if known.issuperset(need):
                    known.add(head)
                    fired[head].append(j)
                else:
                    next_pass.append(j)
            if len(next_pass)==len(pending):break
            pending=next_pass
        require(known.issuperset(goals),"候选未得到目标")
        todo=list(goals)
        relevant=set()
        while todo:
            x=todo.pop()
            for j in fired[x]:
                if j not in relevant:
                    relevant.add(j)
                    todo.extend(self.laws[j][0])
        return sorted(relevant)

    def one(self,targets,extra=(),required=()):
        targets,extra,required=list(targets),list(extra),list(required)
        goals=_labels(targets)
        additional=set(extra)-self.external
        basis=self.fixed.union(required)
        require(goals and all(type(x) is int and 0<abs(x)<len(self.p["atoms"])
                for x in chain(goals,extra,required)),"未登记的目标或条件")
        require(set(required)<=self.external.union(additional),"试验固定条件不在声明范围")
        require(not any(abs(a) in self.shared for a in additional),"不得通过增补更换共同量")
        terms,rules=self.cone(goals)
        data=dict(goals=goals,extra=_labels(additional),required=_labels(required),
                  cone=rules,terms=_labels(terms))
        blocked=[a for a in goals if a in self.members]
        if blocked or any(-a in self.members for a in additional):
            return dict(data,unchecked="目标本身是析取候选，或增补直接否定候选，需单独证明分支覆盖。")
        if any(abs(x) in self.shared for x in terms):
            return dict(data,unchecked="目标或前驱触及共享量本身，需另做共同参数试验。")
        upper,supports=self._upper(terms,rules,goals,basis,additional)
        candidates=[]
        for labels,trace in sorted(supports,key=lambda r:_labels(r[0]-{0})):
            facts=labels-{0}
            all_given=basis.union(facts)
            row=dict(facts=_labels(facts),trace=list(dict.fromkeys(trace)),
                     from_input=_labels(set(goals)&all_given),
                     alternatives=self._alternatives(rules,all_given,goals))
            if not legal(self.p["atoms"],all_given):
                row["invalid"]=True
            else:
                row["test"]=self.probe(all_given)
            candidates.append(row)
        return dict(data,upper=upper,candidates=candidates,
                    outside=_labels(x for x in terms if x not in self.external and not self.producers[x]
                                    and x not in basis and x not in additional))

    def source(self,k):
        heads={self.laws[j][1] for j in self.g["citations"][k]["laws"]
               if self.laws[j][2] in ("direct","existence","record") and self.laws[j][3].get(k,0)&4}
        require(len(heads)==1,("目标引证变动",k))
        return next(iter(heads))

    def goals(self):
        atom=self.ids
        yang=atom["class","SH","阳明"]
        middle=atom["class","WB","阳明温病"]
        heart=atom["class","NJ16","心"]
        sweat=atom["observed","perspiration"]
        wet=atom["patient_class","damp_patient"]
        offer=atom["advised","act","induced_sweating"]
        ban=atom["forbidden","act","induced_sweating"]
        # 只在十六难的假令和同诊按处成立时另行增补所缺的肯定证据。
        pulse=self.producers[heart]
        require(len(pulse)==1 and atom[NJ_CONTEXT] in self.laws[pulse[0]][0],"十六难假令错接")
        signs=set(self.laws[pulse[0]][0])-self.external
        require(all(self.p["atoms"][x][0] in ("observed","exam") and -x in self.external
                    for x in signs),"不得增补脏名或无依据的前件")
        triple=[yang,middle,heart]
        first=self.source("SW31.21@8")
        second=self.source("SW31.23@10")
        queries={
            "SH.阳明":self.one([yang]),
            "SH.太阴":self.one([atom["class","SH","太阴"]]),
            "SH.少阴":self.one([atom["class","SH","少阴"]]),
            "SH.明否少阴":self.one([-atom["class","SH","少阴"]]),
            "NJ.伤寒总称":self.one([atom["class","NJ","伤寒总称"]]),
            "NJ.心":self.one([heart]),
            "NJ.明否心":self.one([-heart]),
            "NJ.心设例":self.one([heart],signs),
            "WB.温病":self.one([atom["class","WB","温病"]]),
            "WB.阳明温病":self.one([middle]),
            "WB.传至中焦":self.one([atom["site","WB","current","中焦"]]),
            "WB.哕属下焦":self.one([atom["site","WB","hiccup","下焦"]]),
            "三系同诊":self.one(triple),
            "三系同诊设例":self.one(triple,signs),
            "湿家宜汗":self.one([offer],required=[wet]),
            "湿家禁汗":self.one([ban],required=[wet]),
            "湿家宜禁同给":self.one([offer,ban],required=[wet]),
            "心热争无汗":self.one([first]),
            "肺热争汗出而寒":self.one([second]),
            "心肺热争汗候同给":self.one([first,second]),
            "观察汗出":self.one([sweat]),
            "观察无汗":self.one([-sweat]),
            "观察面赤":self.one([atom["observed","面赤"]]),
        }
        for k,name in STOPS.items():
            queries["JG."+name+"停后服"]=self.one([self.source(k)])
        return queries

    def solve(self,queries):
        # 先重放原有整表，在相容输入上才撤项。候选中若已有矛盾，所有超集也都不合格。
        points=[list(x) for x in self.probes]
        initial=_solve(self.p,self.active,points) if points else dict(model=[],bad=[])
        failed={r["input"] for r in initial["bad"]}
        for q in queries.values():
            statistics=Counter()
            for c in q.get("candidates",[]):
                if c.get("invalid"):
                    c["status"]="超出允许输入"
                elif c["test"] in failed:
                    c["status"]="前提矛盾"
                else:
                    c["status"]="极小充分"
                    c["deletions"]=[self.probe(set(q["required"])|(set(c["facts"])-{a})) for a in c["facts"]]
                    statistics["含直接给定" if c["from_input"] else "由其余条件推得"]+=1
                statistics[c["status"]]+=1
            q["counts"]=dict(statistics)
        extra=[list(x) for x in self.probes][len(points):]
        if extra:
            checks=_solve(self.p,self.active,extra)
            require(not checks["bad"],"撤项后不应新增冲突")
            initial["model"].extend(checks["model"])
        return dict(profile="joint",fixed=_labels(self.fixed),queries=queries,
                    inputs=points+extra,**initial,proofs=PROOFS,
                    scope="联合配置中有向产生式的有限覆盖。只计相容的极小外给输入。含直接给定的目标分列，"
                          "未知不能作明否。设例试验额外允许的证据不改变原始输入域。")


def query(g, targets, extra=(), required=()):
    """targets 为同一观察须同时成立的有符号目标。extra 只允许给出，不强制出现。"""
    search=Search(g)
    plan=search.solve({"query":search.one(targets,extra,required)})
    _verify(g,plan,search)
    return plan


def build(g):
    search=Search(g)
    return search.solve(search.goals())


def _verify(g,plan,expected):
    p=g["program"]
    active=g["profiles"]["joint"]["active"]
    require(plan["profile"]=="joint" and plan["fixed"]==_labels(expected.fixed),"配置或公共量变动")
    _audit(p,active,plan)
    failed={r["input"] for r in plan["bad"]}
    for i,m in enumerate(plan["model"]):
        if i not in failed:
            require({a for a in m if abs(a) in expected.shared}==expected.fixed,"跨例更换共同量")
    used=set()
    for key,q in plan["queries"].items():
        if "unchecked" in q:continue
        basis=expected.fixed.union(q["required"])
        domain=expected.external.union(q["extra"])
        goals=set(q["goals"])
        require(goals.isdisjoint(expected.members),"析取成员误作必然")
        frontier=Frontier()
        seen_empty=False
        counts=Counter()
        for c in q["candidates"]:
            facts=set(c["facts"])
            require(not facts&basis and facts<=domain,"输入范围错接")
            if facts:
                require(not seen_empty and frontier.insert(frozenset(facts),()),"重复或有冗余的前件")
            else:
                require(len(q["candidates"])==1,"空前件与其他候选并列")
                seen_empty=True
            initial=facts|basis
            derived=initial.copy()
            for j in c["trace"]:
                need,head=p["laws"][j][:2]
                require(j in expected.active_set and head and derived.issuperset(need),("错误推导",key,j))
                derived.add(head)
            require(goals<=derived and c["from_input"]==_labels(goals&initial),"目标尚未成立")
            if not legal(p["atoms"],initial):
                status="超出允许输入"
                require(c.get("invalid") and "test" not in c,"非法输入混入试验")
            else:
                i=c["test"]
                require(type(i) is int and 0<=i<len(plan["inputs"]),"正例编号越界")
                used.add(i)
                require(_labels(initial)==plan["inputs"][i],"输入编号不符")
                if i in failed:
                    status="前提矛盾"
                    require("deletions" not in c,"矛盾背景被当作充分")
                else:
                    status="极小充分"
                    counts["含直接给定" if c["from_input"] else "由其余条件推得"]+=1
                    require(goals<=set(plan["model"][i]) and len(c["deletions"])==len(facts),
                            "正例或删项数不符")
                    for a,j in zip(c["facts"],c["deletions"]):
                        require(type(j) is int and 0<=j<len(plan["inputs"]),"撤项编号越界")
                        used.add(j)
                        require(j not in failed and _labels(initial-{a})==plan["inputs"][j]
                                and not goals<=set(plan["model"][j]),"未取得撤项反模型")
            require(c["status"]==status,("状态错误",key))
            counts[status]+=1
        require(counts==q["counts"] and len(frontier)+int(seen_empty)==len(q["candidates"]),
                "极小组合计数错误")
    require(used==set(range(len(plan["inputs"]))),"存在无引用试验")


def verify(g):
    s=Search(g)
    plan=g["derivations"]
    restored=s.goals()
    require(set(restored)==set(plan["queries"]) and plan["proofs"]==PROOFS,"目标变动")
    for k,q in restored.items():
        received=plan["queries"][k]
        require(all(received[x]==v for x,v in q.items() if x!="candidates"),("逆向依赖或上界变动",k))
        if "candidates" in q:
            require(len(received["candidates"])==len(q["candidates"]) and
                    all(all(a[x]==v for x,v in b.items()) for a,b in
                        zip(received["candidates"],q["candidates"])),("候选、推导或来源缺失",k))
    _verify(g,plan,s)
    controls(g,s)
    return len(plan["queries"])


def _emit(g,plan):
    p=g["program"]
    active=g["profiles"]["joint"]["active"]
    index={j:i for i,j in enumerate(active)}
    qs=[q for q in plan["queries"].values() if "unchecked" not in q]
    buf=io.StringIO()
    def write(xs):
        buf.write(" ".join(map(str,xs))+"\n")
    write([len(active),len(qs)])
    for j in active:
        need,h=p["laws"][j][:2]
        write([h,*need])
    write(g["conflicts"]["joint"]["external"])
    for q in qs:
        write(q["goals"])
        write(plan["fixed"]+q["required"])
        write(q["extra"])
        write([len(q["upper"]),len(q["candidates"])])
        for x,sets in q["upper"]:
            write([x,len(sets)])
            for labels in sets:write(labels)
        for c in q["candidates"]:
            write(c["facts"])
            write(index[j] for j in c["trace"])
    return buf.getvalue()


def replay(g,plan=None):
    plan=plan if plan is not None else g["derivations"]
    _verify(g,plan,Search(g))
    print(invoke(["--run","ReplayDerivations.lean"],_emit(g,plan),1),flush=True)
    if plan["inputs"]:
        assignment=dict(plan,active=g["profiles"]["joint"]["active"])
        p=dict(g["program"],inputs=plan["inputs"])
        print(invoke(["--run","Replay.lean"],emit([(p,assignment,None)]),1),flush=True)


def controls(g,search=None):
    """已采用的两个停服条件须能区分；热争同给不能靠空背景获得充分性。"""
    from controls import reject
    s=search or Search(g)
    plan=g["derivations"]
    q=plan["queries"]
    for name,k in (("桂枝汤","JG17B.17@18"),("生姜半夏汤","JG17A.60@11")):
        item=q["JG."+name+"停后服"]
        actions=[set(c["facts"]) for c in item["candidates"] if c["status"]=="极小充分"]
        actual=[set(s.laws[j][0]) for j in s.g["citations"][k]["laws"] if j in s.active_set
                and s.laws[j][1]==s.source(k)]
        require(actual and all(any(y<=x for y in actions) for x in actual),("停服错接",name))
    require(not q["心肺热争汗候同给"]["counts"].get("极小充分") and
            not q["湿家宜禁同给"]["counts"].get("极小充分"),"矛盾输入冒充充分条件")
    require(set(q["三系同诊设例"]["extra"]).isdisjoint(s.external),"假令直接冒充普通外给")
    ready=s.one([next(iter(s.members))])
    require("unchecked" in ready,"把任一析取成员当必然")
    key="JG.桂枝汤停后服"
    row=next(c for c in q[key]["candidates"] if c["status"]=="极小充分")
    def corrupt(**changed):
        altered=dict(q)
        altered[key]=dict(q[key],candidates=[dict(c,**changed) if c is row else c
                                          for c in q[key]["candidates"]])
        _verify(g,dict(plan,queries=altered),s)
    reject(lambda:corrupt(trace=[]),"没有规则的正向证明")
    reject(lambda:corrupt(deletions=[row["test"]]*len(row["facts"])),"原赋值冒充撤项反例")
