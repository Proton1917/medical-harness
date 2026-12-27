"""联立有据联合的读法。在同一旧外给域上计算冲突的极小观察及所需解释条件。"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from itertools import product
from math import prod
import mmap

import unified_necessary as necessary
import unified_prognosis as prognosis
import unified_reference as reference
from unified_link_history import APPLY, TABLE, law_set
from unified_norms import DATA, PERSON, columns, reduced, schema
from global_clinical import PRIMARY, _eligible
from global_conflicts import CoverIndex, legal, minimal_keys, relevant
from global_document import MARK, Sections
from global_ledger import require
from global_named import joined
from global_program import ordered_codes
from global_solver_archive import _encode, SUPPORT
from global_solver_labels import _solve as propagate, _coverage, _Models, _positions, _trace, rows
from global_solver_projection import _verification_index
from global_solver_options import _options
from global_solver_trials import _audit, _solve

# 时序条件后的局部同指。是否采用对应与是否有这段病史分别核对。
LOCAL = [
    (16975, [23875,23876], 23872), (31326, [43407,43408], 1469),
    (31435, [38623], 1469), (31436, [38624], 1469), (32713, [44822,45187], 721)]
HEADS = prognosis.HEADS | prognosis.LIVE | {28037,28038}
HEAT = {5692,5695}
ALT = (23872,2445,-721)
SIGNS = {"头痛","面赤","无汗"}
HEART = "所指40565.心本脏"
SPLEEN = "所指40565.脾受肝之邪"


def backwards(laws, active, external):
    """给定原外给项和解释开关。不要用新前件反推外给项。"""
    producers = defaultdict(list)
    for j in active:
        producers[laws[j][1]].append(j)
    both = set(producers) | external
    signed = sorted(x for x in both if x > 0 and -x in both and
                    (x in producers or -x in producers))
    todo = [0] + signed + [-x for x in signed]
    targets, cone = set(), set()
    while todo:
        x = todo.pop()
        if x in targets:
            continue
        targets.add(x)
        for j in producers.get(x, ()):
            cone.add(j)
            todo.extend(laws[j][0])
    return dict(external=external, signed=signed, targets=targets, cone=sorted(cone))


class Trial:
    """开关仅表示规则启用条件。它们不写入旧观察，也没有任何医学律能推出开关。"""
    def __init__(self, g):
        self.g = g
        p = self.original = g["program"]
        self.on = g["profiles"]["joint"]["active"]
        self.dom = prognosis.audit_sources(g)
        self.fixed = set(g["instantiation"]["profiles"]["joint"]["shared"]["forced_or_selected"])
        self.shared = set(g["instantiation"]["shared_atoms"])
        self.norms, self.groups = schema(p,"joint")
        self.baseline, _ = reduced(g, "joint", self.norms)
        self.choices, _, self.blocks = _options(p,"joint",self.on,None)
        require(len(self.fixed)==34 and len(self.choices)==111, "公共量或析取改变")
        # 联合表始终使用逐受事分开的规则。原题带所指时直接传相应位置。
        sep, connected, strict, slots, uses, self.mapping = reference.prepare(g)
        self.slots = slots
        self.rules, self.atoms = list(sep["laws"]), list(sep["atoms"])
        self.codes = {}
        self.base = set()
        self.clock = {j: order for ids,kind,_,order,_ in TABLE if kind in APPLY for j in law_set(ids)}
        require(len(self.clock)==132 and len(set(self.clock.values()))==78, "时序范围有变")
        labels = {pattern:f"时序{i}" for i, pattern in enumerate(sorted(set(self.clock.values())))}
        self.clocks = {j:labels[v] for j,v in self.clock.items()}
        self.base.update(labels.values())
        typed = relevant(self.rules, self.on)[0]
        self.address = defaultdict(set)
        for (x,who),target in slots.items():
            for sign in (1,-1):
                if sign*target not in typed:
                    continue
                require(sign*x in self.dom, "位置超出原域")
                m = f"所指{sign*x}.{who}"
                self.address[sign*x].add(m)
                self.add([sign*x],sign*target,m)
        require(self.dom-typed==set(self.address) and len(uses)==39 and len(slots)==255,
                "拆项无法回读")
        # 本批被拆的旧项中，只有霍乱寒多有有向来源。原未分读法可单独恢复。
        require([j for j in self.on if abs(p["laws"][j][1]) in uses]==[53375],"另有受事后件")
        self.add([slots[8524,"霍乱"]],8524,"寒多通用")
        self.base.add("寒多通用")
        self.base.update(set.union(*self.address.values()))
        for j,(body,h,*_) in enumerate(strict["laws"][len(sep["laws"]):]):
            self.add(body,h,"心实受" if j==15 else f"受事{j+1}")
        self.hard = {}
        for j in HEADS:
            k = prognosis.name(p["laws"],j)
            self.hard[j] = "兑现."+k
            self.base.add(self.hard[j])
        self.build()
        self.active = self.on+list(range(len(p["laws"]),len(self.rules)))
        self.pure = [j for j in self.active if j not in self.norms and j not in self.groups]
        self.q = dict(p, laws=self.rules, atoms=self.atoms,
                      options=[o for o in p["options"] if o["denial"] not in self.groups])
        self.reverse = {v:k for k,v in self.codes.items()}
        self.check_shape()

    def atom(self,*spec):
        self.atoms.append(list(spec))
        return len(self.atoms)-1

    def gate(self,key):
        if key not in self.codes:
            self.codes[key] = self.atom("switch",key)
        return self.codes[key]

    def add(self,body,h,*switches):
        need = ordered_codes(set(body)|{self.gate(key) for key in switches})
        self.rules.append([list(need), h, "bridge" if h else "integrity", {"trial/residual":4}])

    def guard(self,j,key):
        body,*rest = self.rules[j]
        self.rules[j] = [body+[self.gate(key)], *rest]

    def build(self):
        # 同一时序条件贯穿所有相关律。宽读直接放行，严读只凭独立时序实参放行。
        for j,key in self.clocks.items():
            self.guard(j,key)
        for j,body,h in LOCAL:
            self.add(body,h,self.clocks[j],f"本段{j}")
        self.add(*necessary.LINK[:2],"漏风")
        for b,h in ((39288,35692),(39290,35692),(39291,38971)):
            self.add([b],h,f"兑现{b}")
        # 第208条。保留中间判断，区分当前生成、条内接续、转至一般所见。
        self.base.add("四候")
        for j,sign in enumerate((33721,23592,1469,3515)):
            b,h,*_ = self.rules[26849+j]
            require(self.rules[53442+j][:2]==[[h],sign], "第208条词位改变")
            self.add(b+[sign],h)
            self.guard(26849+j,"四候")
            key = f"外用{sign}"
            self.base.add(key)
            self.guard(53442+j,key)
        for last in (53442,53445):
            edges = {self.rules[j][1]:self.rules[j][0][0] for j in range(53442,last+1)}
            for j in range(26853,26857):
                b,h,*_ = self.rules[j]
                require(set(edges)<=set(b), "第208条接续改变")
                self.add([edges.get(x,x) for x in b],h,f"条内{last}")
        # 同一原句先保留带来源的预断，再按整行控制实际结局。第211条两种汗史。
        self.base.update(("一汗","汗不限量","旧病史"))
        for j in (23320,23322):
            b,h,*_ = self.rules[j]
            if j==23322:
                self.rules[j] = [b,self.atom("forecast",h,j),*self.rules[j][2:]]
            self.add(b+[36202],self.rules[j][1])
            self.guard(j,"汗不限量")
        self.add([33262,36202],721,"汗后大汗")
        for j in sorted(HEADS-{23322}):
            b,h,k,src = self.rules[j]
            self.rules[j] = [b,self.atom("forecast",h,j),k,src]
            if j in prognosis.PULSE:
                self.add(b+[38247,38248],self.rules[j][1])
                self.guard(j,"一汗")
        for j in sorted(HEADS):
            self.add([self.rules[j][1]],self.original["laws"][j][1],self.hard[j])
        for j,x in ((33451,39571),(33469,39593),(33470,39594)):
            b,h,*_ = self.rules[j]
            self.add(b+[x],h)
            self.guard(j,"旧病史")
        for j in (*prognosis.PULSE[:2], *prognosis.COLD,26940,26941,27624):
            y,key = ((38249,"短和") if j in prognosis.PULSE else
                     (-35023,"四逆") if j in prognosis.COLD else
                     (39110,"暴微") if j==27624 else (37226,"弦涩"))
            self.add([self.rules[j][1],y],0,key)
        for sign in (1,-1):
            for a in (34121,38841):
                self.add([PERSON,sign*a],sign*33264,"同人")
        self.add([38261],-33264,"生")
        self.add([39592],-39596,"生")
        for x,y in ((39584,46103),(46103,39584)):
            self.add([PERSON,35651,x],y,"同脉")
        self.add([45452,45454],-6434,"疸")
        self.add([45452,-6434],45454,"疸")
        # 另核原反证直接使用的判断。源内断语保留，撤去的是转作同一次实有的后果。
        for j,key in ((53329,"头痛"),(53330,"面赤"),(53331,"无汗"),(53418,"欠无病"),
                      (53424,"呻有病"),(53425,"平人同指"),(53441,"吐下实有")):
            self.guard(j,key)
            self.base.add(key)
        for j in (24441,24442):
            b,h,k,src = self.rules[j]
            self.rules[j] = [b,self.atom("forecast",h,j),k,src]
            self.add([self.rules[j][1]],h,"传经实有")
        self.base.add("传经实有")
        self.add([3961,33836,34684,35042,35044],0,"脉静互斥")
        # 数欠、善呻不自动等于持脉时确见。两项均须另证所指时段。
        self.add([21065,34186,PERSON],24393,"同诊欠")
        self.add([21065,34186,PERSON],34188,"同诊呻")
        # 吴氏自注的定义句和本次所见两步分开。右脉、左脉、口渴甚共同限定本处；
        # 单给形似伤寒，不推出小儿篇等处的本次头痛。发热恶寒保留原合称。
        scoped = [51025,51026,51027,50236]
        self.add(scoped,51045,"暑温自注")
        for j,term in ((36903,23872),(36904,4203),(36905,35444)):
            body,h = self.rules[j][:2]
            require(body==[51045],"形似伤寒自注改变")
            self.add(scoped+[h],term,"暑温自注")
        require(self.rules[3678][:2]==[[5721,5727],5730],"肺热争头痛不堪位置改变")
        self.add([5730],23872,"肺热头痛")
        # 成注从微恶寒断表，金鉴另要求发热。三条同改，不能把未记发热读成不发热。
        # 另试 35787 能否在第234条的汗量位置供证，不全表合并汗量词。
        for j in (27069,27070,27071):
            b,h = self.rules[j][:2]
            require(b==[31900,35508,38031,38164],"第234条前件改变")
            extra = [35787 if x==38164 else x for x in b]
            self.add(b+[34120],h)
            self.guard(j,"234原式")
            self.add(extra+[34120],h,"234同量")
            self.add(extra,h,"234同量","234原式")
        self.base.add("234原式")

    def check_shape(self):
        require(len(self.codes)==len(self.reverse) and self.base<=set(self.codes), "开关错误")
        require(not set(self.codes.values()).intersection(self.dom|self.shared), "开关混入观察")
        require(all(abs(self.rules[j][1]) not in self.reverse for j in self.active), "开关不是参数")
        shape = dict(self.q, options=self.original["options"])
        require(schema(shape,"joint")==(self.norms,self.groups),"析取语义改变")
        # 控制符不作为时间、方本或共享量。推演不会生成结构非法项。
        for j in self.active:
            b,h = self.rules[j][:2]
            require(not h or self.atoms[abs(h)][0] not in ("before","time","formulation") or j==53446,
                    ("新时序或方本后件",j))
            if any(abs(x) in self.shared for x in b):
                require(all(abs(x) in self.shared for x in b) and
                        (not self.fixed.issuperset(b) or h in self.fixed), "有局部共用量")
            if abs(h) in self.shared:
                require(h in self.fixed,"增改公共值")
        require(not {abs(x) for x in self.dom}&self.shared and
                all(-x not in self.dom for x in self.blocks), "外给域越界")
        require(not any(self.rules[j][1] in HEAT for j in self.active) and
                set(ALT)|{-x for x in ALT}<=self.dom,"心热争新增触发条件")

    def exhaust(self):
        ctx = backwards(self.rules,self.pure,self.dom|set(self.reverse))
        raw,upper = propagate(self.q,ctx)
        cert = {"upper":[[x,_encode((list(ordered_codes(s)) for s in keys),SUPPORT,256)]
                         for x,keys in sorted(upper.items())]}
        del upper
        allsets = {frozenset(xs) for xs,_ in raw}
        _coverage(self.q,ctx,cert,allsets)
        require(len(allsets)==len(raw), "重复")
        index = CoverIndex(allsets)
        require(not any(index.smaller(s) for s in allsets),"非极小支持")
        active = set(self.pure)
        self.conditions = defaultdict(dict)
        for xs,path in raw:
            _trace(self.rules,active,xs,path)
            obs = frozenset(xs)&self.dom
            guards = frozenset(self.reverse[x] for x in xs if x in self.reverse)
            require(len(obs)+len(guards)==len(xs) and obs, "夹带其他依据")
            self.conditions[obs][guards] = path
        used = {k for row in self.conditions.values() for gs in row for k in gs}
        require({k for k in used if k.startswith("所指")}=={HEART,SPLEEN},"须再分受事")
        print("控制数、支持、观察、实际用到的参数",len(self.reverse),len(raw),
              len(self.conditions),len(used),flush=True)
        return self.conditions

    def project(self, mask, patient=False):
        bad = {xs-{PERSON} if patient else xs for xs,tests in self.conditions.items()
               if any(gs<=mask for gs in tests)}
        return set(minimal_keys(bad))

    def norm_supports(self):
        """把规范终点前的正向闭包算完。保留每项的精确支持，避免展开千万个笛卡尔积。
        对每一对核两个前件，对每一整项另核其触发、所有阻挡及其所依赖的互斥。
        """
        ctx = backwards(self.rules,self.active,self.dom|set(self.reverse))
        require(not {abs(x) for x in ctx["targets"]}&self.shared,"规范用到公共量")
        positive = dict(ctx,cone=[j for j in ctx["cone"] if self.rules[j][1]],signed=[])
        raw,upper = propagate(self.q,positive)
        require(not raw,"有向表混入拒绝")
        cert = {"upper":[[x,_encode((list(ordered_codes(s)) for s in sets),SUPPORT,256)]
                         for x,sets in sorted(upper.items())]}
        _coverage(self.q,positive,cert,set())
        del cert
        active = set(positive["cone"])
        for x,sets in upper.items():
            for given,path in sets.items():
                facts = set(given)
                for j in path:
                    b,h = self.rules[j][:2]
                    require(j in active and facts.issuperset(b),"正向支持缺前件")
                    facts.add(h)
                require(x in facts,"正向支持缺后件")
        terminals = self.norms | self.groups.keys()
        required = {x for j in terminals for x in self.rules[j][0]}
        require(len(terminals)==80 and required<=upper.keys(),"未覆盖规范及选择端点")
        print("规范终点、不同前件、前件支持、全锥有向支持",len(terminals),len(required),
              sum(len(upper[x]) for x in required),sum(map(len,upper.values())),flush=True)

    def selected(self, mask, full=False):
        """整表回代。按同一掩码实际选律，不让自由模型另选开关。"""
        active = self.active if full else self.pure
        v = {self.codes[k] for k in mask}
        laws = self.rules.copy()
        ids = []
        for j in active:
            b,*rest = laws[j]
            if any(x in self.reverse for x in b):
                if not all(x in v for x in b if x in self.reverse):
                    continue
                laws[j] = [[x for x in b if x not in self.reverse],*rest]
            ids.append(j)
        q = dict(self.original if full else self.q,laws=laws,atoms=self.atoms)
        return q,ids

    def complete(self,models):
        for m in models:
            if not m:
                continue
            val = set(m)
            for o in self.choices.values():
                if o["denial"] in self.groups and o["trigger"] in val:
                    val.add(o["members"][0][0])
            require(all(o["trigger"] not in val or any(x in val for x,y in o["members"])
                        for o in self.choices.values()),"未补足析取")
            m[:] = sorted(val)

    def direct(self, mask, tests, full=False):
        q,ids = self.selected(mask,full)
        inputs = [sorted(set(s)|self.fixed) for s in tests]
        z = _solve(q,ids,inputs)
        if not full:
            self.complete(z["model"])
        _audit(q,ids,dict(z,inputs=inputs))
        require(all(not m or legal(self.atoms,m) and
                    {x for x in m if abs(x) in self.shared}==self.fixed for m in z["model"]),
                "共享量、时间、方本或肯否回代失败")
        return z

    def typed_mask(self,high,who):
        # 旧问题的每个有号项有一个固定所指。其余位置由反证支持检查证实无影响。
        take = set(self.codes) if high else set()
        for x,options in self.address.items():
            take.difference_update(options)
            take.add(who if x==40565 else min(options))
        take.discard("寒多通用")
        return take

    def withdraw(self, mask, cases=None, full=False):
        """按同一读法重验全部极小组，逐项查删后见证。固定患者时把他预先补回。"""
        q,active = self.selected(mask,full)
        ctx = backwards(q["laws"],active,self.dom)
        ctx.update(active=active, options=_options(q,"joint",active,None)[0], fixed=self.fixed,
                   uniform=True, shared=self.shared, topic=PERSON)
        raw,support = propagate(q,ctx)
        observed = {frozenset(xs) for xs,_ in raw}
        if cases is None:
            cases = observed
            cert = {"upper":[[x,_encode((list(ordered_codes(s)) for s in sets),SUPPORT,256)]
                             for x,sets in sorted(support.items())]}
            _coverage(q,ctx,cert,cases)
        require(observed==cases,"直接重算与投影不符")
        del observed,support
        patient = set(minimal_keys({v-{PERSON} for v in cases}))
        pool = _Models(q,ctx)
        refs = []
        enabled = set(active)
        for xs,path in raw:
            _trace(q["laws"],enabled,xs,path)
            keep = frozenset(xs)-{PERSON} in patient
            refs.append((xs,pool.references(xs,keep),keep))
        models = pool.finish()
        if not full:
            self.complete(models)
        _audit(q,active,dict(inputs=[[] for m in models],model=models,bad=[]))
        presence = defaultdict(int)
        for i,m in enumerate(models):
            require(legal(self.atoms,m) and {x for x in m if abs(x) in self.shared}==self.fixed,
                    "撤项模型有误")
            for x in m:
                presence[x] |= 1 << i
        for xs,ids,keep in refs:
            _positions(xs,ids,len(models),presence,PERSON,keep)
        print("极小、固定受诊者、逐撤位置、固定受诊者逐撤位置、复用模型",
              len(cases),len(patient),sum(map(len,cases)),
              sum(map(len,patient)),len(models),flush=True)

    def actual(self):
        """同一份已知出处的输入直接送相应受事。强弱两端均保留 34 项公共实值。"""
        _,existing = reference.required(self.g,self.mapping)
        people = set().union(*_eligible(self.g,"joint")[1].values())
        index,labels = {},{}
        for j in self.on:
            b,_,kind,_ = self.original["laws"][j]
            if kind in PRIMARY:
                m = self.mapping.get(j,{})
                xs = {m.get(abs(x),abs(x))*(1 if x>0 else -1) for x in b}
                if j in people:
                    xs.add(PERSON)
                labels[j] = index.setdefault(tuple(sorted(xs)),len(index))
        require(len(labels)==52456 and len(people)==18364 and len(existing)==10134, "规定范围改变")
        all_on = set(self.codes)
        # 同一模型还可见证弱化后的所有配置。三候已全给，亦足以见证任选。
        plan = self.direct(all_on,existing,True)
        require(not plan["bad"] and all(not HEAT<=set(m) or set(ALT)<=set(m) for m in plan["model"]),
                "最强表未满足规定列")
        for mask,full,lost in ((set(),False,{27001}), (all_on,False,{27001,27805,37664}),
                               (all_on,True,{27001,27805,37664,38735,46450})):
            result = self.direct(mask,list(index),full)
            blocked = {j for j,pos in labels.items() if not result["model"][pos]}
            require(blocked==lost, ("原分支前件共存改变",blocked))
            print("规定列",len(existing),"原分支输入、拒绝律号",len(index),sorted(blocked),flush=True)

    def one_of(self, cores):
        # 对每个候选实际补进观察，沿下游全表追到每个拒绝。
        alternatives = []
        for x in ALT:
            bad = {frozenset({-x})}|{s-{x} for s in cores if x in s}
            alternatives.append(set(minimal_keys(bad)))
        wide = {frozenset(HEAT).union(*combo) for combo in product(*alternatives)}
        return set(minimal_keys(cores|{s for s in wide if legal(self.atoms,s)}))

    def options(self,mask):
        here = mask-SIGNS
        before = self.project(here)
        after = self.one_of(before)
        extra = after-before
        # 核验新增输入及逐删的三个分支。撤心热争时按不触发检验。
        test = []
        for s in sorted(extra,key=ordered_codes):
            test.extend([(s,False),*((s-{x},True) for x in s)])
        plan = self.direct(here,[s|({x} if HEAT<=s else set()) for s,_ in test for x in ALT])
        require(all(any(plan["model"][3*i:3*i+3])==ok for i,(_,ok) in enumerate(test)),
                "三支补入后的反证或撤项不符")
        print("分别停用、至少一项、另显、间接限制面赤、逐撤",len(before),len(after),
              len(extra),sum(-2445 not in s for s in extra),sum(map(len,extra)))
        return extra


def components(rules):
    """两道题只要有共用的有效开关就一并计算。只在分量之间取直积。"""
    pending = set(range(len(rules)))
    supports = [frozenset().union(*terms) for terms in rules]
    while pending:
        ids = {min(pending)}
        while True:
            switches = sorted(frozenset().union(*(supports[i] for i in ids)))
            more = {i for i in pending-ids if not supports[i].isdisjoint(switches)}
            if not more:
                break
            ids.update(more)
        pending -= ids
        outputs = {}
        for bits in product((False,True),repeat=len(switches)):
            mask = {k for k,b in zip(switches,bits) if b}
            active = frozenset(i for i in ids if any(s<=mask for s in rules[i]))
            outputs.setdefault(active,mask)
        yield ids,outputs


def questions(t,old,core,detail):
    # 不能只看极小集是否同组。每个旧输入须查其中所有较小支持。
    cases = list(t.conditions)
    within = _verification_index(cases)
    groups = defaultdict(list)
    for i,s in enumerate(old):
        clauses = {gs for k in within(s) for gs in t.conditions[cases[k]]}
        groups[frozenset(minimal_keys(clauses))].append(i)
    rules = list(groups)
    # 对全部规范的上包络取闭包。若已达的规范拒绝只碰恒拒输入，
    # 中间任意子集也不可能改变任何老题答复。
    all_on = set(t.codes)
    q,active = t.selected(all_on,True)
    ctx = backwards(q["laws"],active,t.dom)
    why = columns(q["laws"],ctx["cone"],ctx["signed"],old)
    denials = {j:word for (mode,j),word in why.items() if mode=="拒绝" and
               (j in t.norms or j in t.groups)}
    summary = {j:bin(x).count("1") for j,x in denials.items()}
    require(summary=={53687:3,53688:18,53711:1},"规范终点有变")
    hit = lambda den: {s for i,s in enumerate(old) if any((v>>i)&1 for v in den.values())}
    # 第234条的许可与表未解须用同一条文的同一读法。只须按这一位分别取上界。
    q2,active2 = t.selected(all_on-{"234原式"},True)
    ctx2 = backwards(q2["laws"],active2,t.dom)
    why2 = columns(q2["laws"],ctx2["cone"],ctx2["signed"],old)
    narrow = {j:v for (m,j),v in why2.items() if m=="拒绝" and j in denials}
    require(hit(narrow)<=core and hit(denials)<=t.project({"234原式"}) and
            len(hit(denials)-core)==15,"规范开关进入可变的旧例")
    # 三项均未硬接时，仍能在其余开关、规范全开的条件下补一项。
    got = [s for s in old if HEAT<=s]
    plan = t.direct(all_on-SIGNS,[s|{x} for s in got for x in ALT],True)
    require(len(got)==39 and all(any(plan["model"][i:i+3]) for i in range(0,len(got)*3,3)),
            "至少一候改变旧例回答")
    require(len(rules)==40 and {old[i] for i in groups[rules[0]]}==core,"答型改变")
    rep = {i:groups[v][0] for i,v in enumerate(rules)}
    center = frozenset(i for i,n in rep.items() if n in (0,1066))
    asked, counts = [],[]
    for part,outputs in components(rules):
        counts.append(len(outputs))
        base = center & part
        require(base in outputs,"中心答卷不可实现")
        ask = {i for i in part if (base^{i}) in outputs}
        asked.extend(ask)
        require(len({live & ask for live in outputs})==len(outputs),"选问不能恢复其余题")
        for i in part-ask:
            restore = {0:set(),904:{898,1086},1352:{1071,1086},2103:{21,2089}}[rep[i]]
            require(restore<={rep[j] for j in ask} and
                    all((i in live)==(restore<={rep[j] for j in live}) for live in outputs),
                    "可省提问的恢复公式改变")
    require(len(asked)==36 and prod(counts)==268173312,("联合答型有变",counts,asked))
    print("旧题同答类、各分量答型、联合答型数、最少提问",len(groups),counts,prod(counts),len(asked))
    print("代表原号", [groups[rules[i]][0] for i in sorted(asked)])
    if detail:
        for i,(terms,ids) in enumerate(groups.items()):
            print("类",i,"原号",ids[0],"组数",len(ids),"开关",sorted(sorted(k) for k in terms))
    return [(i,groups[v],v) for i,v in enumerate(rules)]


def report(original,name,after):
    old = set(original)
    back = CoverIndex(old)
    now = CoverIndex(after)
    nums = (len(after),len(set(minimal_keys({s-{PERSON} for s in after}))),len(old&after),
            sum(now.covered(s) for s in old),sum(back.smaller(s) for s in after),
            sum(not back.covered(s) for s in after),sum(map(len,after)))
    print(name,"极小、固定受诊、同组、旧仍拒、原已拒另显、新拒、逐撤",*nums,flush=True)


def anchors(t,old,low,heart,spleen):
    lo = t.project(low)
    h,s = t.project(heart),t.project(spleen)
    x,y = frozenset({1027,40565}),frozenset({1038,33097,33100,33101,40565})
    require(h-s=={x} and s-h=={y} and not CoverIndex(h&s).covered(x|y), "受事差异变动")
    common = (h&s)|{x|y}
    report(old,"二选一皆拒",common)
    for mask,why in ((heart,0),(spleen,1)):
        test = [x,y,x|y]+[(x|y)-{v} for v in sorted(x|y)]
        plan = t.direct(mask,test,True)
        require([not m for m in plan["model"]]==[not bool(why),bool(why),True]+
                [(x if not why else y)<=z for z in test[3:]],"六项并给的撤项不符")
    prev = t.project(low|{"234原式"})
    shifted = prev-lo
    require(t.project(t.base)==set(old) and len(prev)==170 and prev<=set(old) and
            len(shifted)==24 and lo-prev=={s0|{34120} for s0 in shifted} and
            all({35099,38164}<=s0 for s0 in shifted), "第234条增补前后不符")
    with_quantity = t.project(low|{"234同量"})
    require(with_quantity==lo|{(s0-{38164})|{35787,34120} for s0 in shifted},
            "汗量另给产生其他替换")
    report(old,"第234条沿原式其余最弱",prev)
    weak = t.base-{*t.hard.values(),"四候"}
    require(len(t.project(weak))==325 and len(t.project(weak-SIGNS))==286,"分项界变动")
    def endpoint(i):
        xs,path,_ = rows(t.baseline)[i]
        got=set(xs)|{t.original["laws"][j][1] for j in path}
        x, = (y for y in got if y>0 and -y in got)
        return x
    print("最弱读法保留终点",sorted(Counter(endpoint(i) for i,s0 in enumerate(old) if s0 in lo).items()))
    print("第234条补发热才拒的原号", [i for i,z in enumerate(old) if z in shifted])
    print("强端仍拒但不再极小的原号", [i for i,z in enumerate(old) if z not in h])
    for name,mask in (("原表",t.base),("撤结局及四候",weak),("再停三候",weak-SIGNS),
                      ("最弱",low),("心",heart),("脾",spleen)):
        out = t.project(mask)
        report(old,name,out)
        if name in ("最弱","心","脾"):
            t.withdraw(mask,out)
    extras = t.options(weak)
    require(len(extras)==40 and len(t.options(weak|{"暑温自注"}))==36 and
            len(t.options(weak|{"暑温自注","肺热头痛"}))==35,"自注短路改变")
    # 撤去自注、核明自注范围和肺热争的五份资料。不给同次依据时不应生成头痛。
    shape = {51025,51026,51027,50236}
    smaller = shape|{-23872}
    lung = {5721,5727,-23872}
    expanded = t.project(weak|{"暑温自注","肺热头痛"})
    require(smaller in expanded and lung in expanded and
            sum(smaller<s0 for s0 in extras)==4 and sum(lung<s0 for s0 in extras)==1,
            "原文补条没有形成预期的小反例")
    controls = [smaller,lung,{51025,-23872},{51045,-23872},shape,{5721,5727}]
    for mask,cut in ((weak,False),(weak|{"暑温自注","肺热头痛"},True)):
        models = t.direct(mask,controls,True)["model"]
        require([not m for m in models]==[cut,cut,False,False,False,False] and
                all((23872 in m)==cut for m in models[-2:]),"自注与原观察错接")
    print("强端另试至少一候")
    t.options(spleen)
    return lo&set(old)


def reading_impact(t, low):
    """同一批跨读法反例，回到两张各自固定的全规范表上重验。"""
    from unified_reading import build
    reading = build(t.g)
    new = reading["table"]
    require(reading["fixed"] == t.fixed and reading["shared"] == t.shared and
            reading["topic"] == PERSON, "两表的公共量或受诊者不同")
    cases = t.project(low)
    prior = {frozenset(xs): path for xs,path,_ in rows(t.baseline)}
    # 第234条的24组另有发热。两张整表都沿原式，允许在保留发热时重放原路径。
    paths = {s: prior[s if s in prior else s-{34120}] for s in cases}
    used = {j for path in paths.values() for j in path}
    require(not used.intersection(reading["changed"]) and
            all(new["program"]["laws"][j] == t.original["laws"][j] for j in used) and
            all(frozenset() in t.conditions[s] for s in cases), "原反证路径或读法依赖已变")
    print("跨读法反例", len(cases), "其中补发热", len(cases-prior.keys()), "共用原律", len(used))

    def replay(table, bound, prune=False):
        p = table["program"]
        on = [j for j in table["profiles"]["joint"]["active"] if not (prune and j==27001)]
        enabled = set(on)
        domain = relevant(p["laws"],on)[0]
        require(all(s <= domain and legal(p["atoms"],s) for s in probes), "旧输入越出本表外给域")
        for s,path in paths.items():
            _trace(p["laws"],enabled,s,path)
        given = [sorted(s|bound|t.fixed) for s in probes]
        z = _solve(p,on,given)
        _audit(p,on,dict(z,inputs=given))
        require(not any(z["model"][:len(roots)]) and
                all(not m or legal(p["atoms"],m) and {x for x in m if abs(x) in t.shared}==t.fixed
                    for m in z["model"]), "旧反例失效或逐撤见证未通过")
        return {drops[b["input"]-len(roots)] for b in z["bad"] if b["input"]>=len(roots)}

    for bound in (set(),{PERSON}):
        roots = sorted(minimal_keys({s-bound for s in cases}),key=ordered_codes)
        drops = [(s,x) for s in roots for x in sorted(s)]
        probes = roots+[s-{x} for s,x in drops]
        a,b = replay(t.g,bound),replay(new,bound)
        require(b == replay(new,bound,True), "去掉27001后逐撤判定改变")
        for name,lost in (("原表",a),("合读",b)):
            print("固定受诊者" if bound else "原域",name,"仍拒",len(roots),
                  "其中极小",len(roots)-len({s for s,x in lost}),
                  "逐撤",len(drops),"可补",len(drops)-len(lost),
                  "仍拒时撤去的项",sorted(Counter(x for s,x in lost).items()))
        for s,x in drops:
            if ((s,x) in a) != ((s,x) in b):
                print("逐撤改判",ordered_codes(s),"撤",x,"合读可补" if (s,x) in a else "合读受阻")
    print("合读去掉27001后，上述输入及逐撤判定均未改变")


def texts():
    archive = DATA.parents[1]/"formal"/".lake"/"tmp"/"library"
    review = {
        "本草品彙精要": [(5227,"續集脈訣四言舉要卷下"), (5298,"故云無病病亦即愈"),
                         (5332,"脈之呻者痛也為彼診時有呻吟之聲")],
        "註解傷寒論": [(151,"陰陽相引則和。是欠者，無病也。"),(153,"呻，為呻吟之聲，身有所苦"),
                        (1198,"以微惡寒知表未解")],
        "醫宗金鑑·訂正仲景全書傷寒論註": [(352,"病勢欲傳也"),(2620,"診脈時，有呻吟病苦之聲"),
                            (826,"汗出多之下，當有「發熱」二字"),(2820,"汗出多，〖發熱〗，微惡寒者")],
        "金匱玉函經": [(366,"陽明病，其脈遲，汗出多而微惡寒者，表為末解")],
        "醫宗金鑑·訂正仲景全書金匱要略註": [(1192,"汗沾衣，色正黃如柏汁，謂汗出黏黃也。")],
        "金匱懸解": [(805,"泄而為汗，肌肉滋濕，汗色正黃。")],
        "類經": [(771,"善呻數欠，胃之郁也。")],
    }
    for book,anchors0 in review.items():
        lines = (archive/(book+".txt")).read_text(encoding="utf-8").splitlines()
        for i,needle in anchors0:
            require(needle in lines[i-1],("引文有变",book,i))
    print("本地书库复核",len(review),"书",sum(map(len,review.values())),"处")


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--row",type=int,help="查放宽规范后的原号，0 至 4815")
    parser.add_argument("--detail",action="store_true",help="打印所有同答类及最弱读法的原号、原句键和推论")
    parser.add_argument("--norms",action="store_true",help="重建任意规范开关所用的全部正向支持及两组保留规范的边界")
    parser.add_argument("--reading",action="store_true",help="按原表和联合释读重验170组共同反例，比较逐撤后的可补性")
    parser.add_argument("--texts",action="store_true",help="另用已留存的电子文本核对外书原文")
    parser.add_argument("--list",action="store_true",help="打印全部极小观察及解释支持，另列心、脾两组中的入选情况")
    args=parser.parse_args()
    if args.texts:
        texts()
    if args.row is not None:
        require(0<=args.row<4816,"原号越界")
    # 仅读全局表所需分区，不展开旧单书导出和数百万组历史归档。
    with DATA.open("rb") as f, mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ) as data:
        where = data.find(MARK)
        require(where>0 and data[-3:]==b'}}\n',"全局分区位置改变")
        t = Trial(joined(Sections(data,(),where+len(MARK),len(data)-2)))
        old = [frozenset(v) for v,_,_ in rows(t.baseline)]
        require(not any(set(t.address)&s for s in old),"旧题出现须定位的受事")
        t.exhaust()
        low = t.typed_mask(False,SPLEEN)
        heart,spleen = (t.typed_mask(True,key) for key in (HEART,SPLEEN))
        core = anchors(t,old,low,heart,spleen)
        if args.reading:
            reading_impact(t,low)
        groups = questions(t,old,core,args.detail)
        if args.list:
            h,s = t.project(heart),t.project(spleen)
            ids = {z:i for i,z in enumerate(old)}
            for obs in sorted(t.conditions,key=ordered_codes):
                for cond,path in t.conditions[obs].items():
                    print("支持",ids.get(obs,"其他"),obs in h,obs in s,
                          ordered_codes(obs),sorted(cond),path,sep="\t")
        for i,ids,terms in groups:
            for j in ids:
                if (args.detail and old[j] in core) or args.row==j:
                    xs,path,_ = rows(t.baseline)[j]
                    print("原号",j,"类",i,"输入",xs,"旧路径",path,"原出处",
                          [list(t.original["laws"][k][3]) for k in path],
                          "拒绝所需条件",sorted(sorted(k) for k in terms))
        t.actual()
        del t.g
    if args.norms:
        t.norm_supports()
        for label,mask in (("弱",low),("强",spleen)):
            print("同一外给所指下保留规范",label,flush=True)
            t.withdraw(mask,full=True)


if __name__=="__main__":
    main()
