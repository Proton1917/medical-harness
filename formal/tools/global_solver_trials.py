"""设例、推测和未采纳引述，仅作同一绑定上的条件试验。试算不改采纳表。
每个正负试验重新使用有据联合的全部生效律。未对齐的论元保留类型和原值，
此时只报告已对齐部分的投影，不从无关原子推出相容性。
"""
from collections import Counter, defaultdict
from itertools import product
import json

from global_closure import accepted, supports
from global_conflicts import legal
from global_ledger import require
from global_math import CONFIGS, freeze
from global_program import circumstances, content, ordered_codes, sign, TOPIC
import global_class_keys as classes
from global_replay import emit, invoke
from global_solver_options import search, _fan, _options

# 依据问答中明说的同一人、同一次观察归并。标识只定位出处，不用作医学对象。
SAME = {
    "SW12.42": "同一问例的气拒于内、形施于外诸项。",
    "SW29.13": "同一足阳明脉病者，闻木音与钟鼓的反应分记。",
    "SW31.31": "同一温病例的四项表现，送入下文阴阳交的判定条件。",
    "SW39.24": "胸胁支满一例同给。下文血枯问答对清液与唾血、四肢清与目眩各合列一项。",
    "SW75.22": "雷公所举一人的各症及诊脉，浮弦与按之石坚保留各自部位。",
    "LS26.8": "同一次周痹问例。保留上下移痛及未及治已止的顺序。",
    "SH02.4": "同一病家的发热、身疼、自卧之述。师到所诊另给。",
    "SH02.5": "同一病人自述腹内卒痛、自坐。师到所诊另给。",
    "JG12B.41": "第 12.31 条同一瘦人，水与五苓散分别保留判断和用方语气。",
}
# 仅限上述问例和紧邻答语。列明省称对应，禁止依此全局替换词义。
ANSWERS = {
    "SW31.31": ("SW31.32@1", ["汗出辄热", "脉躁疾不为汗衰", "狂言", "不能食"]),
    "SW39.24": ("SW39.25@1", ["有病胸胁支满","妨于食","病至则先闻腥臊臭","出清液",
                              "先唾血","四肢清","目眩时时","前后血病"]),
    "SH02.4": ("SH02.4@8", ["发热", "身疼", "自卧"]),
    "SH02.5": ("SH02.5@3", ["腹内卒痛", "自坐"]),
    "JG22.18": ("JG22.18@9", ["五十岁左右","下血数十日不止","暮即发热","少腹里急",
                              "腹满","手掌烦热","唇口干燥"]),
}
# 下列对照明确另外添加后文所需条件，不用病者身份把缺项自动补齐。
FOLLOW = {
    "JG14B.30@2": ["JG14B.30@3"],
    "JG15.28@2": ["JG15.28@3", "JG15.28@4"],
    "JG17B.6@2": ["JG17B.6@3"],
    "JG20.2@10": ["JG20.2@11", "JG20.2@12"],
    "JG20.8@4": ["JG20.8@5"],
    "JG21.11@2": ["JG21.11@3", "JG21.11@4"],
}


def _mode(c):
    return c["use"][CONFIGS.index("joint")] if isinstance(c["use"], list) else c["use"]


def _inventory(research, citations):
    return {x["id"]: x for loc in research["locations"] for x in loc["items"]
            if x["mode"] in ("设例", "推测") or _mode(citations[x["id"]]) == "quotation"}


class _Plan:
    def __init__(self, research, forms, citations, parameters, program, profiles):
        self.forms, self.cites, self.params = forms, citations, parameters
        self.terms = program["atoms"]
        self.ids = {freeze(t): i for i, t in enumerate(self.terms) if i}
        self.laws = program["laws"]
        self.active = set(profiles["joint"]["active"])
        self.original = _inventory(research, citations)
        self.index = {k: {"mode": x["mode"], "use": _mode(citations[k]), "trials": []}
                      for k, x in self.original.items()}
        self.years = _legacy_years(research,self.original)
        self.rows, self.probes = [], {}

    def form(self, k):
        return self.params.get(k, {}).get("selected", self.forms[self.cites[k]["formula"]])

    def public(self, key):
        js = [j for j in self.cites[key]["laws"] if j in self.active and
              self.laws[j][2] in ("direct", "record", "existence")]
        require(len(js) == 1, ("问答分支未唯一对应", key, js))
        return self.laws[js[0]][:2]

    def probe(self, labels):
        ordered = ordered_codes(labels)
        return self.probes.setdefault(ordered, len(self.probes))

    def resolve(self, literals):
        ids, missing = [], []
        for term, positive in literals:
            n = self.ids.get(freeze(term))
            if n is None:
                missing.append([term, positive])
            else:
                ids.append(n if positive else -n)
        return list(ordered_codes(ids)), missing

    def add(self, keys, scope, inputs, targets=(), **meta):
        ks = list(dict.fromkeys(keys))
        needs, goals = list(ordered_codes(inputs)), list(ordered_codes(targets))
        row = dict(sources=ks, scope=scope, inputs=needs, targets=goals, **meta)
        if not needs:
            row["limit"] = "没有可对齐的主体或条件，不能从空输入试推本项。"
        elif not legal(self.terms, set(needs)):
            row["limit"] = "所列输入同给违反单次绑定的肯否、时间或方次要求。"
        else:
            row["base"] = self.probe(needs)
            if goals:
                row["together"] = self.probe([*needs, *goals])
                row["sides"] = [[self.probe([*needs, a]),self.probe([*needs, -a])] for a in goals]
            if row.get("missing_inputs") or row.get("missing_targets"):
                row["limit"] = "仅检验已对齐的投影，未对齐的条件或目标列在本项，不能据此判定整句。"
        if "SH06A.43@3" in ks and "base" in row:
            row["drop_inputs"] = [[a,self.probe(set(needs)-{a})] for a in needs]
        for k in ks:
            self.index[k]["trials"].append(len(self.rows))
        self.rows.append(row)

    def pulse(self, keys):
        # 五个脉例有同一组观察项及各自明否分支。“无是”不能由漏记获得。
        pos = next(k for k in keys if self.form(k)["predicate"] == "diagnosis")
        neg = next(k for k in self.cites[pos]["joint"] if self.form(k)["mode"] == "否定")
        fp, fn = self.form(pos), self.form(neg)
        signs = [self.form(k)["object"][1] for k in keys if k != pos]
        require(signs == fp["args"]["required_signs"] == fn["args"]["required_signs"] and
                fp["args"]["present"] and not fn["args"]["present"], pos)
        absent, denied = self.public(neg)
        seen, miss = self.resolve(circumstances(pos,fp)[0])
        need, rem = self.resolve([(classes.observation(pos,t),True) if classes.observation(pos,t)
                                 else sign(t) for t in signs])
        target, unknown = self.resolve([(content(pos,dict(fp,strength="actual")),True)])
        common = set(seen) - set(need)
        require(not miss and not rem and not unknown and target == [-denied] and
                common.union(-a for a in need) == set(absent) and len(need) == len(signs), pos)
        ref = dict(counterpart=neg, exam=fp["args"]["pulse_of"])
        self.add(keys, "同诊诸证全给，只在假设脉例内试验肯定归属。", seen, target, **ref)
        self.add(keys, "同诊观察俱全，未采用十六难假令，另核是否仍能强制归属。",
                 set(seen)-{self.ids[classes.NJ_CONTEXT]},target,without_example=True,**ref)
        self.add(keys, "同诊诸证逐一明否，核对已生效的无是分支。", absent, target, **ref)
        for a in need:
            self.add(keys, "同诊只撤去一项。缺证不补成明否。", set(seen)-{a}, target, omitted=a, **ref)

    def route(self, keys):
        steps = [self.form(k)["args"] for k in keys]
        kind = steps[0]["path_kind"]
        path = [steps[0]["from_site"]] + [v["to_site"] for v in steps]
        require(len(steps) == 5 and path[0] == path[-1] == "心" and len(set(path[:5])) == 5 and
                all(v["from_site"] == path[i] and v["transition"] == i+1 and v["path_kind"] == kind
                    for i,v in enumerate(steps)), keys)
        route, outcome = {"overcomes":("NJ53.3@1","NJ53.3@10"),
                          "nourishes":("NJ53.3@3","NJ53.3@17")}[kind]
        start, direction = self.public(route)
        extra, result = self.public(outcome)
        require(set(start) <= set(extra) and (len(extra)>len(start)) == (kind=="overcomes"), outcome)
        ref = dict(path=path, path_kind=kind, compare=[route,outcome])
        self.add(keys, "两路各保留五次明载传递。按本难所指传法对读，重返心不替代再伤条件。",
                 start, [direction,result], **ref)
        if kind == "overcomes":
            self.add(keys, "另给采用读法的一脏不堪再伤。由起点和五条边不能推出这项条件。",
                     extra, [direction,result], added=list(set(extra)-set(start)), **ref)

    def answer(self, line, keys):
        target, expected = ANSWERS[line]
        require([self.form(k)["object"][1] for k in keys] == expected, (line, "问例项目变化"))
        body, head = self.public(target)
        if line == "JG22.18":
            basis = "同一问者所举妇人，按本条年五十所、暮热及下血读法对读。只试给定事实。"
            replies = [f"JG22.18@{n}" for n in range(9,13)]
        else:
            basis = SAME[line]
            replies = [target]
        goals = [self.public(k)[1] for k in replies]
        if line.startswith("SH"):
            missing = [a for a in body if self.terms[abs(a)][0]=="time" or
                       self.terms[abs(a)][1] in ("诊得沉迟","脉浮大")]
            require(len(missing)==2, line)
            self.add(keys, basis + "仅按病家原述，不给师到及诊脉。首例沿用答辞的病家称表病。",
                     set(body)-set(missing), [head], compare=replies, omitted=missing)
        self.add(keys, basis + "按答辞所列全部条件试验。", body, goals, compare=replies)
        for a in body:
            self.add(keys, "同一问答从完整前件撤去一项，不改成否定。", set(body)-{a},
                     goals, compare=replies, omitted=a)
        if line == "JG22.18":
            rx = "JG22.18@13"
            all_needs, prescription = self.public(rx)
            self.add(keys, "只给问中症候，不把回答中的既往与病因当作新增观察。",
                     body, [prescription], compare=[rx])
            self.add(keys, "另给曾经半产及少腹瘀血不去，核对温经汤条件。",
                     all_needs, [prescription], compare=[rx], added=sorted(set(all_needs)-set(body)))

    def alternating(self, k):
        # 五十八难的汗与下是比较处置，不能把四个结局压成同一人同一时点。
        n = int(k.split("@")[1])
        name = "NJ57.9@" + str(n)
        need, goal = self.public(name)
        base, missing = self.resolve([(TOPIC,True),sign("汗出" if n in (1,3) else "下之")])
        require(not missing and set(base) < set(need), k)
        self.add([k], "只给本次汗或下，不猜阴阳盛虚。下之死与答辞即死仅在本支对读。",
                 base, [goal], compare=[name])
        self.add([k], "另给答辞所列阴阳盛虚，只比较同支所述结局，不合并两类病者。",
                 need, [goal], compare=[name], added=sorted(set(need)-set(base)))

    def counts(self, keys):
        # 十四难的三至至六至，不额外猜测脉形。二至另需不大不小才作平。
        targets = {1:["NJ14.10@1"], 2:["NJ14.9@1"],
                   3:["NJ14.9@"+str(n) for n in range(2,7)],
                   4:["NJ14.9@"+str(n) for n in range(7,12)],
                   5:["NJ14.9@"+str(n) for n in range(12,17)],
                   6:["NJ14.9@"+str(n) for n in range(17,20)]}
        slow = {}
        for k in keys:
            a = self.form(k)["args"]
            if "exhale" not in a:
                slow[a["phase"]] = k
                continue
            n = a["exhale"]
            require(n == a["inhale"], k)
            primary = self.public(targets[n][0])[0]
            plain = [x for x in primary if self.terms[abs(x)] != ["observed","不大不小"]
                     and self.terms[abs(x)] != ("observed","不大不小")]
            for answer in targets[n]:
                body, goal = self.public(answer)
                require(set(plain) <= set(body), answer)
                self.add([k],"同次呼吸各计所列至数，不兼取其他次数，不猜脉形。",
                         plain,[goal],compare=[answer],exhale=n,inhale=n)
                if set(body) != set(plain):
                    self.add([k],"另给答辞脉形，沉细与浮大、前大与前小分例。",
                             body,[goal],compare=[answer],added=sorted(set(body)-set(plain)))
        body,goal = self.public("NJ14.10@4")
        self.add([slow["expire"],slow["inspire"]],"再呼一至、再吸一至两项同给，依采用读法。",
                 body,[goal],compare=["NJ14.10@4"])
        self.ordinary([slow["cycle"]],"底本括注再呼再吸共一至，不能代替分别计数的采用读法。")

    def ordinary(self, keys, scope):
        # 先做明列分支的笛卡儿积。析取后件只逐候选试验，不强制全部同给。
        branches, variants = [], []
        for k in keys:
            f = self.form(k)
            branches.append(circumstances(k,f))
            choice = f["args"].get("choice_op")
            variants.append(f["args"]["alternatives"] if choice else [None])
        for bodies in product(*branches):
            for alternatives in product(*variants):
                terms = [term for branch in bodies for term in branch]
                claims = []
                for k, value in zip(keys, alternatives):
                    f = self.form(k)
                    if value is not None:
                        f = dict(f,object=[f["object"][0],value])
                    if f["mode"] == "设例":
                        if f["relation"] in ("外证","内证","病候","表现","条件","脉象"):
                            terms.append(sign(f["object"][1],subject=f["subject"][1]))
                            continue
                        # 同一具体绑定中试验所设结果，不能增加一般规则。
                        f = dict(f, strength="actual")
                    claims.append((content(k,f),f["mode"]!="否定"))
                inputs, mi = self.resolve(terms)
                targets, mt = self.resolve(claims)
                extra = {"direct_input_check": _local_guard(terms),
                         "direct_combination_check": _local_guard([*terms,*claims])}
                if mi:extra["missing_inputs"] = mi
                if mt:extra["missing_targets"] = mt
                if any(alternatives):extra["alternative"] = list(alternatives)
                self.add(keys,scope,inputs,targets,**extra)

    def collect(self):
        examples = defaultdict(list)
        for k,x in self.original.items():
            if x["mode"] == "设例":
                examples[k.split("@")[0]].append(k)
        for line, keys in examples.items():
            if line == "NJ14.8":
                self.counts(keys)
            elif line in ANSWERS:
                self.answer(line,keys)
            elif line in SAME:
                self.ordinary(keys,SAME[line])
        for k, it in self.original.items():
            if self.index[k]["trials"]:
                continue
            cite = self.cites[k]
            ks = [x for x in cite.get("joint",[k]) if x in self.original and
                  _mode(self.cites[x]) == _mode(cite)]
            if k.startswith("NJ16.") and len(ks)>1:
                self.pulse(ks)
            elif k.startswith("NJ53.") and cite["role"]=="step":
                self.route(ks)
            elif k.startswith("NJ57.8@"):
                self.alternating(k)
            elif k.startswith("JG22.18@"):
                self.answer("JG22.18",ks)
            elif k in FOLLOW:
                terms = circumstances(k,self.form(k))[0]
                values = ["妊娠","腹中痛"] if k=="JG20.8@4" else [self.form(k)["object"][1]]
                for reply in FOLLOW[k]:
                    evidence=[(where,True) if (where:=classes.observation(reply,v)) else sign(v)
                              for v in values]
                    supplied, missing = self.resolve([*terms,*evidence])
                    require(not missing,k)
                    body, head = self.public(reply)
                    require(set(supplied)<=set(body),(k,reply))
                    self.add([k],"只给假令条件，未另给前文病候、时序或诊断。",supplied,[head],compare=[reply])
                    if set(supplied)<set(body):
                        self.add([k],"另给答辞仍需的全部前件，不从假令条件推得其余项。",
                                 body,[head],compare=[reply],added=sorted(set(body)-set(supplied)))
            elif _mode(cite)=="necessary_forecast":
                body,head = self.public(k)
                self.add([k],"此项在联合配置已作带必字的预见。试其前件，不检验是否实际兑现。",
                         body,[head],compare=[k])
            else:
                if k.startswith("NJ48.14@") and self.form(k)["when"] in (["and","虚"],["and","实"]):
                    root = self.cites["NJ48.14@1"]["joint"]
                    self.ordinary([*root,k],"心病饮食劳倦同例，虚和实分开，不能把欲食与不欲食同给。")
                elif k=="NJ48.16@13":
                    self.ordinary([*self.cites["NJ48.16@1"]["joint"],k],"心病伤寒同例，甚时另见喘咳。")
                else:
                    scope = {"quotation":"只试引述者本项语气，条件、例外与对象取本项，不作作者采纳。",
                             "conjecture":"只试所述可能或预期，不把它改为已发生。",
                             "example":"只在本例的条件下假设所列观察或结果，不推广为一般规律。"}
                    text = scope[_mode(cite)]
                    line = k.split("@")[0]
                    if line in ("SW39.7","SW42.3","LS50.2","NJ14.8","NJ16.27","LS15.16"):
                        text += "各候选分开试算，不据并列假定可共存或互斥。"
                    if line.startswith(("SW72.","SW73.")):
                        text += "仅取该岁该支的明列条件，迟速、天地上下分开，不代替岁运历算。"
                    if len(ks)>1:text += "按已有联合分项绑定同一实例。"
                    if not ks:
                        ks=[k]
                    self.ordinary(ks,text)
        require(all(row["trials"] for row in self.index.values()),"试验分项无去向")
        return dict(items=self.index,trials=self.rows,inputs=[list(xs) for xs in self.probes],
                    year_trials=self.years)



def _legacy_years(research, source):
    """按两个旧课题各自的年例前件重放，两个时间候选不作同时发生的事实。"""
    findings = {x["id"]:x for study in research["studies"] for x in study["findings"]}
    positions = {item["id"]:loc["line"] for loc in research["locations"]
                 for item in loc["items"] if loc["batch"] in ("SW72","SW73")}
    groups = defaultdict(list)
    for k,x in source.items():
        if k in positions and x["mode"]=="设例":
            groups[k.split(".")[0],x["subject"][:2]].append(k)
    out = []
    for (batch,year),keys in groups.items():
        q = "SW72.examples" if batch=="SW72" else "SW73.years"
        table = findings[q]["data"]["条件与对照"]["条件表"]
        def terms(row):
            return {(x["角色"],x["显示名"]) for x in row["前提"]}
        def matches(facts):
            return [i for i,row in enumerate(table) if terms(row) <= facts]
        lines = {positions[k] for k in keys}
        # 壬午段有“壬未”异文，旧表用例名而非已核定的年位。
        def mark(role,x):
            return (role=="时点" and x==year) or (year=="壬午" and x=="壬午例")
        ids = [i for i,row in enumerate(table) if row["行"] in lines and
               (batch=="SW72" or any(mark(*pair) for pair in terms(row)))]
        require(ids and len(lines)==1,(q,year))
        tests=[]
        for i in ids:
            facts = terms(table[i])
            selected = matches(facts)
            removed = [matches(facts-{(t["角色"],t["显示名"])}) for t in table[i]["前提"]]
            require(i in selected and all(i not in hit for hit in removed),(q,i))
            tests.append([i,selected,removed])
        time = {(role,x) for i in ids for role,x in terms(table[i]) if mark(role,x)}
        require(not matches(time),("单凭岁名越界",year))
        out.append(dict(year=year,study=q,sources=keys,branches=tests,
                        scope="同年上下条件各按旧表核对，仅列可适用候选。年份单给不触发，早晚不合为一次发生。"))
    return out


def _local_guard(terms):
    """附带未对齐项时，仍核对整份假设内是否直含正反、时序或不同方次。"""
    values = {freeze(x):v for x,v in terms}
    if any(values[freeze(x)] != v for x,v in terms):
        return False
    # 临时位置只用于本次有限合取，保持原有类型和全部实参。
    return legal([None,*values],{i if b else -i for i,b in enumerate(values.values(),1)})


def _solve(program, active, inputs, profile="joint"):
    laws = program["laws"]
    live, _, errors = supports(laws,active,inputs)
    models = [set() for _ in inputs]
    fan = _fan(laws,active)
    choices = _options(program,profile,active,None)[0]
    for a, indices in live.items():
        for i in indices:
            if i not in errors:
                models[i].add(a)
    for i,m in enumerate(models):
        if i not in errors:
            expanded = search(laws,fan,choices,m)
            require(expanded is not None, ("试验析取无可核验见证",i))
            models[i] = sorted(expanded)
        else:
            models[i] = []
    return dict(model=models,bad=[dict(input=i,**e) for i,e in sorted(errors.items())])


def _analysis(plan):
    failed = {b["input"] for b in plan["bad"]}
    results = []
    for row in plan["trials"]:
        if "base" not in row:
            results.append(dict(status="未对齐"))
        elif row["base"] in failed:
            results.append(dict(status="输入冲突"))
        elif "sides" not in row:
            results.append(dict(status="仅条件有模型"))
        else:
            sides = []
            for yes,no in row["sides"]:
                require(yes not in failed or no not in failed, "相容前件下两侧均失败，需另查双向排除")
                sides.append("试加目标冲突" if yes in failed else
                             "试加明否冲突" if no in failed else "两侧均有模型")
            results.append(dict(status="同给冲突" if row["together"] in failed else "同给有模型",sides=sides))
    coverage = Counter()
    for entry in plan["items"].values():
        rows = [plan["trials"][i] for i in entry["trials"]]
        scope = ("全对齐" if all("limit" not in r for r in rows) else
                 "部分对齐" if any("base" in r for r in rows) else "未对齐")
        coverage[scope] += 1
    return dict(results=results,summary=dict(items=len(plan["items"]),
        uses=dict(Counter(entry["use"] for entry in plan["items"].values())),
        coverage=dict(coverage),trials=len(results),tests=len(plan["inputs"]),
        conflicting=len(failed),models=len(plan["inputs"])-len(failed),
        outcomes=dict(Counter(o["status"] for o in results))))


def build(research,forms,citations,parameters,program,profiles):
    plan = _Plan(research,forms,citations,parameters,program,profiles).collect()
    plan.update(_solve(program,profiles["joint"]["active"],plan["inputs"]))
    plan.update(_analysis(plan))
    plan["counterfactual"] = _counterfactual(program,profiles["joint"]["active"],plan)
    plan.update(profile="joint",
        scope="仅在同一绑定上试加观察、引述或推测。不改采纳表，不从一例推出普遍规律。"
              "未对齐时只检验与公共表相同的部分。试加明否指对同一语气取反，未提不算否定。",
        proofs=["MedicalHarness.Global.Solver.Trials."+key for key in
                ("projection","two_models","signed_conflict","same_case","path_choice","pulse_gap")])
    return plan


def _audit(program, active, plan, profile="joint"):
    laws = program["laws"]
    models, inputs = plan["model"],plan["inputs"]
    require(len(models)==len(inputs),"试验见证计数")
    active_set = set(active)
    failed=set()
    for row in plan["bad"]:
        i = row["input"]
        require(type(i) is int and 0<=i<len(inputs) and i not in failed and not models[i] and
                row["reason"], "重复反证或冲突仍附模型")
        failed.add(i)
        known = set(inputs[i])
        for j in row["derivation"]:
            require(j in active_set and known.issuperset(laws[j][0]) and laws[j][1],
                    ("反证使用不成立前件", i, j))
            known.add(laws[j][1])
        for mode,value in row["reason"]:
            if mode=="denial":
                require(value in active_set and not laws[value][1] and known.issuperset(laws[value][0]),
                        ("未满足拒绝律",i))
            else:
                require(mode=="opposite" and value in known and -value in known,("没有相反判断",i))
    column=defaultdict(set)
    for i,(facts,model) in enumerate(zip(inputs,models)):
        if i in failed:
            continue
        vals=set(model)
        require(sorted(vals)==model and vals.issuperset(facts) and
                all(type(a) is int and 0<abs(a)<len(program["atoms"]) and -a not in vals for a in model),
                ("试验见证丢失条件或有相反判断",i))
        for a in model:column[a].add(i)
    for j in active:
        need,head=laws[j][:2]
        require(need and set.intersection(*(column[a] for a in need))<=column[head],
                ("试验见证不满足生效规则",j))
    for opt in _options(program,profile,active,None)[0].values():
        require(column[opt["trigger"]] <= set().union(*(column[a] - column[b] for a,b in opt["members"])),
                ("试算未完成真析取",opt["source"]))


def verify(g,research):
    p, plan = g["program"],g["hypotheses"]
    active = list(accepted(p["laws"],"joint"))
    require(g["profiles"]["joint"]["active"] == active and plan["profile"]=="joint","假设配置不符")
    source = _Plan(research,g["formulae"],g["citations"],g["parameters"],p,g["profiles"]).collect()
    for k,expected in {**source,**_analysis(plan)}.items():
        require(json.dumps(plan[k],ensure_ascii=False,sort_keys=True) ==
                json.dumps(expected,ensure_ascii=False,sort_keys=True), ("条件试验错接",k))
    _audit(p,active,plan)
    _verify_counterfactual(p,active,plan)
    return plan["summary"]


def replay(g):
    """复用已证明的稀疏回代与有向反证重放。"""
    plan = g["hypotheses"]
    program = dict(g["program"],inputs=plan["inputs"])
    assignment = dict(active=g["profiles"]["joint"]["active"],model=plan["model"],bad=plan["bad"])
    ext = plan["counterfactual"]
    extended,rows = _extended(g["program"],assignment["active"],ext)
    second = dict(active=rows,model=ext["model"],bad=ext["bad"])
    data = emit([(program, assignment, None),(extended, second, None)])
    print(invoke(["--run","Replay.lean"],data,2),flush=True)


def controls(g,research):
    """正反均在同一生效表上试验。仅篡改内存中的引用、前件和证书，不改事实表。"""
    from controls import reject
    from copy import deepcopy

    plan = g["hypotheses"]
    _negative_counterfactual(g)
    trials = plan["trials"]
    result = plan["results"]
    pulses = [i for i,x in enumerate(trials) if "exam" in x]
    require(len({trials[i]["exam"] for i in pulses}) == 5, "未覆盖五种假脉")
    for i in pulses:
        row = trials[i]
        negative = any(x<0 for x in row["inputs"])
        # 有些原词本身含否定词，方向由诊断分支的全组同给判断复核。
        if row["scope"].startswith("同诊诸证逐一明否"):
            require(negative and result[i]["sides"] == ["试加目标冲突"],"逐项明否仍可同给")
        elif row["scope"].startswith("同诊诸证全给"):
            require(result[i]["sides"]==["试加明否冲突"],"假令域内已给齐仍无肯定归属")
        else:
            require(result[i]["sides"] == ["两侧均有模型"],"设例被误作公理或遗漏项被否定")
    routes = [i for i,x in enumerate(trials) if "path" in x]
    require(len(routes)==3 and {trials[i]["path"][1] for i in routes} == {"肺","脾"}, "两条传路合并")
    a,b = [i for i in routes if trials[i]["path_kind"]=="overcomes"]
    require("两侧均有模型" in result[a]["sides"] and
            all(x=="试加明否冲突" for x in result[b]["sides"]), "再伤前提被省略")
    for field,index,change,label in [
            ("trials",pulses[0],lambda row: row["inputs"].pop(),"同诊撤证仍作完整输入"),
            ("trials",a,lambda row: row["path"].__setitem__(1,"脾"),"对调首传"),
            ("trials",b,lambda row: row["sources"].pop(),"删去同组证据"),
            ("year_trials",0,lambda row: row["branches"].pop(),"漏失守年例条件")]:
        records = list(plan[field])
        records[index] = deepcopy(records[index])
        change(records[index])
        reject(lambda: verify(dict(g,hypotheses=dict(plan,**{field:records})),research), label)
    missing = list(plan["model"])
    i = next(i for i,x in enumerate(missing) if x)
    missing[i] = []
    reject(lambda: _audit(g["program"],g["profiles"]["joint"]["active"],dict(plan,model=missing)),
           "空模型")


def _expand(program, active, plan):
    """只在本次反事实试验使用扩展表。保留原编号，新增部分同样按完整实参去重。"""
    from global_program import Table
    t = Table()
    t.atoms = list(program["atoms"])
    t.names = {freeze(x):i for i,x in enumerate(t.atoms) if i}
    require(len(t.names)==len(t.atoms)-1,"公共原子重号")
    first = len(t.atoms)
    probes, rows, contrasts = {}, [], {}

    def probe(labels):
        key = ordered_codes(labels)
        return probes.setdefault(key,len(probes))

    for src in plan["trials"]:
        needs = ordered_codes([*src["inputs"],
            *(t.code(x,v) for x,v in src.get("missing_inputs",()))])
        goals = ordered_codes([*src["targets"],
            *(t.code(x,v) for x,v in src.get("missing_targets",()))])
        require(needs,"无输入的假说")
        record = dict(inputs=list(needs),targets=list(goals),base=probe(needs),
                      together=probe([*needs,*goals]),
                      sides=[[probe([*needs,g]),probe([*needs,-g])] for g in goals])
        rows.append(record)
    # JSON 读回的嵌套数组须在构造反面元组前递归恢复成原参数序列。
    t.atoms = [freeze(x) for x in t.atoms]
    used = len(t.atoms)
    # 对照的反面只在测试中给出。先登记真实材料，再补对照项，以便单独计数。
    tested = set()
    for i,row in enumerate(rows):
        for a in [*row["inputs"],*row["targets"]]:
            # 每种实际用到的关系取一个明示正反对照。其余逐项在模型中核对。
            tag = t.atoms[abs(a)][0]
            if tag not in tested:
                tested.add(tag)
                pair = ordered_codes([a,-a])
                contrasts[pair] = dict(kind="正反",at=i,pair=list(pair),combined=probe(pair),
                                       singles=[probe([term]) for term in pair])
            if a < 0:
                continue
            x = t.atoms[a]
            peers = []
            if x[0]=="before":
                peers.append(("反序", t.code(("before",x[2],x[1]))))
            elif x[0]=="forbidden":
                peers.extend([("宜禁",t.code(("advised",*x[1:]))),
                              ("可禁",t.code(("permitted",*x[1:])))])
            elif x[0] in ("advised","permitted"):
                peers.append(("宜禁" if x[0]=="advised" else "可禁",t.code(("forbidden",*x[1:]))))
            for kind,b in peers:
                pair=ordered_codes([a,b])
                if pair not in contrasts:
                    contrasts[pair]=dict(kind=kind,at=i,pair=list(pair),combined=probe(pair),
                                         singles=[probe([term]) for term in pair])
    # 直接复用主表原则，不能因为某个对象只在试验出现而跳过同次排除。
    t.principles()
    old = {ordered_codes(program["laws"][j][0]) for j in active if not program["laws"][j][1]}
    extra = [[*r,t.sources[i]] for i,r in enumerate(t.rules) if ordered_codes(r[0]) not in old]
    return dict(first_atom=first,first_law=len(program["laws"]),first_control=used,
                atoms=t.atoms[first:],laws=extra,trials=rows,inputs=[list(v) for v in probes],
                contrasts=list(contrasts.values()))


def _extended(program, active, ext):
    rules = [*program["laws"],*ext["laws"]]
    p = dict(program, atoms=[*program["atoms"],*ext["atoms"]], laws=rules, inputs=ext["inputs"])
    selected = [*active,*range(len(program["laws"]),len(rules))]
    return p,selected


def _contacts(program, active, plan, ext):
    """区分共同符号、真实触发和试加目标后新增的后继。只对既有律计联结。"""
    from global_closure import consequences
    laws = program["laws"]
    _,hits,_ = consequences(laws,active,ext["inputs"])
    uses = defaultdict(list)
    for j in active:
        for i in hits[j]:
            uses[i].append(j)
    premises = {x for j in active for x in laws[j][0]}
    conclusions = {laws[j][1] for j in active if laws[j][1]}
    shared = {abs(x) for x in premises | conclusions}
    errors = {e["input"] for e in ext["bad"]}
    links=[]
    for row in ext["trials"]:
        a, b = row["base"],row["together"]
        common = [x for x in row["inputs"] if abs(x) in shared]
        goals = [x for x in row["targets"] if abs(x) in shared]
        before, after = uses[a],uses[b]
        change = sorted(set(after)-set(before))
        # 只有作用于相同目标或改变后继的联结才据此比较目标。
        touched = [j for j in before if abs(laws[j][1]) in {abs(y) for y in goals}]
        if touched or change or (not row["targets"] and before) or a in errors:
            scope = "共享输入或后继"
        elif common or goals:
            scope = "纯条件并存"
        else:
            scope = "无进一步联结"
        sides = []
        for yes,no in row["sides"]:
            sides.append("前件冲突" if a in errors else
                "两侧受阻" if yes in errors and no in errors else
                "目标受阻" if yes in errors else "明否受阻" if no in errors else "两侧均有模型")
        links.append(dict(scope=scope,shared_inputs=common,shared_targets=goals,
                          same_premises=[x for x in common if x in premises],
                          opposite_premises=[x for x in common if -x in premises],
                          same_conclusions=[x for x in goals if x in conclusions],
                          opposite_conclusions=[x for x in goals if -x in conclusions],
                          fired=before,target_rules=touched,successors=change,sides=sides,
                          status="前件冲突" if a in errors else "同给冲突" if b in errors else "有模型"))
    scopes = {k:sorted({links[j]["scope"] for j in ref["trials"]}) for k,ref in plan["items"].items()}
    total = Counter()
    for k,indices in plan["items"].items():
        for label in scopes[k]:
            total[indices["use"],label]+=1
    by_use = {role:{label:count for (group,label),count in total.items() if group==role}
              for role in sorted({k for k,label in total})}
    for row in ext["contrasts"]:
        require(row["combined"] in errors and not errors.intersection(row["singles"]),
                ("对照未通过",row))
    return dict(links=links,items=scopes,
                summary=dict(items=len(scopes),trials=len(links),tests=len(ext["inputs"]),
                    typed_terms=ext["first_control"]-ext["first_atom"],
                    control_terms=len(ext["atoms"])+ext["first_atom"]-ext["first_control"],
                    extra_constraints=len(ext["laws"]),
                    scope_counts=dict(Counter(x["scope"] for x in links)),item_scopes=by_use,
                    statuses=dict(Counter(x["status"] for x in links)),
                    contrasts=dict(Counter(row["kind"] for row in ext["contrasts"])),
                    models=len(ext["model"])-len(errors),conflicting=len(errors)))


def _counterfactual(program, active, plan):
    ext = _expand(program,active,plan)
    p,selected = _extended(program,active,ext)
    ext.update(_solve(p,selected,ext["inputs"]))
    ext.update(_contacts(program,active,plan,ext))
    ext["scope"] = ("只在同一试验中假设所列有类型条件及目标，原有语气不变。"
        "旧表已触及目标、试加后有新后继或单纯观察触发旧律的，列为共享输入或后继。"
        "有共同参数而未形成上述联系，列为纯条件并存。其余没有进一步联结。"
        "多情景材料的范围可重叠。新增项与负对照均不进入有据联合主表。")
    return ext


def _check_expansion(program, active, plan, ext):
    """反向还原每个实参，按关系重建应有排斥表，不使用生成器的 Table.principles。"""
    base = len(program["atoms"])
    first = len(program["laws"])
    require(ext["first_atom"] == base and ext["first_law"] == first, "扩展编号覆盖正式表")
    terms = [freeze(a) for a in [*program["atoms"],*ext["atoms"]]]
    ids = {key:i for i,key in enumerate(terms)}
    require(len(terms)==len(ids) and terms[0] is None, "相同实参重复建号")
    require(len(plan["trials"]) == len(ext["trials"]), "反事实试验范围")
    used = set()
    for src,row in zip(plan["trials"],ext["trials"]):
        for field in ("inputs","targets"):
            actual = {(terms[abs(a)],a>0) for a in row[field]}
            expected = {(terms[abs(a)],a>0) for a in src[field]}
            expected.update((freeze(x),v) for x,v in src.get("missing_"+field,()))
            require(actual == expected and len(actual)==len(row[field]),"反事实试验丢失条件或私造命题")
            used.update(abs(a) for a in row[field] if abs(a)>=base)
    require(used==set(range(base,ext["first_control"])),"真实假设与对照混用")
    old = {frozenset(program["laws"][j][0]) for j in active if not program["laws"][j][1]}
    expected = {}
    for n,t in enumerate(terms[1:],1):
        if t[0] in ("permitted","advised"):
            k = ids.get(("forbidden", *t[1:]))
            reason = "norms"
        elif t[0]=="before":
            k = ids.get(("before",t[2],t[1]))
            reason = "strict_order"
        else:
            continue
        if k is not None and frozenset((k,n)) not in old:
            expected[frozenset((k,n))] = reason
    seen=set()
    for need,head,role,origin in ext["laws"]:
        key=frozenset(need)
        require(key in expected and key not in seen and role=="integrity" and head==0
                and origin=={expected[key]:15}, "试验规则越界或排除条件错接")
        seen.add(key)
    require(seen==set(expected),"新增同次宜禁或先后排斥缺项")


def _verify_counterfactual(program, active, plan):
    ext = plan["counterfactual"]
    _check_expansion(program,active,plan,ext)
    full, selected = _extended(program,active,ext)
    _audit(full,selected,ext)
    expected = _expand(program,active,plan)
    expected.update(_contacts(program,active,plan,ext))
    for k,v in expected.items():
        require(json.dumps(ext[k],ensure_ascii=False,sort_keys=True) ==
                json.dumps(v,ensure_ascii=False,sort_keys=True), ("反事实联结或编号不符",k))


def _negative_counterfactual(g):
    from controls import reject
    from copy import deepcopy
    p, active = g["program"], g["profiles"]["joint"]["active"]
    plan = g["hypotheses"]
    ext = plan["counterfactual"]
    split = dict(ext, atoms=[*ext["atoms"],ext["atoms"][0]])
    reject(lambda:_check_expansion(p,active,plan,split), "共用实参拆号")
    omitted = dict(ext,laws=ext["laws"][:-1])
    reject(lambda:_check_expansion(p,active,plan,omitted), "遗漏同次排斥")
    trials = list(ext["trials"])
    i = next(i for i,x in enumerate(trials) if any(abs(a)>=ext["first_atom"] for a in x["inputs"]))
    trials[i] = deepcopy(trials[i])
    trials[i]["inputs"] = [a for a in trials[i]["inputs"] if abs(a)<ext["first_atom"]]
    reject(lambda:_check_expansion(p,active,plan,dict(ext,trials=trials)), "遗漏未对齐的前件")
    full, selected = _extended(p,active,ext)
    for kind in ("正反","宜禁","可禁","反序"):
        row = next(r for r in ext["contrasts"] if r["kind"]==kind)
        j = row["combined"]
        model = list(ext["model"])
        model[j] = sorted(row["pair"])
        fake = dict(ext, model=model, bad=[b for b in ext["bad"] if b["input"]!=j])
        reject(lambda:_audit(full,selected,fake),"把"+kind+"同给的反证篡改为相容模型")
