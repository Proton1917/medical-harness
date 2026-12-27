"""只读七分书有据联合表。分离所指，按同一次同义试接正向关系，比较原前件和全部规定列。"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path

from global_clinical import _eligible, PRIMARY
from global_closure import accepted, consequences
from global_conflicts import legal, relevant
from global_document import load
from global_ledger import require
from global_math import BOOKS, freeze
from global_named import joined
from global_solver_labels import _profile, _verify_profile, rows
from global_solver_trials import _audit, _solve
from global_witness import expand
from unified_inference import Examiner, TOPIC
from unified_overlap import scopes, names, SIZE

ROOT = Path(__file__).resolve().parents[2]

# 旧坐标为索引，律号只供定位。共用的是“在某对象上观察某项”的原有关系。
# 按同诊、同部、同法的解释试验。没有任何一个键按书名、律号或预期结论生成。
# 有些词位仍有异读，尤其是颜色、脉位、虚者与程度。见正文的分组依据及限制。
READ = {
    40565: ("受邪", {"脾受肝之邪":"28985-28986 28990", "心本脏":"37664"}),
    42052: ("受伤", {"筋":"30180", "骨":"30183", "中焦":"46492 46494"}),
    3211: ("实", {"胃脉":"2073", "中焦病":"29067-29068", "数脉":"30713",
                   "膈间支饮":"32016"}),
    3213: ("虚", {"胃脉":"2074", "肝病":"2849-2851", "心病":"2862-2863",
                   "脾病":"2871-2874", "肺病":"2881-2883", "肾病":"2889-2892",
                   "五精所并":"2960-2964", "肾风":"3785-3786", "行针所治":"13077",
                   "中焦病":"29069", "数脉":"30712", "膈间支饮":"32015",
                   "受药者":"31658 36388 37552 39309-39310 40350-40351"}),
    6937: ("不可俯仰", {"腰":"4431 17087", "项":"17092"}),
    9051: ("不可屈伸", {"膝":"5688", "历节所痛之处":"30150 30197", "脚气所痛之处":"30199"}),
    9531: ("按之", {"寒湿所中":"6018-6019", "弦脉":"31581", "胁下痛处":"31813"}),
    26541: ("脉缓", {"皮脉形态":"18697-18698","诊脉":"22390 23659 24436 40016"}),
    31803: ("按之濡", {"沉脉":"22301", "肠痈腹诊":"33642-33643"}),
    7829: ("按不得", {"如颓土之脉":"4990", "厥头痛":"16966-16968"}),
    20449: ("不止", {"盛怒":"14436", "抽掣搐搦":"46367"}),
    20590: ("不通", {"脉口内关":"14527", "腹大满":"26860-26862", "服药后大便":"38042"}),
    30960: ("行迟", {"疟中气行":"21805-21806", "病人行走":"23915"}),
    6526: ("转", {"肝咳者转身":"4177", "邪":"21743-21744"}),
    6506: ("微", {"感寒":"4162", "气胜":"11350", "少阴所诊之脉":"27402-27403", "水停心下":"31858"}),
    7507: ("沉紧", {"冬诊右脉":"4816", "未限定左右的脉":"25318-25321 26126 26157 27303"}),
    7510: ("浮迟", {"冬诊左脉":"4817", "未限定左右的脉":"27025"}),
    22494: ("肿", {"手太阳之筋":"16006", "湿胜":"40480-40483"}),
    1476: ("寒", {"阴胜":"1009", "邪入脉":"3289", "痹所逢":"4633", "血气":"5975",
                 "枢中":"6274", "胜复":"11306", "理中汤所治":"28151 39795",
                 "大肠":"31801", "小肠":"31803-31804", "用药治则":"47119"}),
    6345: ("热", {"脾疟":"4063", "痹所逢":"4634", "胜复":"11307",
                 "热病患者":"16904-16907 16918-16919", "瘅疟":"29856", "肉极":"30347-30349",
                 "大肠":"31802", "小肠":"31805", "燥伤肺胃阴分":"37721", "产后":"45443",
                 "用药治则":"47120"}),
    8524: ("寒多", {"筋骨之间":"5372", "肠胃":"20228-20230", "霍乱":"28115 39725 53375",
                  "伤寒":"28557", "厚朴七物汤所治":"31366", "当归生姜羊肉汤所治":"31540",
                  "新产妇人":"34003"}),
    8526: ("热多", {"筋骨之间":"5373-5375", "肠胃":"20231", "霍乱":"28114 39726",
                  "脉厥":"28553-28555", "伤寒":"28558"}),
    9458: ("温", {"血气":"5976", "胜复":"11308", "厥逆":"16786"}),
    15930: ("清", {"胜复":"11309", "厥逆":"16784-16785"}),
    9491: ("满", {"俞会之阴":"5994", "行针所治":"13078", "膈上病痰":"31854"}),
    12761: ("病在上", {"上下取治":"8553 14268", "带下":"34238-34239"}),
    8163: ("血虚", {"肝":"46301", "病人":"5169 17937-17938 28515 45345-45346 45443 46498"}),
    1602: ("感", {"天邪":"1089", "水谷寒热":"1090", "地湿":"1091", "年忌":"19945-19946 19959"}),
    2401: ("色赤", {"诊色":"1562-1563 2062", "心色":"2899", "爪":"18716"}),
    2408: ("色白", {"诊色":"1566-1569", "肺色":"2904", "爪":"18717"}),
    2425: ("色黄", {"诊色":"1577-1578 2064", "脾色":"2909", "爪":"18713"}),
    2433: ("色黑", {"诊色":"1581 19210", "肾色":"2914", "爪":"18718"}),
}
# 取术语实际指向的前件主体。程度、持续、侧别、所比较之常、诊脉部位必须另核。
SUBJECT = {2373:"甚", 6537:"久", 9732:"左病", 9734:"右病", 8154:"反常", 3350:"滑", 3352:"涩"}

# 只按相同病程、同诊位、同一特征试接。按病人端的已断事实读取，禁止逆推来源。
# 负号是原证据明否，箭头仍然正向。登记为来源、被补的原坐标、所指。
LINKS = [
    (-33099, 40565, "脾受肝之邪"), (33101, 40564, None),
    (5712, 6937, "腰"), (6834, 6937, "腰"), (6883, 6937, "腰"), (7476, 6937, "腰"),
    (22298, 9051, "膝"),
    (40572, 3213, "肝病"), (33553, 3213, "肺病"),
    (5287, 3213, "数脉"), (3965, 3211, "数脉"), (33845, 6506, "少阴所诊之脉"),
    (26539, 26541, "皮脉形态"), (31440, 42052, "骨"), (36894, 42052, "筋"),
]


def span(spec):
    for part in spec.split():
        a, _, b = part.partition("-")
        yield from range(int(a), int(b or a)+1)


def cited(g, j):
    return [k for k,b in g["program"]["laws"][j][3].items() if b & 4 and k in g["citations"]]


def form(g, k):
    return g["parameters"].get(k,{}).get("selected",g["formulae"][g["citations"][k]["formula"]])


def decode(g, live, x, word):
    require(g["program"]["atoms"][x] == ["observed",word], ("所查旧词改变",x))
    occ = {}
    if x in READ:
        for bearer, spec in READ[x][1].items():
            for j in span(spec):
                require(j not in occ, ("重复定位",word,j))
                occ[j] = bearer
    else:
        for j in live[x]:
            subs = {form(g,k)["subject"][1] for k in cited(g,j)}
            require(len(subs)==1, ("不能取单一主体",x,j,subs))
            s, = subs
            if x in (3350,3352):
                # 只将明指趺阳和六经的条件另列，不按虚实或至数另拆脉位。
                s = "趺阳脉" if s=="$patient" else ("未定部位之脉" if s in ("脉","重虚","各四至") else s)
            occ[j] = s
    require(set(occ)==set(live[x]) and len(set(occ.values()))>=2, ("漏律",x,occ,live[x]))
    return occ


def prepare(g):
    p = g["program"]
    laws, atoms = p["laws"].copy(), p["atoms"].copy()
    act = g["profiles"]["joint"]["active"]
    live = defaultdict(list)
    for j in act:
        for a in sorted({abs(x) for x in laws[j][0]+[laws[j][1]] if x}):
            live[a].append(j)
    mapping, slots, uses = defaultdict(dict), {}, {}
    specs = {**{x:v[0] for x,v in READ.items()},**SUBJECT}
    registry = {freeze(a):i for i,a in enumerate(atoms) if i}
    for x,word in specs.items():
        byrole = defaultdict(list)
        for j,ref in decode(g,live,x,word).items():
            site = ref in ("筋","骨","中焦","腰","项","膝","脾","心本脏","爪","大肠","小肠","肝","趺阳脉")
            token = ["observed_on", ["site" if site else "condition",ref], word]
            if (x,ref) not in slots:
                require(freeze(token) not in registry,("须先复用旧坐标",token))
                slots[x,ref] = len(atoms)
                registry[freeze(token)] = len(atoms)
                atoms.append(token)
            mapping[j][x] = slots[x,ref]
            byrole[ref].append(j)
        uses[x] = dict(byrole)
    for j, m in mapping.items():
        def new(a):
            return m.get(abs(a),abs(a)) * (-1 if a<0 else 1)
        body, h, kind, refs = laws[j]
        laws[j] = [sorted(map(new,body),key=abs),new(h),kind,refs]
    for opt in p["options"]:
        require(not set(specs).intersection(abs(x) for x in [opt["trigger"],*(v for pair in opt["members"] for v in pair)] if x),
                "改动涉及析取成员")
    separated = dict(p, atoms=atoms, laws=laws)
    added = []
    for s,x,b in LINKS:
        t = slots[x,b] if b is not None else x
        if s < 0: t = -t
        guards = {40572:[4366],33553:[4437],5287:[31898],3965:[31898],33845:[38808]}
        added.append([sorted([s,*guards.get(s,())],key=abs), t, "bridge", {"trial/reference."+str(s):4}])
    connected = dict(separated,laws=laws+added)
    # 强读只要求同一实际判断正反不能同立，不把假设句自动读作临床事实。
    denial = [[slots[40565,"心本脏"],-52103],0,"integrity",{"trial/heart":4}]
    strict = dict(connected,laws=connected["laws"]+[denial])
    print("原项/按受事分项/净增/改律",len(uses),len(slots),len(slots)-len(uses),len(mapping))
    return separated,connected,strict,slots,uses,mapping


def shared_scopes(g,separated,slots):
    for p in (g["program"],separated):
        masks,_ = scopes(dict(g,program=p),"joint")
        overlap = {x for x,v in masks.items() if SIZE[v]>1}
        print("分书坐标/共用/独立相等数",len(masks),len(overlap),sum(SIZE[masks[x]]-1 for x in overlap))
    left = [(x,r,names(masks[y])) for (x,r),y in slots.items() if y in overlap]
    require(len(overlap)==1592 and len(left)==11,"受事拆分后共同范围改变")
    print("仍跨书的受事",left)


def inventory(doc,g,atom=None):
    """按实际用到的前后件、析取与分书出处重建共用范围。打印的候选不作医学裁读。"""
    p = g["program"]
    loc = {r["key"]:r for r in doc["research"]["locations"]}
    files = dict(zip(BOOKS,("黄帝内经","黄帝内经","难经","伤寒杂病论","伤寒杂病论","温病条辨","神农本草经")))
    texts = {s:(ROOT/"corpus"/(s+".txt")).read_text(encoding="utf-8").splitlines() for s in set(files.values())}
    masks, places = scopes(g,"joint")
    common = sorted(x for x,v in masks.items() if SIZE[v]>=2)
    counts = Counter(p["atoms"][x][0] for x in common)
    require((len(common),counts["observed"],counts["observed_on"])==(1620,466,10), "共用范围改变")
    refs, laws, roles = set(),set(),defaultdict(set)
    organs = defaultdict(set)
    for x in common:
        for j in {k for js in places[x].values() for k in js}:
            if type(j) is int:
                laws.add(j)
                ids = cited(g,j)
            else:
                ids = [j]
            for key in ids:
                f = form(g,key)
                role = f["subject"][1]
                roles[x].add(role)
                if f["subject"][0]=="organ" and p["atoms"][x][0]=="observed":
                    organs[x].add(role)
                if key not in refs:
                    rkey, n = key.split("@")
                    r = loc[rkey]
                    item = r["items"][int(n)-1]
                    require(texts[files[key[:2]]][r["line"]-1]==r["text"] and item["id"]==key and
                            r["text"][item["start"]:item["end"]]==item["quote"], ("分项脱离原文",key))
                    refs.add(key)
                if x==atom:
                    print("原句", x,names(masks[x]),j,key,role,loc[key.split("@")[0]]["items"][int(key.split("@")[1])-1]["quote"])
    obs = [x for x in common if p["atoms"][x][0]=="observed"]
    print("共用坐标/涉及律/核原分项", len(common),len(laws),len(refs),
          "外层主体名多于一项",sum(len(roles[x])>1 for x in obs))
    print("明标脏腑主体的共用观察",[(x,p["atoms"][x][1],sorted(ys)) for x,ys in sorted(organs.items())])
    for x,name in [(421,"肾"),(1027,"心"),(1030,"肺"),(1035,"肝"),(1038,"脾"),
                   (1958,"胆"),(1967,"大肠"),(1970,"小肠"),(1975,"三焦"),(1978,"膀胱"),(2478,"胃")]:
        require(x in common and roles[x]=={name} and p["atoms"][x]==["scope",name],("题域变动",name))
    require(set(READ).union(SUBJECT)<=set(obs),"角色试验越出共用观察")
    return common


def table(g,p):
    on = list(accepted(p["laws"],"joint"))
    return Examiner(p,on,set(g["instantiation"]["profiles"]["joint"]["shared"]["forced_or_selected"]),
                    set(g["instantiation"]["shared_atoms"]))


def checked(p,tab,inputs):
    plan = _solve(p,tab.active,inputs)
    _audit(p,tab.active,dict(plan,inputs=inputs))
    for m in plan["model"]:
        require(not m or {x for x in m if abs(x) in tab.shared}==tab.fixed,"公共量被改动")
    return plan


def required(g,mapping):
    # 按原规定列的来历定所指。六处“甚”从实际要求必须有例的原律取，一处行迟为病人步态。
    cols,sel,run = expand(g,"joint")
    groups = defaultdict(list)
    for key,i in g["profiles"]["joint"]["mandatory"].items():
        groups[i].append(key)
    touched = {x for m in mapping.values() for x in m}
    result = []
    for i,xs in zip(cols,sel["inputs"]):
        m = {}
        for a in xs:
            if abs(a) not in touched:
                continue
            if a==-40565:
                require(groups[i]==["肝病脾旺例外"],"脾例变动")
                js = [28990]
            elif a==30960:
                require(groups[i]==["domain/"+str(i)] and sel["laws"][23915][0]==[30960],"行迟原例变动")
                js = [23915]
            else:
                require(a==2373 and all(s.startswith("instance/") for s in groups[i]),("须另核所指",a))
                js = [int(s.split("/")[1]) for s in groups[i]]
            targets = {mapping[j][abs(a)] for j in js}
            require(len(targets)==1,("规定列需要另审",i,js))
            m[a] = next(iter(targets)) * (-1 if a<0 else 1)
        result.append([m.get(a,a) for a in xs])
    require(len(cols)==10134 and sum(a!=b for a,b in zip(result,sel["inputs"]))==8,"规定列计数")
    _audit(sel,run["active"],dict(run,inputs=sel["inputs"]))
    return sel["inputs"],result


def execute(g,programs,mapping,slots):
    """每个原分支给相应的原条件，保持旧的受诊者延拓范围。只在相同后件语言比较。"""
    _,cases = _eligible(g,"joint")
    people = set().union(*cases.values())
    paths = [j for j in g["profiles"]["joint"]["active"] if programs[0]["laws"][j][2] in PRIMARY]
    base,typed = required(g,mapping)
    require((len(paths),len(people))==(52456,18364),"原分支范围变动")
    oldwords = {x for x,_ in slots}
    changing = set(oldwords) | set(slots.values()) | {abs(r[1]) for r in programs[2]["laws"][len(programs[0]["laws"]):]}
    while True:
        size = len(changing)
        for body,h,_,_ in programs[2]["laws"]:
            if h and any(abs(x) in changing for x in body):
                changing.add(abs(h))
        if len(changing)==size:
            break
    queries = changing - oldwords - set(slots.values())
    states = []
    for tag,p in zip(("原表","分受事","接续","同实有"),programs):
        tab = table(g,p)
        index = {}
        def add(s):
            r = tuple(sorted(set(s) | tab.fixed))
            return index.setdefault(r,len(index))
        targets = {("规定",i):add(r) for i,r in enumerate(base if tag=="原表" else typed)}
        targets.update({("分支",j):add([*p["laws"][j][0], *([TOPIC] if j in people else [])]) for j in paths})
        given = list(index)
        result = checked(p,tab,given)
        live,hits,err = consequences(p["laws"],tab.active,given)
        require(set(err)=={e["input"] for e in result["bad"]},"受阻不一致")
        blocked = {j for j in paths if targets["分支",j] in err}
        require(all(targets["规定",i] not in err for i in range(len(base))) and
                all(targets["分支",j] in hits[j] for j in paths), ("规定或分支漏验",tag))
        print(tag,"生效/规定有解/分支有解",len(tab.active),len(base),len(paths)-len(blocked),"受阻",sorted(blocked))
        # 只记录推导所得。为关键差异另索取反向模型，避免把未选入存在见证当成排除。
        active_by_row = defaultdict(set)
        for x in queries:
            for a in (x,-x):
                for i in live[a]:
                    active_by_row[i].add(a)
        states.append(({k:active_by_row[i] for k,i in targets.items() if i not in err},
                       {k:given[i] for k,i in targets.items()}))
        del live,hits,result,tab
    for i,j in [(0,1),(1,2),(0,2),(2,3)]:
        left,rs = states[i]
        right,ts = states[j]
        diff = [[k,q,s] for k in sorted(left.keys() & right.keys())
                for q,s in [(v,0) for v in left[k]-right[k]]+[(v,1) for v in right[k]-left[k]]]
        print("比较",i,j,"变动列",Counter(k[0] for k in {k for k,_,_ in diff}),
              "逐后件",Counter((k[0],q,"得" if s else "失") for k,q,s in diff))
        if (i,j)==(1,2):
            # 逐个定位新增必答所需的有向对应。在只留一条和只撤一条两端验证。
            owner = {40564:33101,4499:40572,4500:40572,4501:40572,24064:5712,
                     38827:33845,33957:33845,42056:31440}
            for src in sorted(set(owner.values())):
                n, = [m for m,z in enumerate(LINKS) if z[0]==src]
                key = len(programs[0]["laws"])+n
                extra = [(ts[k],q) for k,q,r in diff if r and owner[q]==src]
                require(extra,"未实际增加判断")
                base_rules = g["profiles"]["joint"]["active"]
                yes,_,failed = consequences(programs[2]["laws"],[*base_rules,key],[r for r,q in extra])
                require(not failed and all(l in yes[q] for l,(_,q) in enumerate(extra)),("单条不足",src))
                trial = dict(programs[2],laws=[rule for z,rule in enumerate(programs[2]["laws"]) if z!=key])
                reject = [sorted({*r,q*b}) for r,q in extra for b in (1,-1)]
                require(not checked(trial,table(g,trial),reject)["bad"], ("单撤未恢复两可",src))
            require(len(diff)==25 and all(r==1 for _,_,r in diff),"强制差异变化")
        for s,n,inputs in [(1,i,rs),(0,j,ts)]:
            pairs = [(inputs[k],q) for k,q,t in diff if s==t]
            if not pairs:
                continue
            trial = programs[n]
            tab = table(g,trial)
            probes = [sorted({*xs,a}) for xs,q in pairs for a in (q,-q)]
            plan = checked(trial,tab,probes)
            require(not plan["bad"],("失据后须另核是否两可",n,plan["bad"][:2]))


def separate_tests(g,programs,uses,slots,mapping):
    p,sep,con,strict = programs
    old,isolated,joined_table,hard = (table(g,v) for v in programs)
    external = relevant(con["laws"],joined_table.active)[0]
    # 一份肯定证据对同词的其他每一处都能取未记。一次验到所有受事，且不预给后件。
    for x,r in slots:
        a = slots[x,r]
        other = [slots[x,s] for s in uses[x] if s!=r]
        require(a in external and legal(con["atoms"],{a,TOPIC}), ("域外",x,r))
        m = joined_table.model({a})
        require(m and all(y not in m and -y not in m for y in other), ("单项不能区分",x,r))
    print("受事读数逐对可分",sum(len(z)*(len(z)-1)//2 for z in uses.values()))
    # 逐个真实前件改给另一受事。要分开只问一个受事与问一条律的结论。
    pairs = []
    for j,m in mapping.items():
        if j==53375:
            continue
        for x,a in m.items():
            if x not in p["laws"][j][0]:
                require(j==28990,("非正面另计",j))
                continue
            for r in uses[x]:
                b = slots[x,r]
                if b!=a:
                    other = (set(con["laws"][j][0])-{a}) | {b,TOPIC}
                    require(other<=external and legal(con["atoms"],other),("结构限制",j,x,r))
                    pairs.append((x,j,r,other,con["laws"][j][1]))
    # 只要试加明否仍有模型，就不能称肯定必然。保留由独立路径仍必然的情况。
    need = {j for _,j,_,_,_ in pairs}
    require(all(old.status(set(p["laws"][j][0]),p["laws"][j][1])=="必然" for j in need),
            "原前件未强制该后件")
    base = [[*joined_table.fixed,*xs] for _,_,_,xs,_ in pairs]
    for tab,variant in ((isolated,sep),(joined_table,con)):
        plan = checked(variant,tab,base)
        require(not plan["bad"],("异受事给证本身相冲",plan["bad"][:2]))
        forced,_,_ = consequences(variant["laws"],tab.active,base)
        unknown = [i for i,(_,_,_,_,q) in enumerate(pairs) if i not in forced[q]]
        more = [sorted(set(base[i])|{sgn*pairs[i][-1]}) for i in unknown for sgn in (1,-1)]
        both = checked(variant,tab,more)
        require(not both["bad"],("未定需另查",both["bad"][:2]))
        print("逐律换一处受事",len(pairs),"两可",len(unknown),"仍必然",
              Counter(j for i,(_,j,_,_,q) in enumerate(pairs) if i in forced[q]))
    # 反向明否仅用作补全试验。旧表的直接正反冲突不计入合法输入域。
    sp,h = slots[40565,"脾受肝之邪"],slots[40565,"心本脏"]
    require(joined_table.model({1027,-sp,h}) is not None and old.model({1027,-40565,40565}) is None,
            "同码误撞")
    require(hard.model({1027,sp}) and hard.model({1027,h}) is None and
            hard.model({h}) and hard.model({1027}) and
            hard.model({1027,h},37663) and joined_table.model({1027,h}), "实际同指对照失败")


def align(g,programs,slots):
    p,sep,con,strict = programs
    old,alone,t,hard = (table(g,v) for v in programs)
    pos = len(p["laws"])
    def check(seed,q,stages,withdraw):
        require(legal(con["atoms"],seed) and q not in seed and -q not in seed,("目标混入",seed,q))
        require([v.status(seed,q) for v in (alone,t)]==stages,("接续判断",seed,q))
        for j in withdraw:
            require(t.status(seed,q,j)=="两可",("撤律",j,q))
    # 五十六难的四条平行不受均不能替代“脾不受肝之邪”。另给脾旺，单测不受的对象。
    spleen = {1038,33097,33100,33101,5039,40566}
    gain = ["两可","必然"]
    check(spleen,40567,gain,[23212,28990,pos,pos+1])
    require(all(t.status(spleen-{x},40567)=="两可" for x in spleen),"六项须同时在场")
    for j in [23226,23241,23256,23274]:
        seed = set(p["laws"][j][0]) | {5039,40564,40566}
        require(t.status(seed,40567)=="两可" and t.status(seed,p["laws"][j][1])=="必然",
                ("换受事后误接",j))
    for j in [3663,4356,4393,4794]:
        seed = set(p["laws"][j][0]) | {24075}
        if j!=3663:
            seed.add(6920)
        source = p["laws"][j][1]
        k, = [n for n,row in enumerate(LINKS) if row[0]==source]
        check(seed,24064,gain,[j,17087,pos+k])
        require(t.status(seed,24074)=="两可","腰项误连")
    check({22269,22296,9042},9050,gain,[15847,5688,pos+6])
    for i,(j,seed) in enumerate([(2849,{40572,4366}),(2881,{33553,4437}),
                                  (30712,{5287,31898}),(30713,{3965,31898}),(27402,{33845,38808})]):
        check(seed,p["laws"][j][1],gain,[j,pos+7+i])
    check({1776,26522,1970},26540,gain,[18696,18697,pos+12])
    check({3081,31441},42056,gain,[22082,30183,pos+13])
    check({1323,36890,36891},42051,gain,[25930,30180,pos+14])
    require(t.status({1776,26522,1970,31946},31948)=="两可" and
            t.status({3081,31441,1323},42051)=="两可" and
            t.status({1323,36890,36891,3081},42056)=="两可","换部位误传")
    # 比较旧的两书共同语境。只给汗法许可的独立前件后，可把脉微的影响确认为冲突。
    tiny = {3289,38808,33845}
    require(legal(con["atoms"],tiny) and alone.model(tiny) and t.model(tiny) is None and
            t.model(tiny,pos+11) and all(t.model(tiny-{a}) for a in tiny),"少阴脉微对照")
    mild = {3289,38808,slots[6506,"感寒"]}
    require(t.model(mild) and old.model({3289,38808,6506}) is None,"感寒的轻重错作脉微")
    # 同一表面条件的“行迟”只在疟中气行的两条规则中断开原来的步态推论。
    gait = slots[30960,"病人行走"]
    for j in [21805,21806]:
        oldbody,newbody = set(p["laws"][j][0]),set(con["laws"][j][0])
        require(old.status(oldbody,34193)=="必然" and t.status(newbody,34193)=="两可" and
                t.status(newbody|{gait},34193)=="必然" and t.status(newbody,p["laws"][j][1])=="必然",
                ("行迟",j))
    # 反例从同一人的成组条件启动。给错部位时，只改变一项。
    for x,j,other in [(31803,22301,"肠痈腹诊"),(31803,33642,"沉脉"),
                      (42052,30183,"筋"),(42052,46492,"骨"),(3213,30712,"受药者"),
                      (6345,31805,"大肠"),(6937,17092,"腰"),(40565,37664,"脾受肝之邪"),
                      (40565,28985,"心本脏")]:
        a,q = p["laws"][j][:2]
        newbody = set(con["laws"][j][0])
        require(old.status(set(a),q)=="必然" and
                t.status((set(a)-{x})|{slots[x,other]},q)=="两可" and
                t.status(newbody,q)=="必然",("异受事与独立补给",j))
    print("接续、撤律、换位和逐项补给通过")


def spectrum(g,programs,slots):
    """八题均为终端，核对全套相容答案。按原输入域及另试明否分列。"""
    qs = (4499,4513,4523,4533,4541,40560,40567,52104)
    base = {4366,4389,4411,4437,4461,1027,5039,40564,40566,40559,TOPIC}
    order = ["肝病","心病","脾病","肺病","肾病"]
    specific = [slots[3213,b] for b in order] + [slots[40565,b] for b in ("脾受肝之邪","心本脏")]
    for n,p in enumerate(programs):
        tab = table(g,p)
        columns = [3213,40565] if n==0 else specific
        external = relevant(p["laws"],tab.active)[0]
        require(base<=external and set(columns)<=external, "八题范围")
        require(set(qs).isdisjoint(tab.shared) and
                all(not set(qs).intersection(map(abs,p["laws"][j][0])) for j in tab.active) and
                all(not set(qs).intersection(abs(x) for x in [o["trigger"],*(b for ab in o["members"] for b in ab)] if x)
                    for o in p["options"]), "所查目标参与其他前件、公共量或析取")
        for extended in (False,True):
            vals = [z for z in product((0,1,-1),repeat=len(columns))
                    if extended or all(not a or x*a in external for a,x in zip(z,columns))]
            given = [sorted(base | tab.fixed | {x*a for x,a in zip(columns,z) if a}) for z in vals]
            require(all(legal(p["atoms"],set(row)) for row in given),"不合法的补全")
            live,_,bad = consequences(p["laws"],tab.active,given)
            plan = checked(p,tab,given)
            answers = set()
            for i,z in enumerate(vals):
                require((i in bad)==(n==3 and z[-1]==1), ("例外的适用范围",n,z))
                if i in bad:
                    continue
                s,h = z[-2:] if n else (z[1],z[1])
                row = tuple(a==1 for a in (z[:5] if n else (z[0],)*5))+(s==1,s==-1,h==1)
                m = set(plan["model"][i])
                require(row==tuple(i in live[q] for q in qs)==tuple(q in m for q in qs) and
                        all(-q not in m for q in qs),("必答集与见证不符",n,z))
                answers.add(row)
            # 检验各必答集的联合支持，与行形状一一对应。不是逐题任取分开的模型。
            supports = {tuple(v for v in product((0,1),repeat=8) if all(x<=y for x,y in zip(row,v))) for row in answers}
            require(len(supports)==len(answers),"行支持重合")
            print("八题",n,"另试明否" if extended else "域内","输入/有解/联合答案集",
                  len(vals),len(vals)-len(bad),len(answers))


def malaria(g,programs,slots):
    """平行原句另验。间日发在输入中已有，不能算作新预断或独立病例。"""
    p,sep,con,strict = programs
    need = [30958,30959,slots[30960,"疟中气行"]]
    require(con["laws"][3919][:2]==[[6123],6124] and con["atoms"][6124][3:5]==["间日发","道远气深行迟"]
            and con["laws"][22004][1]==31314 and con["atoms"][31314][2:4]==["卫气","行迟"]
            and con["laws"][22010][0]==[6082,31324] and con["atoms"][31324]==["observed","卫气行迟"],
            "疟中气行与卫气位置改变")
    def extend(program,parts):
        extra = [[[6124],a,"bridge",{"trial/malaria."+str(i):4}] for i,a in enumerate(parts)]
        return table(g,dict(program,laws=program["laws"]+extra))
    seed = {6123,30935}
    alt = extend(con,need)
    stale = extend(p,[30958,30959,30960])
    require(stale.status(seed,34193)=="必然", "旧表行迟未接到表强")
    # 《大惑论》推得的卫气行迟与后句所需的独立观察分列，两处都不能借疟中气行补足。
    for q in (slots[30960,"病人行走"],34193,31314,31324):
        require(alt.status(seed,q)=="两可", ("气行误传到步态、表强或卫气",q))
    for j in (21805,21806):
        q = con["laws"][j][1]
        require(alt.status(seed,q)=="必然" and all(alt.status(seed,q,k)=="两可" for k in
                [3919,j,*range(len(con["laws"]),len(alt.laws))]), ("平行接续",j))
    require(alt.status({6082,31313,31315,30935,30958,30959},30961)=="两可",
            "皮肤与分肉条件错作疟中气行")
    print("另试平行原句，保留疟中气行，不推步态和卫气行迟")


def selective(programs,slots):
    # 所有新增推理都只添加规则，极端配置的反向依赖包含每一中间配置的反向依赖。
    # 与原冲突无关的两项结论自成一组，第三条才接入原冲突前件。
    original,sep,con,strict = programs
    laws = con["laws"]
    n = len(original["laws"])
    on = list(accepted(laws,"joint"))
    base = list(accepted(sep["laws"],"joint"))
    domain,oldsign,oldtargets,prior = relevant(laws,base)
    ext,sign,_,full = relevant(laws,on)
    a,h = slots[40565,"脾受肝之邪"],slots[40565,"心本脏"]
    require(ext==domain and set(full)-set(prior)=={23212,n,n+1,n+11} and
            set(sign)-set(oldsign)=={40564,a}, "反证的依赖变动")
    independent = {1038,33097,33100,33101,-33099,-a,40564}
    require(all(abs(z) not in {abs(x) for x in oldtargets} for z in independent) and
            [j for j in on if abs(laws[j][1]) in set(map(abs,independent))]
            ==[23212,n,n+1] and
            laws[23212][:2]==[[1038,33097,33100,33101],-33099] and
            laws[n][:2]==[[-33099],-a] and laws[n+1][:2]==[[33101],40564] and
            laws[n+11][:2]==[[33845,38808],slots[6506,"少阴所诊之脉"]], "两处独立冲突另有来源")
    fast = {33845,38808,slots[6506,"少阴所诊之脉"]}
    require(not fast.intersection(map(abs,independent)) and not {1027,h}.intersection(map(abs,oldtargets)),
            "三类反证相交")
    for i,j,k in product((0,1),repeat=3):
        extra = [v for b,v in zip((i,j,k),(n,n+1,n+11)) if b]
        ext,sg,_,c = relevant(laws,[*base,*extra])
        require(ext==domain and set(c)==set(prior)|set(extra)|({23212} if i else set())
                and set(sg)==set(oldsign)|({a} if i else set())|({40564} if j else set()),"依赖子表不符")
    print("核对八个冲突依赖范围，可选对应",2**len(LINKS),"合并心的实际同指开关",2**(len(LINKS)+1))


def boundaries(g,programs,slots):
    p,sep,con,strict = programs
    prior = g["label_boundaries"]["profiles"]["joint"]
    back = {v:x for (x,_),v in slots.items()}
    before = {}
    for n,current in enumerate((sep,con)):
        record = _profile(g,current,"joint")
        report = _verify_profile(g,current,"joint",record)
        print("固定律反证及撤项核验",n+1,report,flush=True)
        if n==0:
            # 分开后的每一项按旧条件读回，双向逐项比较，不因总数相等就说相同。
            people = set(prior["patient"])
            original = {tuple(sorted(xs)):i in people for i,(xs,_,_) in enumerate(rows(prior))}
            people = set(record["patient"])
            for i,(xs,path,_) in enumerate(rows(record)):
                collapse = tuple(sorted(back.get(abs(a),abs(a))*(-1 if a<0 else 1) for a in xs))
                require(original.pop(collapse,None)==(i in people),("原反证丢失、重复或患者投影改变",xs))
                before[tuple(xs)] = i in people
            require(not original and len(before)==208983,"反证回读错位")
        else:
            fresh = Counter()
            patients = Counter()
            people = set(record["patient"])
            core = {1027,slots[40565,"心本脏"]}
            for i,(xs,path,_) in enumerate(rows(record)):
                require(core.isdisjoint(xs),"须检查严格读法对其他反证的吸收")
                hit = before.pop(tuple(xs),None)
                if hit is None:
                    via = tuple(LINKS[j-len(p["laws"])][0] for j in path if j>=len(p["laws"]))
                    fresh[via]+=1
                    if i in people:
                        patients[via]+=1
                else:
                    require(hit==(i in people),"患者极小项另有变化")
            require(not before,"接续有旧极小项被吸收")
            print("新增按桥来源",dict(fresh),"固定同一患者",dict(patients))
            # 强试仅增加一个二项反证。任一项不在输入时，在原模型中去掉未给且无来源的项。
            # 缺心题域时一并去掉 -52103。它的唯一生产律依赖心题域。
            h = table(g,strict)
            forbidden = core|{-52103}
            require(not ({o["trigger"] for o in strict["options"]} & forbidden) and
                    all(not forbidden.intersection(v for pair in o["members"] for v in pair)
                        for o in strict["options"]) and not {abs(v) for v in forbidden}&h.shared and
                    -52103 not in relevant(strict["laws"],h.active)[0],"实际读法涉及其他见证")
            require([j for j in h.active if strict["laws"][j][1] in forbidden]==[37663]
                    and strict["laws"][37663][:2]==[[1027],-52103] and
                    strict["laws"][:-1]==con["laws"] and strict["laws"][-1][:2]==[[slots[40565,"心本脏"],-52103],0],
                    "实际读法的新反证不止一条可能路径")
            require(h.model(core) is None and all(h.model(core-{a}) for a in core),"新反证不极小")
            print("实际同指新增一组",sorted(core),"固定律与固定患者",report["minimal"]+1,report["patient"]+1)
        del record


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--atom",type=int,help="按指定坐标列出有本书原句的实发律")
    parser.add_argument("--boundaries",action="store_true",help="另重算两套全域极小反证，含撤项和独立覆盖核对")
    args = parser.parse_args()
    doc = load(ROOT/"data"/"medical-harness.json")
    g = joined(doc["global"])
    inventory(doc,g,args.atom)
    sep,con,strict,slots,uses,mapping = prepare(g)
    if args.atom is not None:
        print("所查词位在本次试验的分法",uses.get(args.atom,"未拆"))
        return
    programs = [g["program"],sep,con,strict]
    shared_scopes(g,sep,slots)
    malaria(g,programs,slots)
    align(g,programs,slots)
    selective(programs,slots)
    execute(g,programs,mapping,slots)
    separate_tests(g,programs,uses,slots,mapping)
    spectrum(g,programs,slots)
    if args.boundaries:
        boundaries(g,programs,slots)


if __name__=="__main__":
    main()
