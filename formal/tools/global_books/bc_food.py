"""把服食、修治的条件归还给原句所指的药材或食物。共同症候、地域、时月另列。"""
from collections import defaultdict
from global_ledger import require

# 本草条中久服、外服等以已校读的承担主体为准。作汤的记载和实际作汤条件仍分开。
_USE=set("""多服 久服 久服之 作汤 作煎饵 久食 外服 覆麻黄 人临死服五斤 炼饵服之 炼之如膏
东门上者 吞其实 多食 黑者 有铁处 煎之 熨 作膏摩 饲猪 煮汁饮 炼食之 炼之 水饮之 服之 烧之""".split())
_FOOD=set("""食之 经夏食之 热食 合食 妄食 共食 食所述蒸炙肉 已共食 和食 同食 作羹 合食上述对象
已合食 已共食大蒜 久食 生食 多食 已多食 寒热羸瘦者食之 误食闭口者 已与蜜共食 与雄鸡和食 与雉和食
与白犬肉和食 与牛肉作羹食 已同食 误食 食心 食脑""".split())
_DRUG={"生入腹","以水服","傅头疮","药成入脑","药气入脑"}
# 代词所指不等于语法主语。合食时同伴若已在条件文字里标明，不再重复写入主体。
_DIET={
    "JG24.18@1":"自死兽","JG24.39@1":"驴或马肉与猪肉","JG24.49@1":"牛肉与猪肉",
    "JG24.52@2":"以楮木、桑木蒸炙的牛羊猪肉","JG24.62@2":"羊肉与生鱼酪",
    "JG24.64@1":"白羊的脑","JG24.65@1":"羊肝与生椒","JG24.66@1":"猪肉与羊肝",
    "JG24.67@1":"猪肉与生胡荽","JG24.69@1":"猪肉与葵","JG24.70@2":"鹿肉与蒲白",
    "JG24.72@4":"麞肉与所列虾、生菜、梅李果","JG24.80@2":"兔肉与白鸡肉",
    "JG24.81@1":"兔肉与干姜","JG24.103@3":"鲤鱼子与猪肝","JG24.106@1":"鳀鱼与鹿肉",
    "JG24.134@1":"蜂蝇虫蚁等多集的食物","JG25.45@1":"枣与生葱",
    "JG25.52@2":"野苣与蜜","JG25.53@2":"白苣与酪","JG25.59@1":"姜",
    "JG25.61@1":"蓼与生鱼","JG25.61@2":"蓼与生鱼","JG25.62@2":"芥菜与兔肉",
    "JG25.91@1":"醋与酪",
}


def resolve(k,f):
    terms=set(t for t in f["when"][1:] if isinstance(t,str))
    if k.startswith("BC"):
        a=f["args"]
        if a.get("scope")=="unresolved":return {}
        if k.startswith("BC000."):
            return {t:("material",f["subject"][1]) for t in terms & {"多服","久服"}}
        return {t:("material",a["bearer"]) for t in terms & _USE}
    if k.startswith(("JG24.","JG25.")):
        return {t:("material",f["subject"][1]) if t in _DRUG else
                ("food",_DIET.get(k,f["subject"][1])) for t in terms & (_FOOD|_DRUG)}
    return {}


def verify(g):
    """逐读法核对命题实际采用的前件，不把原文未定的久服主体替换成采用读法。"""
    p=g["program"]
    seen=defaultdict(set)
    for k,c in g["citations"].items():
        if not k.startswith(("BC","JG24.","JG25.")):continue
        branch=g["parameters"].get(k,{})
        selected=branch.get("selected",g["formulae"][c["formula"]])
        for mask,f in ((1,branch.get("original",selected)),(14,selected)):
            expected=resolve(k,f)
            if not expected or f["predicate"]=="textual_reading":continue
            need={j for j in c.get("laws",[]) if p["laws"][j][3].get(k,0)&mask}
            require(need,(k,mask,"服食条件缺约束"))
            for term,bearer in expected.items():
                covered=False
                for j in need:
                    atoms=[p["atoms"][abs(x)] for x in p["laws"][j][0]]
                    require(not any(tuple(a)==("observed",term) for a in atoms),(k,j,term))
                    if f["when"][0]=="and" and p["laws"][j][2]=="direct":
                        require(any(a[0]=="observed_on" and a[2]==term for a in atoms),(k,j,term))
                    for a in atoms:
                        if a[0]=="observed_on" and a[2]==term:
                            require(tuple(a[1])==bearer,(k,j,a,bearer))
                            covered=True
                require(covered,(k,term,bearer))
                if mask==14:seen[k,term].add(bearer)
    for k,word,kind,name in (
            ("BC001.13@12","作汤","material","干地黄"),
            ("BC181.4@11","作汤","material","竹叶的根"),
            ("BC201.18@10","作汤","material","葱实的茎"),
            ("BC201.30@19","外服","material","麻子"),
            ("BC046.16@14","久服","material","旋花的根"),
            ("JG24.134@1","食之","food","蜂蝇虫蚁等多集的食物"),
            ("JG25.35@3","食之","food","姜"),("JG25.59@1","食之","food","姜"),
            ("JG25.50@2","与牛肉作羹食","food","薤"),("JG25.50@4","与牛肉作羹食","food","韭"),
            ("JG25.81@1","多食","food","荞麦面")):
        require(seen[k,word]=={(kind,name)},(k,word,name))
    require(all(any(item==k for item,_ in seen) for k in _DIET),"合食及代词回指")
    _joint_trials(g)
    _dose_trials(g)


# 下列食禁以食物为主语，与“某人禁食某物”方向不同。
_BANS={
    "JG24.92@1":"燕肉","JG24.97@1":"鱼无肠胆者","JG24.100@1":"鳞甲之物",
    "JG24.133@2":"落有蜘蛛的食物","JG25.3@1":"果子","JG25.19@1":"木耳",
    "JG25.19@2":"木耳","JG25.19@3":"菌","JG25.41@1":"生菜",
    "JG25.55@1":"葵心","JG25.55@4":"葵",
}


def food_target(k,f):
    name=_BANS.get(k)
    if (name and f["predicate"]=="contraindication" and f["strength"]=="forbidden"
            and f["subject"][1]==name and f["object"][1]=="食用"):
        return name
    return None


def _joint_trials(g):
    from global_instantiation import _one
    from global_math import freeze
    from global_program import phase
    from global_robustness import _fan,_closure
    from itertools import product

    p=g["program"]
    atoms,laws=p["atoms"],p["laws"]
    cites=g["citations"]
    active=set(g["profiles"]["joint"]["active"])
    fan=_fan(laws,active)
    common=set(g["joint_witness"]["profiles"]["joint"]["common_model"]["common"])
    alternatives=defaultdict(list)
    for row in p["options"]:
        if row["operator"]=="any" and row["mask"]&4:
            alternatives[row["trigger"]].append(row)

    def form(k):
        return g["parameters"].get(k,{}).get("selected",g["formulae"][cites[k]["formula"]])

    def direct(k):
        j=_one(p,cites,k,2)
        require(j in active,k)
        return laws[j]

    def close(inputs):
        facts,proof=_closure(laws,fan,{},0,common|set(inputs),alternatives)
        require(facts is not None,("食药输入相冲",inputs,proof[-2:]))
        return set(facts)

    def head(k):
        return freeze(atoms[direct(k)[1]])

    for k,name in _BANS.items():
        f=form(k)
        require(food_target(k,f)==name and head(k)==("forbidden","食用限制",name,"食用",phase(f["time"])),k)
    require(form("JG24.100@1")["time"]["phase"]=="六甲日" and
            form("JG25.41@1")["time"]["value"]==10,"食禁时令")
    # 虫蚁是取食者，果子是所食之物。煮之反白说的是虾，不是食用者。
    for k,expected in (
        ("JG25.3@1",{("scope","果子"),("observed_on","果子","落地"),("observed_on","果子","经宿"),
                     ("observed_on","虫蚁","虫蚁食之")}),
        ("JG24.113@1",{("scope","虾"),("observed_on","虾","无须及腹下通黑"),("observed_on","虾","煮之反白")})):
        require({freeze(atoms[x]) for x in direct(k)[0]}==expected,k)

    # 每次同时给全组对象，只改变哪些对象实际作汤或作羹。用全部联合规则重算。
    for kind,term,groups in (
        ("material","作汤",(("干地黄","干地黄","BC001.13",12,13),
                            ("竹叶","竹叶的根","BC181.4",11,14),
                            ("葱实","葱实的茎","BC201.18",10,13))),
        ("food","与牛肉作羹食",(("薤","薤","JG25.50",2,2),("韭","韭","JG25.50",4,4)))):
        selectors=set()
        cases=[]
        for source,bearer,key,lo,hi in groups:
            targets=set()
            for n in range(lo,hi+1):
                k=key+"@"+str(n)
                needs,h=direct(k)[:2]
                labels={freeze(atoms[x]):x for x in needs}
                subject=("material" if kind=="material" else "scope",source)
                use=("observed_on",(kind,bearer),term)
                require(set(labels)=={subject,use} and all(x>0 for x in needs),k)
                selectors.add(labels[subject])
                targets.add(h)
            cases.append((labels[use],targets))
        all_heads=set().union(*(hs for _,hs in cases))
        for flags in product((False,True),repeat=len(cases)):
            selected=[case for on,case in zip(flags,cases) if on]
            facts=close(selectors|{x for x,_ in selected})
            require(facts&all_heads==set().union(*(hs for _,hs in selected)),(term,flags))

    # 采日须同时存在于命题和真正作前件的成分原子。只查方药对应的文字会漏错。
    dates=("八月八日","七月七日","三月三日")
    for pos,name in enumerate(("王不留行","蒴藋细叶","桑东南根白皮"),1):
        k="JG18.15@"+str(3*pos)
        a=form(k)["args"]
        atom=head(k)
        def match(args,value):
            return (args.get("harvest")==dates[pos-1] and args.get("material")==name and
                    args.get("position")==pos and args.get("prescription")=="王不留行散" and
                    value==("ingredient","王不留行散",pos,name,"member",None,None,None,"采期",name,dates[pos-1]))
        require(match(a,atom) and not match({x:v for x,v in a.items() if x!="harvest"},atom)
                and not match(a,atom[:-1]) and not match(a,atom[:-1]+(dates[pos%3],)),k)
    link,=[r for r in g["correspondences"] if r["id"]=="material.JG18.15@7"]
    j=link["law"]
    needs,result=laws[j][:2]
    harvest=direct("JG18.15@9")[1]
    require(j in active and harvest in needs and result in close(direct("JG18.15@9")[0]),"桑根白皮采期前件")
    require(("采期","三月三日") in freeze(atoms[result])[-1],"桑根白皮采期结论")


def _dose_trials(g):
    """同一人两病程、两方、每方两次给药。只让本次本方证据满足本次停服前件。"""
    from global_instantiation import _one,specialize,signature
    from global_program import STOPS,norm
    from itertools import product
    p=g["program"]
    for k,c in g["citations"].items():
        if not k.startswith("JG"):continue
        f=g["formulae"][c["formula"]]
        if f["predicate"] in ("repeat_dose","increase_dose","stop_dosing"):
            require(f.get("recipe") is not None and f["args"].get("prescription")==f["subject"][1]
                    and {"course","dose_event"}<=set(signature(f)["slots"]),k)
    rows={}
    for k,name in STOPS.items():
        f=g["formulae"][g["citations"][k]["formula"]]
        rule=p["laws"][_one(p,g["citations"],k,2)]
        words,phase=(("呕止",),"after_dose") if name=="生姜半夏汤" else (("一服汗出","病瘥"),"after_first")
        require({tuple(p["atoms"][x]) for x in rule[0]}==
                {("formulation",f["recipe"]),*(("observed",norm(w)) for w in words)}
                and tuple(p["atoms"][rule[1]])==("forbidden","repeat",norm(name),phase),k)
        for course,event in product(range(2),repeat=2):
            values=dict(person=0,course=course,episode=0,time=0,decision=0,dose_event=event)
            needs,head=specialize(f,rule,values)
            key=dict(head[0])
            require(key==dict(values,prescription=name,recipe=f["recipe"]) and
                    all(binding==head[0] for binding,_ in needs),(k,course,event))
            rows[name,course,event]=set(needs),head
    require(len(rows)==8 and len({h for _,h in rows.values()})==8,"停服事件重叠")
    full=set().union(*(needs for needs,_ in rows.values()))
    for point,(needs,head) in rows.items():
        for fact in needs:
            # 其余七次证据俱全，故同方另次、同次另方及另一病程都不能补足这一项。
            available=full-{fact}
            fired={h for ns,h in rows.values() if ns<=available}
            require(len(fired)==7 and head not in fired,("停服证据串用",point,fact))
