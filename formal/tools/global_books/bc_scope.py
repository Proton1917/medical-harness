"""本草作用域复查。以明文修饰范围与替换一项即可区分的竞争解释对读。"""
from collections import Counter
from itertools import product
from global_books import bc

require=bc.require


def _index(research):
    return {i["id"]:(l,i) for l in research["locations"] if l["batch"].startswith("BC")
            for i in l["items"]}


def _applies(tree,yes,no):
    """仅就前件试算。未知不是反证；同一输入不得兼有肯否。"""
    require(not yes & no,"相反证据")
    def check(t,negative):
        if isinstance(t,str):
            return t in (no if negative else yes)
        op,*rest=t
        if op=="not":
            return check(rest[0],not negative)
        require(op in ("and","or"),op)
        return (all if (op=="and")!=negative else any)(check(u,negative) for u in rest)
    return check(tree["when"],False) and check(tree["unless"],True)


def _clothes(read):
    keys=[f"BC346.24@{j}" for j in range(6,11)]
    uses=[read(x)["object"][1] for x in keys[:-1]]
    rule=read(keys[-1])
    require(uses==["妇人疝瘕","小便不利","小儿中风","项强"] and
            rule["mode"]=="陈述" and rule["strength"]=="advised" and rule["args"]["procedure"]=="摩"
            and rule["when"]==["or",*uses],keys[-1])
    trials=[]
    for mask in product((False,True),repeat=4):
        supplied=[x for x,b in zip(uses,mask) if b]
        supported=_applies(rule,set(supplied),set())
        # 本地四项并读、末二连读、末二连读且只近接末组。均不向本地加“背起”。
        a,b,c,d=mask
        require(supported==any(mask),"衣鱼所列主治")
        trials.append(dict(input=supplied,listed=supported,joined=a or b or c and d,nearest=c and d))
    return dict(items=keys,trials=trials,
                basis="第357条本地列四项而有皆，采用逐项分配。末二连读与仅近接末组另试。宜是建议，摩之的具体部位未明，未列病候也不由皆字纳入。")


def _guards(read):
    cases=[
        ("BC181.10",17,23,"黑者",16,26),
        ("BC216.6",15,16,"有铁处",13,14),
        ("BC201.22",10,11,"病在胸腹中",5,9),
    ]
    groups=[]
    for loc,start,end,guard,before,other in cases:
        keys=[f"{loc}@{n}" for n in range(start,end+1)]
        require(read(keys[0])["object"][1]==guard,keys[0])
        for k in keys[1:]:
            rule=read(k)
            full=set(rule["when"][1:])
            require(_applies(rule,full,set()) and not _applies(rule,full-{guard},set()),k)
        outside=[f"{loc}@{z}" for z in (before,other)]
        require(all(guard not in read(x)["when"] for x in outside),guard)
        groups.append(dict(premise=keys[0],affected=keys[1:],outside=outside,guard=guard))
    return groups


def _competing(read,overrides):
    # 每一行只替换一个解释，明示可区分两读的最小输入。
    tests=[
        ("BC001.13@14",["作汤"],"在积聚后断开，作汤不再管除痹。"),
        ("BC161.28@14",[],"第174条强志在句点后，采用分支仍接久服，底本先不补。"),
        ("BC261.20@11",["熨"],"第270条制法只限定前面的除痈肿。"),
        ("BC305.10@13",[],"第309条煮汁饮与止痛间有句点。旧读续接，断开后能否独用仍待考。"),
        ("BC311.2@19",["炼饵服之","久服"],"石胆炼饵服之只管不老，久服另起，若续接炼饵会再增条件。"),
        ("BC090.2@14",["久服"],"丹砂能化为汞是材料属性。将久服一直管至句末会改变这条属性的条件。"),
        ("BC079.4@20",[],"大枣叶能令出汗承覆麻黄，不能向大枣主药或无配合条件转写。"),
        ("BC201.30@20",["久服"],"麻子不老承外服，不沿用前段麻蕡的久服。"),
        ("BC001.15@14",["久服"],"术久服轻身还需作煎饵。"),
        ("BC001.15@14",["作煎饵"],"单给作煎饵也不能代替久服。"),
    ]
    result=[]
    for key,alternative,basis in tests:
        rule=read(key)
        actual=rule["when"][1:]
        if key=="BC161.28@14":
            require(overrides[key]["original"]["when"]==["and",*alternative],key)
        other=dict(rule,when=["and",*alternative])
        trials=[]
        for supplied in [[],actual,alternative]:
            a,b=(_applies(f,set(supplied),set()) for f in (rule,other))
            if a!=b and not any(t["facts"]==supplied for t in trials):
                trials.append(dict(facts=supplied,adopted=a,alternative=b))
        require(trials,key)
        result.append(dict(item=key,requires=actual,alternative=alternative,
                           bearer=rule["args"]["bearer"],trials=trials,basis=basis))
    return result


def _pairing(read):
    keys=[f"BC000.8@{j}" for j in range(28,34)]
    cols=[]
    for a,b in product((True,False,None),repeat=2):
        values={"有毒":a,"宜制":b}
        yes={k for k,v in values.items() if v is True}
        no={k for k,v in values.items() if v is False}
        supported=[k for k in keys if _applies(read(k),yes,no)]
        for pairing in ("相畏","相杀"):
            modes={read(k)["mode"] for k in supported if read(k)["object"][1]==pairing}
            require(modes==({"禁"} if no else {"可"} if len(yes)==2 else set()),values)
        if not no and len(yes)<2:
            cols.append(dict(known=values,applies=supported,closedWorld="禁"))
    return dict(items=keys,counterexamples=cols,
                scope="限合和时相畏、相杀。把未知当成明否会新增三组禁令，许可也不表示已经合用。")


def generate(research,read,overrides):
    entries=_index(research)
    declarations=Counter()
    scopes=Counter()
    durations=Counter()
    strengths=Counter()
    conditions=[]
    capacities=[]
    unresolved=[]
    for k,(loc,i) in entries.items():
        f=read(k)
        a=f["args"]
        strengths[f["strength"]]+=1
        require(f["mode"]==i["mode"] and loc["text"][i["start"]:i["end"]]==i["quote"],k)
        if i["mode"]=="待考":
            require(a["selected"] is False,k)
            unresolved.append(k)
        if loc["batch"]=="BC000" or i["layer"]!="正文":
            continue
        require(a["bearer"]==i["subject"] and a["material"]==loc["items"][0]["subject"],k)
        scopes[a["scope"]]+=1
        if i["relation"] in bc._DEPENDENT:
            declarations[i["relation"]]+=1
            require(a["dependent"]==i["object"] and a["parent"]==i["subject"],k)
        if a["scope"] in ("state","part","associated","collective") and a["dependent"]!="石流青":
            related=[x for x in loc["items"] if x["object"]==a["dependent"] and
                     x["relation"] in bc._DEPENDENT]
            require(len(related)==1 and bc._DEPENDENT[related[0]["relation"]]==a["scope"] and
                    a["bearer"] in (a["dependent"],a["material"]+"的"+a["dependent"]),k)
        if i["time"]:
            durations[i["time"]]+=1
            require(i["time"] in f["when"] and f["time"]["op"]=="sustained" and
                    f["time"]["event"]==i["time"][1] and f["time_role"]=="guard",k)
        if i["relation"]=="条件":
            b=bc.math_binding(loc,i)
            require(b["role"]=="premise" and b["joint"][0]==k,k)
            conditions.append(k)
        if a.get("ability"):
            require(f["strength"]=="possible" and a["realization"]=="unspecified",k)
            capacities.append(k)
    return dict(total=len(entries),declarations=dict(declarations),scopes=dict(scopes),times=dict(durations),
                strengths=dict(strengths),capacities=capacities,conditions=conditions,unresolved=unresolved,
                anaphora=_clothes(read),limited=_guards(read),comparison=_competing(read,overrides),
                pairing=_pairing(read),
                boundary="逐项核对主体与时段，竞争读法限列出的例子。缺少一项前件只表示不能援引，不能判效果不存在。")


def verify(research,read,overrides,data):
    require(data==generate(research,read,overrides),"本草作用域复查表变化")
    require(data["total"]==6220 and sum(data["scopes"].values())==5290 and
            data["declarations"]=={"部位或所取物":44,"附载对象":30,"状态限定":4,"合称":2},
            "主体与角色覆盖")
    require(data["times"]=={"久服":377,"久食":23,"久服之":3} and len(data["capacities"])==11,
            "时段与能力")
    require(len(data["limited"])==len(data["conditions"])==3 and
            len(data["pairing"]["counterexamples"])==3,"条件与未知")
    require(read("BC000.11@1")["time_role"]=="result" and read("BC000.11@1")["when"]==["and","欲治病"],
            "先察不是已经察过才能援引")
    require(read("BC281.36@10")["args"]["beneficial"] is False and
            read("BC281.36@10")["strength"]!="forbidden" and
            read("BC346.24@7")["predicate"]=="indication","主治与否定不推出禁令")
    require(read("BC201.30@5")["args"]["positive"] and not read("BC201.30@17")["args"]["positive"]
            and read("BC201.30@17")["args"]["scope"]=="associated","麻子毒性不回移")
    require(read("BC181.4@11")["args"]["part"]=="根" and read("BC181.4@11")["when"]==["and","作汤"]
            and read("BC181.4@20")["args"]["part"]=="实" and read("BC181.4@20")["when"]==["and"],
            "竹叶根与实")
    require(read("BC201.18@11")["args"]["part"]=="茎" and read("BC201.18@11")["when"]==["and","作汤"]
            and read("BC201.18@19")["args"]["bearer"]=="薤" and read("BC201.18@19")["when"]==["and"],
            "葱实作汤不延及薤")
    uses=data["anaphora"]["trials"]
    require(len(uses)==16 and
            [sum(x[field] for x in uses) for field in ("listed","joined","nearest")]==[15,13,4],
            "皆宜摩之范围")
    for test in data["comparison"]:
        for row in test["trials"]:
            require((set(test["requires"])<=set(row["facts"]))==row["adopted"] and
                    (set(test["alternative"])<=set(row["facts"]))==row["alternative"]
                    and row["adopted"]!=row["alternative"],test["item"])
