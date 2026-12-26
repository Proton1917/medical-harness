"""将原条当次已作的判断供给另一条的同义前件。证明方向只从已得判断到其输入位置。
不反推诊察资料，不把前次所见、患者之言、预期后果或病类提纲当作本次实况。"""
from itertools import product
from global_ledger import require
from outline import FORMAL

# 分项、谓断词、受用分项、底本锚点及适用边界。负号仅用于逐句核明的表未解。
SOURCES="""
SH06A.12@2 -表解 SH07B.40@2 表未解也 太阳桂枝证反下后利不止脉促。只供表未解，不能补出第164条的大下复汗与心下痞恶寒。
SH07A.12@5 -表解 SH07B.40@2 表未解也 脉浮动数等的表未解判断限误下前。后文动数变迟已换观察，不能自动沿用。
SH08D.24@1 -表解 SH07B.40@2 表未解也 阳明脉迟汗多微恶寒之表未解可供同义输入，不单独推出第164条的伤寒病史。
SH07A.3@2 结胸 SH07A.10@1 名曰結胸也 按痛、寸浮、关沉齐备所命名。另须见第132条所指浮大，两处脉位不可直接合并。
SH07A.12@14 结胸 SH07A.10@1 則為結胸 反下后动数变迟、心下硬等全组所判。能否另有同次浮大仍须核取脉。
SH07A.46@6 结胸 SH07A.10@1 此為結胸也 五六日他药下后心下满而硬痛支。不能把但满不痛的痞送入结胸。
SH07A.4@2 脏结 SH07A.4@3,SH07A.5@1 名曰藏結 如结胸状并非结胸。难治还取白胎滑，禁攻另有无阳证、不往来寒热、反静及舌胎滑等要求。
SH07B.46@1 脏结 SH07A.5@1 此名藏結 胁下素痞连脐旁痛引少腹入阴筋命名，金鉴解释为脏结的死证。未据此补齐第129条诸候。
SH07A.46@1 柴胡汤证具 SH07A.46@2,SH07A.46@6 柴胡湯證具 本段下前证具是后文引用的前提。复给另需他药下后仍在，不能以曾具代替仍在。
SH08B.2@1 系太阴 SH08B.2@4 是為繫在太陰 浮缓手足自温的辨属供本条后段。至七八日便硬仍须另证，未将系太阴等同现属太阴。
SH10.8@1 系太阴 SH10.8@4 繫在太陰 与阳明篇重文，后续暴烦下利日十余行各须另证。必自止不充当已止。
SH08C.8@5 有燥屎 SH08E.6@4 此有燥屎也 同一次试服后转矢气的判断只供有燥屎，不补胃中定位或阳明下后。
SH08E.9@1 有燥屎 SH08E.6@4 此有燥屎也 大下后六七日不便烦不解腹满痛所判。原因为本有宿食，不据病史反推本次上脘宿食。
SH20.31@2 宿食 SH17.11@1 故知有宿食 寸浮大、按反涩、尺微涩诊得宿食。吐支还须上脘部位，不由下法反推部位。
SH12B.45@1 外气怫郁 SH12B.45@2,SH12B.45@3 其人外氣怫鬱 大吐大下极虚复极汗之后的本段判断。复与水发汗另给，未判哕已经发生。
"""

def _rows():
    for line in SOURCES.strip().splitlines():
        k,t,users,q,note=line.split(" ",4)
        yield k,(t.lstrip("-"),not t.startswith("-")),users.split(","),q,note


BIND={k:v for k,v,_,_,_ in _rows()}
# 这里仅指向接受诊断的观察前件，未把所有同病名主体激活。
TARGETS={k:("observed",term) for k,(term,_) in BIND.items()}

CITATIONS="""
SH07A.3@2 成882 寸脈浮，關脈沉，知邪結在陽也；寸脈浮，關脈小細沉緊，知邪結在陰也。 同篇两类的取脉有别。
SH07A.10@1 成894 若脈浮大，心下雖結，是在表者猶多，未全結也 浮大是另查的脉候，是否同次同部另论。
SH07A.4@3 鉴317 此條「舌上白苔滑者難治」句，前人舊註皆單指藏結而言，未見明晰 金鉴另解难治所系，公共式保留旧读。
SH07A.4@3 鉴317 結胸陽邪，見此為逆，不堪攻下，故為難治。 另以结胸兼白滑试读，不改变两种命名。
SH07B.46@1 鉴319 乃屬藏結之死證也。 支持此处与第129条共用脏结名，不反推同一病情。
SH07A.46@1 成948 以他藥下之，柴胡證不罷者，不為逆，卻與柴胡湯則愈。 证具与不罢分时。
SH07A.12@5 玉264 頭痛發熱，微盜汗出，而反惡寒者，其表未解也。 未解在反下之前。
SH11B.52@1 成1436 腎病不能制水，水飲停為水氣。 本条水气可作本段依据，未确证跨书同一内涵。
SH17.11@1 成1761 宿食在中下脘者，則宜下；宿食在上脘，則當吐。 上脘不可仅从宿食二字取得。
"""


def _literature():
    from .sh_pulse import ARCHIVE
    out=[]
    cache={}
    for row in CITATIONS.strip().splitlines():
        k,ref,q,note=row.split(" ",3)
        name=ARCHIVE[ref[0]]
        if name not in cache:
            cache[name]=(FORMAL/".lake"/"tmp"/"library"/(name+".txt")).read_text(encoding="utf-8").splitlines()
        n=int(ref[1:])
        line=cache[name][n-1]
        require(q in line,(ref,q))
        out.append(dict(item=k,archive=name,line=n,start=line.index(q),quote=q,note=note,
            url="https://jicheng.tw/tcm/book/"+name.replace("·","/")+"/index.html"))
    return out


def _passage(locs,k):
    loc,j=k.split("@")
    l=locs[loc]
    i=l["items"][int(j)-1]
    require(i["id"]==k and l["text"][i["start"]:i["end"]]==i["quote"],k)
    return dict(line=l["line"],chapter=l["chapter"],clause=l["clause"],quote=i["quote"])


def _pair(source,target,read,value):
    """用公共程序的同一有符号前件检查局部两步。缺少接合项时目标不得自行成立。"""
    from global_program import circumstances,sign,Table
    from global_conflicts import legal
    a,b=read(source),read(target)
    branches=[circumstances(k,f) for k,f in ((source,a),(target,b))]
    require(all(len(q)==1 for q in branches),(source,target))
    first,second=(set(q[0]) for q in branches)
    link=sign(*value)
    require(link in second and link not in first and link[0]==("observed",value[0]),target)
    missing=second-{link}
    initial=first|missing
    t=Table()
    require(legal(t.atoms,{t.code(x,y) for x,y in initial|{link}}),(source,target))
    def run(facts,accept):
        return second<=(facts|({link} if accept and first<=facts else set()))
    require(not run(initial,False) and run(initial,True),(source,target))
    require(all(not run(initial-{x},True) for x in initial),(source,target,"撤证"))
    return dict(target=target,sign=value[1],source_inputs=len(first),extra_inputs=len(missing-first),
                withdrawals=len(initial),without_bridge=run(initial,False),with_bridge=run(initial,True))


def _alternatives(read):
    # 只改“白胎滑者难治”所承病类，不从白滑反推病名。候选读法依金鉴，不作校字。
    from .sh_limits import _hit
    old=read("SH07A.4@3")
    require(old["when"]==["and","脏结","白胎滑"],"129")
    alt=dict(old,when=["and","结胸","白胎滑"])
    tests=[]
    for db,cb,sign in product((False,True),repeat=3):
        facts=[x for x,b in zip(("脏结","结胸","白胎滑"),(db,cb,sign)) if b]
        tests.append(dict(facts=facts,received=_hit(old,facts),other=_hit(alt,facts)))
    # 预测或自述的内容可与后来所见相同，但并不强制当前所见。
    blocked=[]
    for k in ("SH07A.23@3","SH07A.24@2","SH12A.19@1"):
        f=read(k)
        patient=k.startswith("SH12")
        require(f["object"][1]=="结胸" and (f["relation"]=="自述" and f["mode"]=="否定" if patient
                else f["strength"]=="necessary"),k)
        readings=[]
        for force in (False,True):
            cases=[x for x in (False,True) if not force or x==(not patient)]
            readings.append(dict(force=force,possible_current=cases))
        blocked.append(dict(item=k,assume="患者自述的否定就是当次诊断" if patient else "预期结胸在当次已实现",
                            trials=readings,excluded_witness=patient))
    return dict(tongue=tests,unlicensed=blocked,
                water=_pair("SH11B.52@1","SH11B.52@6",read,("有水气",True)),
                boundary="第316条少阴四五日的判断可供本段真武汤；不自动送至金匮第13.10条，后者另论小便不利与渴。")


def generate(research,read,overrides):
    locs={l["key"]:l for l in research["locations"] if l["batch"][:2] in ("SH","JG")}
    rows={}
    for k,value,users,q,why in _rows():
        f=read(k)
        passage=_passage(locs,k)
        require(k not in rows and k not in overrides and q in passage["quote"] and
                f["object"][1]==("燥屎" if k=="SH08E.9@1" else value[0]) and f["mode"]==("陈述" if value[1] else "否定")
                and f["strength"]=="actual" and f["time_role"]!="result",k)
        rows[k]=dict(source=passage,reason=why,
                     tests=[dict(_pair(k,x,read,value),source_text=_passage(locs,x)) for x in users])
    extra=("SH07A.23@3","SH07A.24@2","SH12A.19@1","SH11B.52@1","SH11B.52@6","JG13.15@2")
    require("有水气" in read("JG13.15@2")["when"] and "渴" in read("JG13.15@2")["when"],"第13.10条")
    return dict(bindings={k:list(v) for k,v in BIND.items()},items=rows,
                candidates=_alternatives(read),evidence=_literature(),
                other_sources={k:_passage(locs,k) for k in extra},
                limits="同一患者、同义项及同一所指时段；沿用实际病史与脉位，不强认同名主体。计数仅指所举两步路径，未检查其他证明路径。")


def verify(research,read,overrides,data):
    require(generate(research,read,overrides)==data,"伤寒判断转用")
    for row in data["items"].values():
        for test in row["tests"]:
            require(test["with_bridge"] and not test["without_bridge"] and
                    test["withdrawals"]==test["source_inputs"]+test["extra_inputs"],test["target"])
    cand=data["candidates"]
    require(sum(t["received"]!=t["other"] for t in cand["tongue"])==2,"白胎滑所系")
    for r in cand["unlicensed"]:
        require(r["item"] not in BIND and r["excluded_witness"] in r["trials"][0]["possible_current"]
                and r["excluded_witness"] not in r["trials"][1]["possible_current"],r["item"])
