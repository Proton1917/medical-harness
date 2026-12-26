"""《难经》十六难有是与无是。对同一组明确证据比较读法，不向公共规则添加诊断门槛。"""

from collections import Counter
from itertools import product
from math import comb

from global_books import nj_classes
from global_ledger import require

_SOURCES=(
    ("難經經釋","十六难肝例","是，指上文病證而言。如無此病證，則雖見肝脈，而受病實不在肝也。",
     "无是可以与已得肝脉同存。否定本次受病在肝，不否定所见脉。"),
    ("難經集註","十六难丁氏肝例","有此內外證。即肝也。無是者。非也。",
     "是回指内外证。没有另列多少项才够。"),
    ("難經集註","十六难丁氏心例","有其證者。心之病。無其證者。即非也。",
     "判断对象为心之病，非否定已经见到的心脉。"),
    ("難經集註","十六难丁氏脾例","此經所說。文至不明。未敢盡注其說。以俟後賢。",
     "丁氏在辨内外证所属时存疑，不能由此造出分组权重。"),
    ("難經集註","十六难虞氏","腑之病主於外。故有外證。臟之病主於內。故有內證也。",
     "脏腑内外是一种注释，不直接等于外证、内证、其病为三个独立计分栏。"),
    ("難經古義","第十六旧同","按此篇所言內外證。非謂病證表裡。即謂診候內外也。",
     "另一说按诊察方式区分。"),
    ("難經古義","第十六旧同","肝曰臍左有動氣。心曰臍上。脾曰當臍。肺曰臍右。腎曰臍下。是即切也。",
     "腹部按诊有五处，不能把它们当成取脉的五个位置。"),
    ("難經本義","十六难肝例","得肝脈，診得弦脈也。",
     "给出得脉的一种解释。本项试验固定原文的得肝脉，不补具体取脉位置。"),
    ("難經集註","十六难虞氏肝例","虞曰。肝脈弦軟而長。",
     "与单取弦相比还列软、长。仅给弦时，不能不选读法便认作已得肝脉。"),
    ("難經本義","十六难肝例","按之牢者，若謂其動氣，按之堅牢而不移，或痛也。",
     "按之回指动气。痛是否另需不能只按列项数决定。"),
    ("難經經釋","十六难肝例","牢者，氣結而堅。痛者，氣鬱而滯。",
     "分释牢与痛，未规定达到其中一项即是。"),
    ("難經疏證","十六难肝例","經釋。四肢滿為句。是。蓋筋急則覺四肢滿脹也。諸家四肢滿閉為句。",
     "断句会改变证据的划分。沿用项目闭癃案。"),
    ("難經經釋","十六难肺例","《素，刺禁論》：「肺藏於右」，臍右，肺之位也。",
     "肺例只取右侧按诊。"),
    ("難經本義","十六难肾例","腎氣不足則為恐，陰陽相引則為欠。",
     "本表依旧案分恐与欠。若合成一项，计数门槛的分母也变。"),
)
_READINGS={
    "endpoints":"沿用既有充分条件。全组明见才肯定，全组明否才否定，其间不判。",
    "not_all":"将无是读成不全。全具肯定，任一项明否就否定。未记仍未定。",
    "inner_outer":"只以外证、内证两栏全见或全无为准。其病一栏仍记但不作门槛。",
    "each_group":"试以三栏各至少明见一项为足。要否定则须有一栏全被明否。",
    "threshold":"试验所有整数门槛 k。明见数达到 k 才肯定，连未知全补为有也达不到 k 才否定。",
}
_ROLES=("外证","内证","病候")


def _verdict(yes,no):
    require(not (yes and no),"有是与无是同时成立")
    return "是" if yes else "非" if no else "未定"


def _values(groups):
    # 每组为（全组项数，明见数，明否数）。明否与未知在每次计数中分开。
    n,a,b=map(sum,zip(*groups))
    m,c,d=map(sum,zip(*groups[:2]))
    return dict(endpoints=_verdict(a==n,b==n),not_all=_verdict(a==n,b>0),
                inner_outer=_verdict(c==m,d==m),
                each_group=_verdict(all(x for _,x,_ in groups),any(y==z for z,_,y in groups)),
                affirmative_through=a,negative_from=n-b+1)


def _counts(n):
    for a in range(n+1):
        for b in range(n-a+1):
            yield (n,a,b),comb(n,a)*comb(n-a,b)


def _tally(sizes):
    # 按三栏内明见、明否、未知的个数归并。每一项仍按原证据的身份计入组合数。
    n=sum(sizes)
    totals={name:Counter() for name in _READINGS if name!="threshold"}
    thresholds=[Counter() for _ in range(n)]
    different=0
    for entries in product(*(_counts(z) for z in sizes)):
        groups,factors=zip(*entries)
        weight=factors[0]*factors[1]*factors[2]
        value=_values(groups)
        for name,c in totals.items():
            c[value[name]]+=weight
        if value["endpoints"]!=value["not_all"]:
            different+=weight
        for k,counts in enumerate(thresholds,1):
            counts[_verdict(value["affirmative_through"]>=k,value["negative_from"]<=k)]+=weight
    require(totals["endpoints"]=={"是":1,"非":1,"未定":3**n-2} and
            different==3**n-2**n-1 and thresholds[-1]==totals["not_all"],sizes)
    require(all(sum(c.values())==3**n for c in [*totals.values(),*thresholds]),sizes)
    return dict(assignments=3**n,readings={k:dict(c) for k,c in totals.items()},
                thresholds=[dict(k=k,counts=dict(c)) for k,c in enumerate(thresholds,1)],
                incomplete_changes=different)


def evaluate(row,assumed,exam,token,pulses,observations):
    """取脉事件单独编号。不同患者、病程、诊次、取脉事件或错处按诊不拼接。"""
    if not assumed:
        return {"status":"未给假令"}
    if (exam,token,row["pulse"]) not in pulses:
        return {"status":"未得本例脉"}
    by_role={name:[] for name in _ROLES}
    observed=set(observations)
    conflicting=[]
    for s in row["signs"]:
        atom=(exam,token,s["term"],s["site"])
        pos=(*atom,True) in observed
        neg=(*atom,False) in observed
        if pos and neg:
            conflicting.append(s["id"])
        by_role[s["role"]].append((pos,neg))
    if conflicting:
        return dict(status="同证有无并给",conflicts=conflicting)
    groups=[(len(entries),sum(p for p,_ in entries),sum(q for _,q in entries))
            for entries in by_role.values()]
    return dict(status="已得本例脉",groups=[list(g) for g in groups],**_values(groups))


def _examples(row):
    exam=("甲","本病程",1)
    token=1
    pulse={(exam,token,row["pulse"])}
    signs=row["signs"]
    full=[(exam,token,s["term"],s["site"],True) for s in signs]
    absent=[(*e[:-1],False) for e in full]
    pressure=next(j for j,s in enumerate(signs) if s["site"])
    others=[v for v in full if v[3] is None]
    point=full[pressure]
    examples={}
    def test(title,obs,assumed=True,pulses=pulse):
        answer=evaluate(row,assumed,exam,token,pulses,obs)
        examples[title]=answer
        return answer
    require(test("全有",full)["endpoints"]=="是" and test("全无",absent)["endpoints"]=="非","两端")
    require(test("仅得脉",[])["endpoints"]=="未定","只得脉")
    test("只给外证内证",[v for s,v in zip(signs,full) if s["role"]!="病候"])
    test("每栏第一项",[full[next(j for j,s in enumerate(signs) if s["role"]==r)] for r in _ROLES])
    test("前三项外证",full[:3])
    test("只给面色",[v for v in full if v[2].startswith("面")])
    test("只缺按诊",others)
    test("只否按诊",[*others,absent[pressure]])
    test("只见按诊其余明否",[point,*[v for v in absent if v[3] is None]])
    test("按诊正反并给",[*full,absent[pressure]])
    test("未给假令",full,False)
    test("另次得脉",full,pulses={(exam,2,row["pulse"])})
    test("另一脏脉",full,pulses={(exam,token,"得心脉" if row["label"]!="心" else "得肝脉")})
    for label,e,t,site in (
        ("他人",("乙","本病程",1),token,point[3]),("他病程",("甲","另一病程",1),token,point[3]),
        ("另诊",("甲","本病程",2),token,point[3]),("另次取脉",exam,2,point[3]),
        ("异处按诊",exam,token,"脐上" if point[3]!="脐上" else "脐左")):
        answer=test(label,[*others,(e,t,point[2],site,True)])
        require(answer==examples["只缺按诊"],label)
    require(examples["前三项外证"]["affirmative_through"]==examples["每栏第一项"]["affirmative_through"]==3
            and examples["前三项外证"]["each_group"]=="未定" and
            examples["未给假令"]["status"]=="未给假令" and
            examples["另一脏脉"]["status"]==examples["另次得脉"]["status"]=="未得本例脉",row["label"])
    require(examples["只否按诊"]["endpoints"]=="未定" and examples["只否按诊"]["not_all"]=="非"
            and examples["只缺按诊"]["not_all"]=="未定" and examples["每栏第一项"]["each_group"]=="是"
            and examples["只给外证内证"]["inner_outer"]=="是"
            and examples["按诊正反并给"]["conflicts"]==[signs[pressure]["id"]],row["label"])
    # 每种计数假说都能与相邻门槛分开，不据此认定经文使用计数。
    for j in range(1,len(full)):
        trial=evaluate(row,True,exam,token,pulse,[*full[:j],*absent[j:]])
        require(trial["affirmative_through"]==j and trial["negative_from"]==j+1,(row["label"],j))
    return examples


def _local(row):
    # 只给可分辨两读的输入。未记痛不算明否痛。书中合词仍按一项，试验不移入正式表。
    label=row["label"]
    first=next(s for s in row["signs"] if s["site"])
    n=len(row["signs"])
    result=dict(site=first["site"],pressure=first["id"],example="余项全见，本处按之牢，痛未记。",
                intact="待合词证据",pain_optional="可补足",both_required="仍未定",
                condition="以本义肝例试按之牢为主、痛可有，若移到其余四例，另需同文同义。")
    if label=="肝":
        result["pulse"]=dict(given="仅有弦，软长未给",simplified="本义可取",combined="虞注列弦软而长，仍缺两项",
                            limit="仅示按注文还原脉名时所需条件不同。原假令已得肝脉，不重复加证。")
    if label=="肾":
        terms=[s["term"] for s in row["signs"]]
        require("善恐" in terms and "善欠" in terms,"肾外证")
        result["segmentation"]=dict(separate=n,together=n-1,phrase="善恐欠",limit="合写不自动相当于任一有即可。")
    return result


def generate(research,read,overrides):
    cases=nj_classes.generate(research,read,overrides)["classes"]
    lines={l["key"]:l for l in research["locations"] if l["batch"]=="NJ16"}
    groups=[]
    for row in cases:
        key=row["positive"].split("@")[0]
        loc=lines[key]
        label=row["label"]
        require("假令得"+("腎" if label=="肾" else label)+"脈" in loc["text"] and
                "無是者非也。" in loc["text"] and "按之牢若痛" in loc["text"],key)
        parts={r:[s for s in row["signs"] if s["role"]==r] for r in _ROLES}
        sizes=[len(z) for z in parts.values()]
        groups.append(dict(key=key,line=loc["line"],quote=loc["text"],organ=label,pulse=row["pulse"],
                           positive=row["positive"],negative=row["negative"],parts=parts,sizes=sizes,
                           trials=_examples(row),local=_local(row),tally=_tally(sizes)))
    return dict(groups=groups,readings=_READINGS,
                evidence=[dict(book=b,section=s,quote=q,scope=m,url=f"https://jicheng.tw/tcm/book/{b}/index.html")
                          for b,s,q,m in _SOURCES],
                target="假令已得某脉的本次诊察中，所受之病是否归于该脏。否定不取消已得脉的前提。",
                scope="脉名来自假令。取脉事件编号只用于保持同一次证据归属，不假定左右手、寸关尺位置或浮沉取法。按之依本处动气回指，腹部位置不同不能通用。",
                count_scope="每项按明见、明否、未知三值计。各栏依本项目现有分项，按之牢若痛不拆。计数未假设所有输入能在人体同时发生。",
                interval="各门槛试验中，k 不大于 affirmative_through 则肯定，不小于 negative_from 则否定。中间未定。未登记的证据不得改成明否。",
                result="五种存档注本能说明所指和部分词义，未找到缺一即非、每栏一项或若干项即足的明确门槛。原表只取全有、全无两端作为充分条件。")


def verify(research,read,overrides,data):
    require(data==generate(research,read,overrides),"十六难分读重放")
    require([x["sizes"] for x in data["groups"]]==[[3,2,4],[3,2,3],[4,2,7],[4,2,2],[3,2,4]],
            "十六难分栏")
