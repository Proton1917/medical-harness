"""在同一组版本及量纲参数下拼接原表与跨书全称约束。固定模型范围后才计算相容性。"""
from collections import defaultdict
from itertools import product
from fractions import Fraction

from global_bridges import group,test,implies,taxonomy,moisture,after_dose,verify_stop
from global_ledger import require
from global_solver import solve,cover,verify,verify_cover


def equality(a,b):
    return [["-"+a,b],[a,"-"+b]]


def blood(read,alt=False):
    """每经的血、气各一位。每种读法重编全表，不允许逐例换掉少阴。"""
    sources=[f"SW21.51@{n}" for n in range(2,8)]+[
        f"LS64.23@{n}" for n in range(9,16) if n!=(13 if alt else 14)]+[
        f"LS78.8@{n}" for n in range(1,13)]
    table=defaultdict(dict)
    items=defaultdict(list)
    groups=[]
    names=["血气形志","五音五味","九针论"]
    for k in sources:
        f=read(k)
        a=f["args"]
        require(f["predicate"]=="channel_amounts",k)
        context=a["context"]
        ch=a["channel"]
        items[ch].append(k)
        clauses=[]
        for code,term in (("blood","blood_high"),("qi","qi_high")):
            if term in a:
                atom=f"channel/{ch}/{code}/{context}"
                require(type(a[term]) is bool and (code,context) not in table[ch],atom)
                table[ch][code,context]=a[term]
                clauses.append([atom if a[term] else "-"+atom])
        groups.append(group("amount."+k,[k],clauses,"按原篇、经名和分量读取固定值。"))
    for ch,pairs in table.items():
        require(set(pairs)==set(product(("blood","qi"),names)),ch)
        clauses=[c for code in ("blood","qi") for name in names[1:]
                 for c in equality(f"channel/{ch}/{code}/{names[0]}",f"channel/{ch}/{code}/{name}")]
        groups.append(test("same."+ch,items[ch],clauses,"三篇同经的血、气两分量都必须相同。"))
    return groups


def courses(read,findings):
    expected=findings["X18.days"]["data"]
    routes={}
    for row in expected:
        who=row["起病"]
        days=[]
        refs=[]
        for n in range(6,13):
            for u in findings["X18.days"]["evidence"]:
                if u["key"]!=f"SW65.{n}":continue
                # 同一段可有不止一个症候，用分段参数消去重复计时。
                pos=1
                steps={}
                while True:
                    k=f"SW65.{n}@{pos}"
                    try:f=read(k)
                    except KeyError:break
                    pos+=1
                    a,t=f["args"],f["time"]
                    if a.get("origin")!=who or not t or t["op"]!="day_gap":continue
                    refs.append(k)
                    require(steps.setdefault(t["step"],t["count"])==t["count"],k)
                if steps:
                    require(sorted(steps)==[1,2,3,4,5] and steps[1]==0,who)
                    days=[steps[i] for i in range(2,6)]
        later=[]
        hours={}
        for n in range(1,55):
            k="LS42.3@"+str(n)
            f=read(k)
            if f["args"].get("origin")!=who or f["mode"]=="异文":continue
            refs.append(k)
            t=f["time"]
            if t and t["op"]=="day_gap":later.append(t["count"])
            if f["relation"]=="死时":hours[f["args"]["season"]]=f["object"][1]
        require(days==row["素问日数"] and later==row["灵枢日数"] and days[:3]==later[:3],
                ("病传对齐",who,days,later))
        require(sum(days)==row["素问总日"] and sum(later)==row["灵枢总日"],who)
        routes[who]=dict(sources=refs,first_three=days[:3],final=[days[3],later[3]],
                         sums=[sum(days),sum(later)],winter=[row["素问冬"],row["灵枢冬原词"]],
                         summer=[row["素问夏"],row["灵枢夏原词"],row["灵枢夏校读"]])
        require(hours.get("夏")==row["灵枢夏校读"],(who,hours,row["灵枢夏校读"]))
    require(len(routes)==7 and {k for k,x in routes.items() if x["sums"][0]!=x["sums"][1]}=={"胃"},
            "X18 七路末候")
    return routes


def minimal(read):
    # 各组固定背景采用相应专题明示的观察，不将试设的开关当成新史实。
    pre=["NJ77.3@1","NJ77.3@2","JG01A.2@2","JG01A.2@3","JG01A.2@4"]
    require(read(pre[3])["unless"]==read(pre[4])["when"]==["and","四季","脾旺","不受邪"],"实脾例外")
    def family(name,sources,background,assumptions):
        rows=[group(name+".base",sources,background,"固定该题列出的释义与情形。")]
        rows.extend(test(name+"."+term,sources,cs,term) for term,cs in assumptions)
        return rows
    x01=family("X01",pre,
        [["liver.seen"],["-liver.seen","spleen.forecast"],["-spleen.forecast","fortify.qi"],
         ["season","fortify"],["strong","fortify"],["resistant","fortify"],
         ["-season","-strong","-resistant","-supplement"]],
        [("时令适用",[["season"]]),("脾旺",[["strong"]]),("不受邪",[["resistant"]]),
         ("实脾气转实脾",[["-fortify.qi","fortify"]]),("实脾转补脾",[["-fortify","supplement"]])])
    winter=["SW03.14@6","SW05.10@24","SW03.22@2","WB00B.4@4","WB00B.7@2"]
    require(read(winter[0])==read(winter[1]) and read(winter[0])["strength"]=="necessary" and
            read(winter[2])["mode"]=="否定","冬伤寒两引及藏精")
    x05=family("X05",winter,
        [["-cold","spring.warm"],["-stores","-spring.illB"],
         ["-same.course","-same.winter","-spring.illA","spring.illB"],
         ["-same.course","-same.winter","spring.illA","-spring.illB"]],
        [("病程对齐",[["same.course"]]),("同冬",[["same.winter"]]),("冬伤于寒",[["cold"]]),
         ("藏精",[["stores"]]),("温病推出病温",[["-spring.warm","spring.illA"]])])
    spasm=["SW74D.3@2","WB06A.15@7"]
    require(read(spasm[0])["when"]==["and","痉","项强"] and read(spasm[1])["strength"]=="necessary","初起湿痉")
    x06=family("X06",spasm,
        [["-spasm","-stiff","assigned"],["-spasm","-onset","-damp.cause","wind.cause"]],
        [("痉",[["spasm"]]),("项强",[["stiff"]]),("初起",[["onset"]]),
         ("归湿推出有湿因",[["-assigned","damp.cause"]]),("有湿因即排除风因",[["-damp.cause","-wind.cause"]])])
    metal=["NJ75.3@4","NJ75.3@22","NJ75.3@23"]
    require(read(metal[2])['mode']=="异文" and read(metal[1])['object'][1]=="金得平木","金平木目的")
    nj=family("NJ75",metal,[["east.full"],["-wood.full","ought"],["purpose.prevent"]],
        [("东方实推出木欲实",[["-east.full","wood.full"]]),
         ("应当平木必实现",[["-ought","levelled"]]),("不平木目的必实现",[["-purpose.prevent","-levelled"]])])
    pain=["WB01I.13@1","WB01I.14@1","WB01I.14@2"]
    require("不痛" in read(pain[0])["when"] and read(pain[1])["object"][1]=="头痛","痛处")
    analogy=family("WB01I",pain,[["-pain.text"],["pain.analogy"],
       ["-same.person","-same.site","-same.instant","-pain.analogy","pain.text"]],
       [("同一对象",[["same.person"]]),("同一痛处",[["same.site"]]),("同一时点",[["same.instant"]])])
    needle=["LS19.37@92","WB00B.21@11","WB00B.21@12"]
    require(read(needle[0])["when"]==read(needle[2])["when"]==["and","汗不出","呕","下血"]
        and read(needle[1])["when"]==["and","汗大出","呕","下血"],"禁刺前件")
    fifth=family("X16",needle,[["heat"],["vomit"],["blood"],["-sweat.much","sweat.w"],
         ["-same.time","-sweat.w","sweat.l"],["-same.time","sweat.w","-sweat.l"],
         ["sweat.l","needle.ban"],["-sweat.much","needle.ban"]],
        [("灵枢分支成立",[["-sweat.l"]]),("温病原引分支成立",[["sweat.much"]]),("时点相同",[["same.time"]])])
    return dict(X01=x01,X04=taxonomy(read),X05=x05,X06=x06,NJ75=nj,WB01I=analogy,X16=fifth)


def numerical(read,findings):
    salt=findings["X15.emended"]["data"]["adopted"]
    require(salt["total"]==sum(salt["parts"])==22123 and salt["per_he"]==24,"X15 容量")
    totals=[]
    for a,b in product((12,16),repeat=2):
        parts=24*(350+240+63+100+75+93)+3+a
        stated=921*24+b
        totals.append(dict(small=a,total=b,computed=parts,stated=stated,gap=parts-stated))
    require([w["gap"] for w in totals]==[3,-1,7,3],"小肠分数")
    # 方文主列及后续用量。拒绝按药名擅作数值换算。
    x20= ["SH07B.6@6","SH07B.6@9","JG12B.5@5","JG12B.5@9","JG12B.5@6","JG12B.5@10"]
    measures=[[(a["unit"],a["numerator"],a["denominator"]) for a in read(k)["args"]["quantity"]["terms"]] for k in x20]
    require(measures[0:2]==measures[2:4] and measures[4:]==[[("合",6,1)],[("钱",1,1),("分",7,1)]],"十枣汤两用量")
    x07=[read("NJ01.4@"+str(i))["args"]["quantity"]["numerator"] for i in range(4,9)]
    require(x07==[30,30,60,13500,50] and x07[2]*x07[3]==x07[4]*sum(findings["X07.length"]["data"]["sections_cun"])*10,"周身行度")
    return dict(routes=courses(read,findings),volume=dict(trials=totals,unit="合",scale=24,
              adopted=salt["total"],parts=salt["parts"]),shizao=dict(sources=x20,measures=measures),
              length=dict(unit="分",breath=x07[2],daily_breaths=x07[3],daily_rounds=x07[4],total=x07[2]*x07[3]))


def comparison(read,findings):
    legacy=minimal(read)
    groups=[g for rows in legacy.values() for g in rows]
    alt=blood(read,True)
    regular=blood(read)
    trials=[cover(rows) for rows in legacy.values()]
    require(sum(t["total"] for t in trials)==128 and sum(t["sat"] for t in trials)==121,"七组旧组合")
    for (key,rows),x in zip(legacy.items(),trials):
        old=findings[key+".minimum"]["data"]
        switch=[g for g in rows if g["optional"]]
        require(len(switch)==len(old["premises"]) and x["unsat"]==1 and
                len(x["conflicts"])==1 and len(x["conflicts"][0]["enabled"])==len(switch),key)
        for trial in old["trials"]:
            chosen=[g["id"] for g,word in zip(switch,old["premises"]) if word in trial["active"]]
            require((solve(rows,chosen)["status"]=="unsat")==trial["conflict"],(key,chosen))
    # 旧七题采用各自背景，重合处共用相同的开关。强统一仅作独立试验。
    mixed=groups+regular
    all_cases=cover(mixed)
    b=cover(regular)
    a=cover(alt)
    require(b["sat"]==16 and a["sat"]==8 and all_cases["sat"]==16*31**3*7**4,"血气表或联合覆盖")
    return dict(features=numerical(read,findings), historical=[
        dict(topic=k,compatible=t["sat"],profiles=t["total"]) for k,t in zip(legacy,trials)],
        combined=dict(groups=mixed,coverage=all_cases),
        variant=dict(groups=alt,coverage=a),amounts=dict(groups=regular,coverage=b))
