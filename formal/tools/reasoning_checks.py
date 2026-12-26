"""以整数、分数和小模型独立复算校读与冲突条件。"""
from fractions import Fraction
from itertools import product, accumulate
import re

from check_data import require

def ratio(row):
    return Fraction(row["numerator"],row["denominator"])

def check_arithmetic(doc,findings):
    index=doc["research"]["arithmetic"]
    require(len(index)==len({r["reading"] for r in index})==13,"校读目录缺项或有重号")
    adopted={}
    for entry in index:
        name=entry["reading"]
        require(entry["originals"] and all(k in findings for k in entry["originals"]),name+" 原读断链")
        data=findings[name]["data"]
        require(data["basis"] and data["witnesses"] and data["original"] is not None,name+" 缺少校勘依据")
        for citation in data["witnesses"]:
            require(all(citation[k].strip() for k in ("book","section","quote","url")),name+" 文献字段缺失")
        adopted[name]=data["adopted"]

    half=ratio(adopted["X15.fraction"])
    require(half*Fraction(1,3)==Fraction(2,9),"括注乘式")
    volume=adopted["X15.emended"]
    pieces=[350,240+63+half,100+75,93+Fraction(1,8)]
    scale=volume["per_he"]
    require(scale==24 and [q*scale for q in pieces]==volume["parts"],"器官容量分项不符")
    require(sum(pieces)==Fraction(volume["total"],scale)==
            volume["whole_he"]+Fraction(volume["remainder"],scale),"容量合计不符")
    rear=adopted["NJ42.parallelWater"]
    require(rear["per_he"]==scale and rear["water"]==(63+half)*scale and
            rear["sum"]==volume["total"] and rear["grain"]==240*scale and
            sum(rear["taisu_parts"])-rear["taisu_stated"]==rear["taisu_gap"]==
            (5+half)*scale,"后段水量或太素口径混用")
    dims=adopted["LS30.parallel"]
    require(dims["small"]==3200 and dims["from_stomach"]==260+3200+2100+280 and
            dims["from_lips"]==dims["from_stomach"]+9+35+160,"测量起点错误")
    rates=adopted["LS15.reckoning"]
    require([r["breaths"] for r in rates]==[10,270,540,2700,13500],"日行数时间点有误")
    for t in rates:
        for daily in (1008,1000):
            expected=Fraction(t["breaths"]*daily,13500)
            r=t["day"+str(daily)]
            require(ratio(r)==expected==r["whole"]+Fraction(r["residual"],r["denominator"]),
                    "日行数精确换算错误")
    check_stations(adopted["LS74.remainders"],findings["LS74.cycles"]["data"]["day"])
    check_transfers(adopted["NJ53.seventh"],findings["NJ53.steps"]["data"])
    heat=adopted["SW60.parallel"]
    require(heat["groups"]==[25,8,8,8,10] and sum(heat["groups"])==heat["total"]==59,
            "水热穴论缺组")
    marks=adopted["LS19.margin"]
    solutions=[]
    for r in marks["trials"]:
        total=sum([12,8,r["foot"],6,10,6,1,1,r["margins"],1,2,2])
        require(total==r["total"],"热病篇痏数不符")
        if total==59:solutions.append((r["foot"],r["margins"]))
    require(solutions==[(marks["foot"],marks["margins"])]==[(8,2)] and marks["total"]==59,
            "热病篇分支不符")
    calendar=adopted["LS77.calendar"]
    ends=list(accumulate([46,46,46,45,46,46,46,45]))
    require(calendar["inclusive_ends"]==ends and calendar["total"]==ends[-1] and
            calendar["day_after"]==1+ends[-1]%9,"宫次与日数不符")
    vessels=adopted["SW56.duplicated"]
    for row in vessels:
        require(row["net"]==row["gross"]-sum(row["repeated"]) and
                row["matches"] is (row["net"]==365),"气府扣重不符")
    require([r["gross"] for r in vessels if r["matches"]]==[390,386],"两组注家的口径混淆")
    lead=adopted["SW56.preceding"]
    require(lead["with_four"]==lead["subtotal"]+4==364 and lead["with_both_sides"]==366 and
            lead["required_extra"]==5 and
            lead["unidentified"]==365-lead["with_four"],"气穴四名计数不符")
    check_years(doc,findings)
    return len(index)

def check_years(doc,findings):
    """以底本原字、六政岁名和两种传本独立复算。岁名集合相等还不足以证明次序。"""
    old=findings["SW71B.years"]["data"]
    rev=findings["SW71B.restored"]["data"]
    years=rev["adopted"]
    lines={r["line"]:r for r in doc["research"]["locations"] if r["book"]=="素问"}
    case=next((r for r in doc["research"]["readings"] if r["id"]=="SWB.1727.a"),None)
    require(case and case["decision"]=="采用" and case["keys"]==[lines[i]["key"] for i in (1727,1728)],
            "六元补读没有对应前后原文")
    require(rev["original"]==old and len(old["逐年"])==28 and len(years)==30,
            "六元原表和补表必须分存")
    earlier=[y for g in findings["SW71A.schedule"]["data"] for y in g["年位"]]
    names=[y for row in years for y in row["years"]]
    require(len(earlier)==len(names)==len(set(names))==60 and set(names)==set(earlier),
            "六元与六政岁名不符或有重漏")
    require(old["缺列"]==[y for y in earlier if y not in {v for g in old["逐年"] for v in g["岁"]}]
            ==["丙辰","丙戌","丁巳","丁亥"],"后表缺列岁名不符")
    stem,branch="甲乙丙丁戊己庚辛壬癸","子丑寅卯辰巳午未申酉戌亥"
    sky="少阴火 太阴土 少阳相火 阳明金 太阳水 厥阴木".split()
    conv=str.maketrans("阳阴宫","陽陰宮")
    for i,row in enumerate(years):
        pair=[stem[j%10]+branch[j%12] for j in (i,i+30)]
        middle="太少"[i%2]+["宫土","商金","羽水","角木","徵火"][i%5]
        roles=[sky[i%6],middle,sky[(i+3)%6]]
        require(row["years"]==pair and [row[k] for k in ("sky","middle","earth")]==roles,
                f"六元第 {i+1} 组的次序或上中下不合")
        a,b,c=[s.translate(conv) for s in roles]
        if i in (22,23):
            require(row["local_line"] is None and row["reading"]==case["id"],"补行误记作底本文字")
            witnesses=[w for w in case["sources"] if w["quote"].startswith("".join(pair)+"歲")]
            require(sorted(w["book"] for w in witnesses)==["素问吴注","黄帝素问直解"] and
                    all(w["evidence"]=="传本" and re.search(f"上{a}.*?中{b}運.*?下{c}",w["quote"])
                        for w in witnesses),"两个补行须各有两本的三位全文依据")
            require(set(pair)<=set(findings["SW71B.same"]["data"]["天符"]),"补读与上临段不合")
        else:
            j=i if i<22 else i-2
            n=1706+j
            require(row["reading"] is None and row["local_line"]==n and
                    old["逐年"][j]==dict(行=n,岁=pair,上=roles[0],中=middle,下=roles[2]) and
                    re.search(f"{'、'.join(pair)}歲?[，。]上{a}，中{b}運，下{c}",lines[n]["text"]),
                    f"第 {n} 行原读被替换或回指错误")

def check_stations(result,raw):
    scale=result["per_round"]
    rows=result["stations"]
    require(scale==70 and [r["n"] for r in rows]==[1,2,3,4,5,6,7,14] and
            [(r["n"],r["stated_tenths"]) for r in rows]==
            [(r["stations"],r["bodyTenths"]) for r in raw],"卫气行观测点与原表不符")
    for r in rows:
        n=r["n"]
        actual=Fraction(r["by_station"],scale)
        uniform=Fraction(r["uniform"],scale)
        require(actual==Fraction(r["stated_tenths"],10)==n*Fraction(18,10) and
                uniform==n*Fraction(25,14) and actual-uniform==Fraction(n,70),
                "卫气行每舍与均分混用")
    d=result["day_body_tenths"]
    n=result["night_organ_tenths"]
    require(d==n==14*18-25*10==2 and result["combined_tenths_if_commensurate"]==d+n==4,
            "昼夜余分与合计混用")

def check_transfers(result,raw):
    path=list("心肺肝脾肾心肺肝")
    require(result["seven_positions"]==path[:7]==raw[1]["按传所胜续行"] and
            result["seven_transfers"]==path==raw[2]["按传所胜续行"] and
            raw[0]["按传所胜续行"]==path[:6] and
            result["yu_order"]==list("木火土金水木火") and
            result["successive_fixed_length"] is False,"七传的不同计数混用")
    rows=result["recipients"]
    require([r["start"] for r in rows]==path[:5],"五种起点不全")
    for i,r in enumerate(rows):
        receivers=(path[:5]*3)[i+1:i+7]
        require(r["first_five"]==receivers[:5] and r["six"]==receivers and
                len(set(receivers[:5]))==5 and receivers[0]==receivers[-1],
                "七传的起病和受传混用")

def possible():
    """固定各题的分书条件，独立列举足以覆盖各次撤前提的有限见证。"""
    bits=(False,True)
    for t,strong,safe,real,add in product(bits,repeat=5):
        exc=t and strong and safe
        if exc and add or not exc and not real:continue
        yield "X01", [t,strong,safe,real,not real or add]
    # 用两个对象表示五类中的湿温、温病与后书两层。三个非空集都可取任一非空子集。
    for damp,warm,named_damp,named_all in product((1,2,3),repeat=4):
        if named_damp & named_all != named_damp:continue
        yield "X04",[damp & named_damp == damp, named_all & warm == named_all, not (damp & warm)]
    # 两个冬春记录只在人物和冬季都合并时共用结果谓词。
    for person,year,cold,stored,warm,ill in product(bits,repeat=6):
        if cold and not warm or person and year and stored and ill:continue
        yield "X05",[person,year,cold,stored,not warm or ill]
    for spasm,stiff,initial,assigned,damp,wind in product(bits,repeat=6):
        if spasm and stiff and not assigned or initial and spasm and damp and not wind:continue
        yield "X06",[spasm,stiff,initial,not assigned or damp,not(spasm and damp and wind)]
    # 固定东方实、西方虚和否定目的。木欲实才要求金平木，目的不自动实现。
    for tendency,ought,actual in product(bits,repeat=3):
        if tendency and not ought:continue
        yield "NJ75",[tendency,not ought or actual,not actual]
    # 两时点各有三种汗候。汗大出蕴含出汗，不能反向推出。
    for now,later in product(range(3),repeat=2):
        for same in bits:
            yield "X16",[now==0,(now if same else later)==2,same]
    # 条文和注文分别给出一条痛、一条不痛。为三维坐标中的每点独立赋值。
    for p,r,t in product(bits,repeat=3):
        for state in range(0,256,2):  # 第零位固定不痛
            if state & (1 << (4*p+2*r+t)):
                yield "WB01I",[not p,not r,not t]

def check_minimal(findings):
    masks={}
    for code,values in possible():
        masks.setdefault(code,[]).append(values)
    require(set(masks)=={k.split(".")[0] for k in findings if k.endswith(".minimum")},
            "最小前提专题与复算清单不合")
    n=0
    for code,models in masks.items():
        data=findings[code+".minimum"]["data"]
        names=data["premises"]
        require(len(set(names))==len(names)==len(models[0]),code+" 假设项缺失")
        actual={tuple(t["active"]):t["conflict"] for t in data["trials"]}
        require(len(actual)==len(data["trials"])==2**len(names),code+" 缺条件组合")
        for keep in product((False,True),repeat=len(names)):
            selected=tuple(name for name,on in zip(names,keep) if on)
            witness=any(all(not need or holds for need,holds in zip(keep,model)) for model in models)
            require(actual[selected] is (not witness),code+" 撤去后的相容性与独立见证不同")
            n+=1
    return n


def check_alignment(rows,other,first):
    """对齐单书表，以血、气两个分量重算六经全部子集，不把次序不同当异义。"""
    conv=str.maketrans("陽陰氣","阳阴气")
    def profile(text):
        t=text.translate(conv)
        pairs={thing:state for state,thing in re.findall("([多少])([血气])",t)}
        require(len(t)==4 and pairs.keys()=={"血","气"},"常数未列足两项")
        return pairs["血"]+"血"+pairs["气"]+"气"
    sw={r["前提"][0]["显示名"]:profile(r["判断"]["显示名"])
        for r in first["条件与对照"]["条件表"] if r["行"]==518}
    ls=[{n.translate(conv):profile(v) for n,v in other[label]} for label in ("chapter65","chapter78")]
    require(len(sw)==6 and sw.keys()==ls[0].keys()==ls[1].keys(),"常数经名不齐")
    for variant,record in enumerate(rows):
        values={k:[v,ls[0][k],ls[1][k]] for k,v in sw.items()}
        if variant: values["少阴"][1]="多血少气"
        expected=[dict(经名=k,血气形志=a,五音五味=b,九针论=c) for k,(a,b,c) in values.items()]
        diff=[k for k,v in values.items() if len(set(v))>1]
        require(record["常数"]==expected and record["分歧"]==diff,"血气常数或少阴异读错置")
        trials=record["对齐"]
        out={tuple(r["同值范围"]):r["相容"] for r in trials}
        require(len(out)==len(trials)==64 and sum(out.values())==[16,8][variant],"血气同值组合缺项")
        for mask in product((False,True),repeat=6):
            subset=tuple(x for x,keep in zip(sw,mask) if keep)
            require(out.get(subset) is all(len(set(values[k]))==1 for k in subset),"错误合并异篇读数")
    return 128


def check_new_studies(doc,findings,files):
    d={k:r["data"] for k,r in findings.items()}
    stats={}
    stats["血气对齐组合"]=check_alignment([d["X19.conflict"],d["X19.selection"]],
            d["LS78.amounts"],d["SW21.columns"])
    # 依次按病名配对。两篇胃、肾的行序不同。
    rings=d["X18.days"]
    origins=d["SW65.transfer"]
    ls={r["raw"].replace("腎","肾"):r for r in d["LS42.routes"]}
    require(len(rings)==len(ls)==len(origins)==7 and rings==d["X18.hours"],"病传配对缺项")
    for row,a in zip(rings,origins):
        k=a["起病"]
        b=ls[k]
        part=[v["after"] for v in b["visits"]]+[b["persistent"]]
        amended="晏晡" if k=="肾" else b["summer"].replace("蚤食","早食")
        require(row=={"起病":k,"素问日数":a["日间隔"],"灵枢日数":part,"素问总日":sum(a["日间隔"]),
                      "灵枢总日":sum(part),"素问冬":a["冬"],"灵枢冬原词":b["winter"],
                      "素问夏":a["夏"],"灵枢夏原词":b["summer"],"灵枢夏校读":amended}
                and part[:3]==a["日间隔"][:3] and a["夏"]==amended and
                sum(a["日间隔"])-sum(part)==(4 if k=="胃" else 0),"病传日间隔或时称错配 "+k)
    years=d["X17.branches"]
    earlier=d["SW71A.schedule"]
    all_years=[y for g in earlier for y in g["年位"]]
    require(years["单年读"]==["己亥"] and
            years["岁支读"]==[y for y in all_years if y[1] in "巳亥"]==
            years["厥阴原表"]==next(g["年位"] for g in earlier if g["司天"]=="厥阴") and
            sorted("".join(years["岁支配对"]))==sorted("子丑寅卯辰巳午未申酉戌亥") and
            years["丁巳终气"]==years["己亥终气"]==["畏火司令"],"年名与岁支读法混淆")
    fifth=d["X16.adopted"]
    for label,n,s in (("原引",45,"汗大出"),("校读",45,"汗不出"),("灵枢",2416,"汗不出")):
        r=fifth[label]
        require(r["line"]==n and r["requires"]==["热病",s,"呕","下血"] and
                r["options"]==["不可刺"],"第五禁刺条件不合 "+label)
    dates=d["X20.measures"]
    song=d["SH07B.formulas"][0]
    jin=d["JG12B.formulae"]["forms"][0]
    require(dates["主列原词"]==[x["raw"] for x in song["ingredients"]]==
            [x["name"] for x in jin["items"]]==["芫花","甘遂","大戟"] and
            jin["line"]==2218 and song["line"]==656,"十枣汤主列、方后或同名方混计")
    quotes=files["伤寒杂病论"]
    require(all(s in quotes[n] for n,s in [(658,"取八合"),(658,"強人服一錢匕"),(2220,"取六合"),
            (2220,"強人服一錢七分"),(2220,"不下者"),(658,"若下後病不除者")]),"两方的量或前件被改写")
    require(dates["对照"]==[{"校初取量":a,"校强人量":b,"取量原词":"八合" if a else "六合",
                 "强人量原词":"一錢匕" if b else "一錢七分","同伤寒两项":a and b}
                 for a,b in product((False,True),repeat=2)] and
            d["X20.repeat"]=={"伤寒条件":["下后","病不除"],"金匮条件":["不下"]},"量词或再服条件误并")
    stats["联合新增问题"]=sum(k[:3] in ("X16","X17","X18","X19","X20") for k in d)
    # 两处校读的否定方向均须回查。
    pulse=d["NJ57.attachment"]
    require(pulse["原读"]["条件表"]!=pulse["校读"]["条件表"] and
            pulse["校读"]["逐例"][2]["本表可得"]==["阴阳俱浮","浮之滑","沉之散涩"] and
            pulse["校读"]["逐例"][3]["本表可得"]==[],"浮沉两项所承不合")
    balance=d["NJ75.adopted"]
    for old,new in zip(balance["原读"]["条件表"],balance["校读"]["条件表"]):
        require(old["条件"]==new["条件"] and new["判断"]==[s.replace("欲令金不得平木","欲令金得平木")
                for s in old["判断"]],"目的项以外的规则被改动")
    w=files["温病条辨"]
    shift=d["WB06C.displacement"]
    q=shift["移读原词"]
    require(w[1576].count(q)==1 and w[1580].count("斷寒門中")==1 and
            shift["复原两处"]==["有五志過極之臟氣","此溫暑之斷"+q+"寒門中，兼風而自汗者，即禁汗"] and
            shift["复原两处"][0] in w[1576].replace(q,"") and
            shift["复原两处"][1] in w[1580].replace("斷寒門中","斷"+q+"寒門中"),"错简移读没有复原两处")
    require(d["WB02F.orScope"]["前列四候"]==["寒热","不饥","吞酸","形寒"] and
            [r["requires"] for r in d["WB02F.orScope"]["原表"]]==
            [r["requires"] for r in d["WB02F.branches"]["paths"] if r["line"]==669],"寒湿两或的原表丢失")
    require(d["SW46.rest"]["底本"]=="寄则安" and d["SW46.rest"]["校读"]=="倚则卧不安","安与不安被合并")
    count=d["WB01I.count"]
    names=[s.split("（")[0] for s in w[411].split("　")]
    require(len(set(names))==len(names)==35 and count["主列原词"]==names and count["原称"]==36 and
            count["比较"]==[{"另计醋":v,"另计蜜":h,"合计":len(names)+v+h}
                         for v,h in product((False,True),repeat=2)],"化癥回生丹主列或辅料重复计算")
    require(d["JG01B.tallies"]["并集"]==[{"重合":n,"病名数":5*18+6*18-n} for n in range(91)],
            "脏腑两列误作无重名合计")
    harm=d["JG06.injuries"]
    require(harm["伤因"]==["食伤","忧伤","饮伤","房室伤","饥伤","劳伤"] and
            harm["反例"]==["食伤"]+harm["共用条件"],"诸伤合取与择一未区分")
    require(d["JG12A.coughReading"]=={"校读":["胁下痛引缺盆","转甚"],"原读":["胁下痛引缺盆","辄已"],
            "缺咳嗽":["胁下痛引缺盆"]},"痛势的两种读法误接")
    require([t["可得"] for t in d["JG12B.exception"]]==[["加杏仁"],["不内麻黄"],["不内麻黄","厥"],[]],
            "遂痹的例外被扩大")
    expected=[{"有毒":a,"宜制":b,"可":(a is True and b is True),"禁":(a is False or b is False)}
               for a,b in product((None,False,True),repeat=2)]
    require(d["BC000.otherwise"]==expected,"未知条件误作不尔")
    parity=[]
    for note,near,sweat in product((False,True),repeat=3):
        ban=sweat!=note
        parity.append({"据王注":note,"近":near,"汗":sweat,"禁奇":ban,
                       "可选奇偶":[] if near==ban else ["奇" if near else "偶"]})
    require(d["SW74C.order"]==parity,"经文、注文的奇偶禁句混淆")
    return stats
