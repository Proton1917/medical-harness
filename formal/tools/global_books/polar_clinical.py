"""同一次病候观察的明确肯否。原文、时相、受药和已有各支分别保留。
句中省略的受事只按本条补足，不按前后缀对全表作替换。
"""
from global_ledger import require

BASIS={
    ("不逆","逆"):"《灵枢·终始》LS08.19与《素问·诊要经终论》SW12.64同在太阴终候，以逆与不逆分面赤、上下不通。只对齐这两处的太阴终，不移给四海、形尽满或肝肾热病。",
    ("不逆","得逆"):"LS33.3海论的“得逆者敗”与得顺相对，LS08.19太阴终的“不逆”承善呕。两处所逆不同。",
    ("不通","通"):"SW62.8所通为志意。LS08.9为内关不通，SW12.64承上下不通，SH08C.1第208条腹大满，WB01I.24车某服后不通。不能以志意通否定其余任一项。",
    ("不治","治"):"SW25.21“月郭空而治”专论月候下施治。SW19.38顺传、SW71A.14时气病候及WB02A.5上中焦传变的“不治”未都指此时施治，且有未治与不能治的歧义。",
    ("弗治","治"):"SW19.40在肺传肝、肝传脾等各段重说弗治。SW25.21所论月郭空时施治未与其中某一步同次，不据通用治字合并。",
    ("经络不通","经络已通"):"SW21.53形数惊恐的“經絡不通”与SW70B.38“夫經絡以通，血氣以從”按现行释读对读。只在同人同次就经络通否互斥，已通不排除过去不通。",
    ("少气","得气"):"SH14.16第397条虚羸少气与LS08.17少气为所见。NJ78.3得气在针刺语境，所指不是患者气量的多少。",
    ("不言","能言"):"SW46.64弦缕脉下“不言”与病善言相对，未说不能发声。LS26.3喉痹分不能言与能言，不能以没有言语代言语能力丧失。",
    ("不得卧","得卧"):"JG07.32喘不得卧、SH11B.9第303条心烦不得卧、WB03B.1少阴温病不得卧可能涉及卧位或寐。WB02G.17为霍乱转筋加味方后“得臥則勿令服”，不作所有不得卧的反面。",
    ("无病","病"):"SW71C.62–63承犯寒犯热之问，先无病而后生病。病人、就诊与当时现病另辨，不以事前无病排斥犯后有病。",
    ("无病","有病"):"SW71C.63“無者生之，有者甚之”承SW71C.62“願聞無病者何如”，两支共用犯寒热前的病况。SW19.38五脏有病不自动取得这次背景。",
    ("无病","已病"):"LS77.11“兩實一虛，病則為淋露寒熱”是虚风伤人时所论已病。SW71C.63所论犯寒热前状态与其时序不同。",
    ("咳不止","咳止"):"SW74C.16清复、WB01I.11–12汗后及表凉退的咳不止与JG14B.5病水案咳止，限同一次咳是否已止。先前有咳不排除后来咳止，不凭止咳目标推已止。",
    ("不开","开"):"LS08.9阴阳俱溢“不開則血脈閉塞”，SW42.4“腠理開則洒然寒”。不开的对象未明为腠理，二者不能互否。",
    ("身无痛","身痛"):"LS19.36痱“身無痛者，四肢不收”，否定同一身体疼痛。对读SH06B.11第62条身疼痛，沿用身痛整体观察，不扩大成全身各部位逐一无痛。",
    ("不出","出"):"LS60.19酸气不出而留胃与SW56.5少阴络“其出者”主语不同，不能把出入活动一概相斥。",
    ("不解","解"):"SH01.21论病解所见，SH06B.35、39论发汗或下后病不解。SH05B.31初服桂枝汤反烦不解、WB03D.5竹叶玉女煎再服，须依给药事件。WB02I.21湿热不解也不与任意脉病之解互否。",
    ("不愈","愈"):"SH06A.48第54条时发热自汗不愈与SH13.5历经不愈是病程所见。WB01I.53、WB03F.47的愈作为各方停用界限，未给同次同病不能互否。",
    ("柴胡证不罢","柴胡证罢"):"SH06C.41下后“若柴胡證不罷者”与SH09.6第267条“柴胡湯證罷”都论当时该证是否已罢。柴胡汤病证史、谵语及先前处置仍归各支。",
    ("不往来寒热","往来寒热"):"SH07A.5第130条明说“不往來寒熱”，否定的是整个往来寒热。不能分别否定恶寒、发热，也不从藏结病名推知没有此候。",
    ("无阳","得阳"):"SH07B.7第153条阴阳气并竭与SW35.6疟气得阳而外出所论不同，后者不证明患者并无阳虚或亡阳。",
    ("项不强","项强"):"SH07B.42第166条“頭不痛，項不強”有两处独立明否。项不强与SH07A.6项亦强是同一项候的两面，不能并入头痛或泛称强。",
    ("手足不逆冷","手足逆冷"):"SH11A.13第292条与SH11A.16第295条同在少阴篇，手足不逆冷否定手足逆冷整项，不推出手足温，不把吐利条件移给第295条。",
    ("不烦","烦"):"SH11A.19第298条“不煩而躁者”仅否定烦，仍有躁。按同次对举，不令不烦否定躁或所有复合烦证。",
    ("面少赤","面赤"):"SH12B.28第366条与JG17B.11第17.34条“面少赤”保留程度，不能判为无面赤，也不从一般面赤反推程度。",
    ("无血","血"):"SH15.3、SH20.3“濇則無血”论涩脉的血分。JG16.25、29按先便后血或先血后便辨远近，所指为下血事件。",
    ("病不解","病解"):"WB03D.5“病解停後服，不解再服”为同方前服后的一对。WB01A.19银翘散方后不解与SH15.18发汗后病不解，不能充当竹叶玉女煎服后的判断。",
    ("冲气未止","冲气已止"):"JG14B.5第14.21条“當先攻擊衝氣，令止，乃治咳”给出先后。只在同一阶段反向，允许先未止后已止；令止是目标，不能作为止的实测依据。",
    ("无脓","有脓"):"JG18.11“有膿當下，如無膿，當下血”是同一肠痈有无脓的两支；保留预期语气，不把耳中有脓、目候或服后下脓当作这一前件。",
    ("未差","差"):"JG23.10三物备急丸“如未差”与JG19.17甘草粉蜜汤“差即止”分别绑定本方反应。SH12B.29及JG17B.6另设下利不差，与两方未指定同一次。",
    ("不知","已知"):"WB01G.6白虎加桂枝汤明说“得汗為知，不知再服，知後仍服一劑”，本方据得汗取肯否。其他方的不知限该方未见所求反应，不一律改为无汗。",
    ("厥不回","厥回"):"WB02F.30茵陈四逆汤“厥回止後服”与“盡劑，厥不回，再作服”须分别保留服后与尽剂阶段。WB01I.55霹雳散另有痛止等合取限制。",
    ("少阴","得阴"):"WB03A.7、17的少阴是温病所论归属，SW35.6得阴是疟气内薄的条件。少字不表示明否。",
    ("不效","得效"):"WB03F.40葶苈大枣泻肺汤“得效，減其制，不效，再作服”是同方对举。WB03F.30小青龙汤“得效，緩後服，不知，再服”另属本方。",
    ("不兼风寒","兼风寒"):"WB03F.42饮咳稀痰“兼風寒則難出”与“不兼風寒則易出”同次对举。否定兼风寒这一条件，不据以分别否定风或寒。",
    ("少阴虚","阴虚"):"WB03G.34“少陰虛，則八脈亦虛”保留少阴限定。NJ57.9阴虚及SH06D.21阴虚都不能靠少字作其反面。",
    ("无他证","有他证"):"WB03H.2及WB03H.6上条回指的他证相对酒客久痢。WB03A.13“雖有他證，後治之”相对误用升散，所排除的证候范围不同。",
    ("非伤寒","伤寒"):"WB04B.3按确属伤寒与非伤寒分师法。LS13.7足厥阴之筋“傷於寒則陰縮入”说受寒，不能读作已被判属伤寒。",
    ("出血少","出血"):"WB04B.9去血不多是刀伤轻重与血量，SW63.16出血承该处刺法。少不等于没有，两处事件也不同。",
    ("病不衰","病衰"):"WB04C.6“見病不為藥衰”是药后病势，SW35.39足太阴疟“嘔已乃衰”系发作阶段。不能以一次呕已后的衰判定用药有效。",
}

BIND={}
SUBJECTS={}
NOTES={}


def _set(keys,word,positive,truth=False,bearer=None,reason=None):
    for ref in keys.split():
        prefix,indices=ref.split("@")
        for i in indices.split(","):
            k=(prefix+"@"+i,word)
            require(k not in BIND,("临床条件重复",k))
            BIND[k]=(positive,truth,bearer) if bearer else (positive,truth)
            if reason:NOTES[k]=reason


# 只在本组终候中反转，既不把调四海之逆作呕逆，也不把面赤反推为逆。
_set("LS08.19@31 SW12.64@15","逆","逆",True,("condition","太阴终"))
_set("LS08.19@32 SW12.64@16","不逆","逆",False,("condition","太阴终"))
_set("SW12.64@17","不通","上下不通",True,reason="不通承上文上下不通，与《灵枢·终始》同段相合。")
_set("SW21.53@9,10","经络不通","经络已通")
_set("SW71C.63@1","无病","病",False,("condition","犯寒热"))
_set("SW71C.63@2","有病","病",True,("condition","犯寒热"))
_set("SW74C.16@42 WB01I.11@2,3 WB01I.12@12,13","咳不止","咳止")
_set("LS19.36@9","身无痛","身痛")
_set("SH06C.41@3,4,5,6","柴胡证不罢","柴胡证罢")
_set("SH07A.5@1","不往来寒热","往来寒热")
_set("SH07B.42@1,2,3","项不强","项强")
_set("SH11A.13@1","手足不逆冷","手足逆冷")
_set("SH11A.19@1","不烦","烦")
_set("JG14B.5@29","冲气未止","冲气已止")
_set("JG18.11@8","有脓","有脓",True,("lesion","肠痈"))
_set("JG18.11@10","无脓","有脓",False,("lesion","肠痈"))
_set("WB03F.42@16","不兼风寒","兼风寒")
_set("WB03H.2@1,2 WB03H.6@10,11","无他证","有他证",False,("condition","酒客久痢"))
_set("WB04B.3@9","非伤寒","确属伤寒",reason="本论起银翘散论先云“若真知確見其為傷寒”，再云“非傷寒者”。只限本段所辨。")
_set("LS13.7@13","伤寒","伤于寒",True,("site","阴器"))

# 病解限本病所指。服后不解只接本次方剂，病史不反转当前取值。
_set("SH06B.35@1,2 SH06B.39@1","不解","病解",reason="第68、69条分别明说病不解、病仍不解，保留汗后或下后的条件。")
_set("SH15.18@5","病不解","病解")
_set("SH05B.31@1,2,3,4","不解","病解",False,("prescription","桂枝汤"),
     "第24条取初服桂枝汤后反烦不解，未作为后来却与桂枝汤的服后反应。")
_set("WB01A.19@9","病不解","病解",False,("prescription","银翘散"))
_set("WB03D.5@7","病解","病解",True,("prescription","竹叶玉女煎"))
_set("WB03D.5@8","不解","病解",False,("prescription","竹叶玉女煎"))
_set("WB01I.53@14","愈","愈",True,("prescription","霹雳散"))
_set("WB03F.47@5","愈","愈",True,("prescription","桔半桂苓枳姜汤"))
_set("JG23.10@19","未差","差",False,("prescription","三物备急丸"))
_set("JG19.17@12","差","差",True,("prescription","甘草粉蜜汤"))

# 白虎加桂枝汤的得汗为知不通用。“知”沿用仲景方后既有的本方反应义。
_RESPONSES={
    "WB01B.13@2":"白虎汤","WB01C.19@11":"安宫牛黄丸","WB02A.33@5":"小承气汤",
    "WB02A.9@7":"大承气汤","WB02B.47@4":"宣白承气汤","WB02B.52@7":"牛黄承气汤",
    "WB02B.55@4":"增液承气汤","WB02G.38@4":"独胜散","WB02H.23@4":"新制桔皮竹茹汤",
    "WB03C.12@5":"桃仁承气汤","WB03C.15@5":"抵当汤","WB03D.19@6":"加减桃仁承气汤",
}
for _key,_rx in _RESPONSES.items():
    _set(_key,"不知","知",False,("prescription",_rx))
_set("WB01G.6@5","不知","得汗",False,("prescription","白虎加桂枝汤"))
_set("WB01G.6@6","已知","得汗",True,("prescription","白虎加桂枝汤"))
_set("WB03F.30@7","得效","得效",True,("prescription","小青龙汤"))
_set("WB03F.30@8","不知","得效",False,("prescription","小青龙汤"),
     "本方服一碗后，得效缓后服和不知再服相对，限这一次判断，不把其他方的知一概读为得效。")
_set("WB03F.40@4","得效","得效",True,("prescription","葶苈大枣泻肺汤"))
_set("WB03F.40@5","不效","得效",False,("prescription","葶苈大枣泻肺汤"))
_set("WB02F.30@4","厥回","厥回",True,("prescription","茵陈四逆汤"))
_set("WB02F.30@6","厥不回","厥回",False,("prescription","茵陈四逆汤"))
_set("WB02F.30@5","仍厥","厥回",False,("prescription","茵陈四逆汤"),
     "同方温服一杯后，厥回与仍厥分支。仍厥不等于已经尽剂，尽剂后再作服保留另一时相。")

_AFTER={k:v[2][1] for (k,w),v in BIND.items() if len(v)==3 and v[2][0]=="prescription"}


def bind(loc,it,out):
    """前药的反应依附该次给药，保留上一层全部时间、读法和条件。"""
    k=it["id"]
    if k in _AFTER:
        rx=_AFTER[k]
        args=out.setdefault("bind",{})
        require(args.get("prescription",rx)==rx,("方名与反应所指不符",k,rx))
        args.update(dose_event_required=True,prescription=rx)
        reason="反应限本次"+rx+"所问的前服，不由同名药、另一服次或未提反应代入。"
        if k.startswith("SH05B.31@"):reason="反烦不解指初服桂枝汤后，不是后来再次给予后的结局。"
        out["basis"]=" ".join(filter(None,(out.get("basis"),reason)))
    return out


# 每个分项的给定条件须在实际规则中以对应极性出现。受方与服后反应另核。
_PAIRS=(
    ("LS08.19@31","LS08.19@32"),("SW12.64@15","SW12.64@16"),
    ("SW70B.38@4","SW21.53@9"),("SW71C.63@2","SW71C.63@1"),
    ("JG14B.5@32","SW74C.16@42"),("SH06B.11@1","LS19.36@9"),
    ("SH09.6@1","SH06C.41@3"),("JG08.3@1","SH07A.5@1"),
    ("SW74D.3@2","SH07B.42@1"),("SH11A.16@1","SH11A.13@1"),
    ("SH06C.42@1","SH11A.19@1"),("JG14B.5@31","JG14B.5@29"),
    ("JG18.11@8","JG18.11@10"),("WB03D.5@7","WB03D.5@8"),
    ("WB01G.6@6","WB01G.6@5"),("WB02F.30@4","WB02F.30@5"),
    ("WB02F.30@4","WB02F.30@6"),("WB03F.30@7","WB03F.30@8"),
    ("WB03F.40@4","WB03F.40@5"),("WB03F.42@15","WB03F.42@16"),
    ("WB04B.3@8","WB04B.3@9"),
)

def verify(g,research):
    from global_math import freeze,normal_forms
    from global_program import norm
    from global_instantiation import signature,environment
    p=g["program"]
    c=g["citations"]
    names={freeze(x):i for i,x in enumerate(p["atoms"]) if i}
    watched={key for key,_ in BIND}
    originals={i["id"]:i for l in research["locations"] for i in l["items"]
               if i["id"] in watched and l["text"][i["start"]:i["end"]]==i["quote"]}
    def read(k):
        return g["parameters"].get(k,{}).get("selected",g["formulae"][c[k]["formula"]])
    def needs(k,mask=4):
        return [set(p["laws"][j][0]) for j in c[k]["laws"]
                if p["laws"][j][2] in ("direct","record","existence") and p["laws"][j][3][k]&mask]
    def common(k):
        return set.intersection(*needs(k))
    bound={}
    for (k,w),(feat,yes,*context) in BIND.items():
        require(k in originals,("未能回指病候短引",k))
        atom=("observed_on",context[0],norm(feat)) if context else ("observed",norm(feat))
        x=names[atom] if yes else -names[atom]
        bound[k]=x
        found=False
        for bit,branch in ((1,"original"),(14,"selected")):
            f=g["parameters"].get(k,{}).get(branch,read(k))
            if not any((w,True) in row for row in normal_forms(f["when"])):continue
            found=True
            rows=needs(k,bit)
            require(rows and any(x in row for row in rows) and all(-x not in row for row in rows),
                    ("临床条件肯否或受事变化",k,w,bit))
            if k in _AFTER:
                spec=signature(f)
                require(f["args"]["prescription"]==_AFTER[k] and "dose_event" in spec["slots"],("前服实参",k))
                point={slot:0 for slot in spec["slots"]}
                point["prescription"]=_AFTER[k]
                if "preparation" in spec["slots"] and f["args"].get("preparation") is not None:
                    point["preparation"]=f["args"]["preparation"]
                actual=environment(f,point,spec)[0]
                for axis in ("person","dose_event"):
                    require(environment(f,dict(point,**{axis:1}),spec)[0]!=actual,("同人同服",k,axis))
        require(found,("临床条件未落到任何读法",k,w))
    for pos,neg in _PAIRS:
        minus=bound[neg]
        require(minus<0 and minus in common(neg) and -minus in common(pos),("分支未对举",pos,neg))
    require(read("WB01G.6@5")["args"]["response"]=="得汗" and
            read("WB01G.6@5")["args"]["response_present"] is False and
            read("WB01G.6@6")["args"]["response_present"] is True,"得汗为知")
    require(read("WB02F.30@4")["time"]["op"]=="after" and read("WB02F.30@6")["time"]["phase"]=="尽剂"
            and read("JG14B.5@29")["time"]["position"]=="先"
            and read("JG14B.5@31")["time"]["position"]=="后","异次及先后")
    require(bound["WB03F.40@4"]!=bound["WB03F.30@7"] and
            bound["WB03D.5@8"]!=bound["WB01A.19@9"] and
            bound["JG23.10@19"]!=-bound["JG19.17@12"],"他方前服误并")
    require(names["observed","躁"] in common("SH11A.19@1") and
            -names["observed","头痛"] in common("SH07B.42@1"),"不烦而躁或头不痛、项不强丢条件")
    require(bound["JG18.11@10"] in common("JG18.11@9"),"无脓前提未接回后件")
    return True
