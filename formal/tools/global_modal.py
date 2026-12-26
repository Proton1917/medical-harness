"""记录“必”的管辖范围。依标注对象和原文切片逐处判断，避免把同一长句其余判断一概强化。"""
from global_ledger import require

# 一行多项时，明示受“必”管辖的判断。另有先行条件、目的、预期、反问与他人主张。
DIRECT = set("""
SW00.6@22 SW00.14@8 SW03.14@6 SW05.10@22 SW05.10@23 SW05.10@24 SW05.10@26 SW05.51@3
SW08.65@8 SW12.12@18 SW12.12@19 SW12.40@1 SW12.55@7 SW12.60@8 SW19.46@3
SW19.62@8 SW19.67@17 SW19.67@18 SW19.69@4 SW19.75@10 SW19.78@5 SW21.28@6 SW25.26@6
SW29.7@2 SW31.4@6 SW31.34@16 SW31.46@2 SW31.48@1 SW31.50@1 SW31.50@2 SW31.52@4
SW35.12@9 SW35.21@9 SW35.21@10 SW35.23@1 SW35.25@1 SW35.28@1 SW35.44@4 SW35.44@15
SW39.3@1 SW39.3@2 SW39.3@3 SW39.33@1 SW46.40@2 SW46.45@5 SW56.6@2 SW56.37@6 SW56.37@9
SW62.20@4 SW62.69@6 SW63.4@1 SW63.36@12 SW66.17@6 SW74C.33@22 SW75.31@8 SW75.33@14
SW72.18@17 SW73.9@1 SW73.9@2
LS01.8@29 LS01.8@34 LS01.25@7 LS04.25@10 LS08.8@17 LS08.8@26 LS08.10@13 LS08.10@14
LS08.10@27 LS10.25@2 LS10.41@1 LS10.41@2 LS33.4@31 LS37.2@19 LS42.9@1 LS42.9@37
LS42.16@1 LS42.18@4 LS42.22@6 LS47.30@9 LS47.33@12 LS47.33@13 LS50.2@21 LS55.3@16
LS56.14@12 LS66.2@18 LS74.5@3 LS74.6@1 LS74.6@2 LS74.14@13 LS74.21@26
LS74.21@53 LS77.10@1 LS78.10@31 LS78.12@5 NJ69.8@9 NJ69.8@10 NJ69.13@2
WB00A.13@12 WB00A.13@21 WB00A.17@4 WB00B.4@2 WB00B.4@3 WB00B.4@4 WB00B.8@3
WB00B.24@2 WB00B.25@11 WB00B.33@21 WB00C.2@17 WB00C.5@12 WB00C.16@1 WB00C.25@3
WB01A.8@34 WB01A.8@43 WB01A.19@14 WB01A.20@7 WB01A.20@8 WB01A.20@9 WB01A.20@90
WB01B.8@28 WB01C.1@2 WB01C.1@3 WB01C.2@4 WB01C.2@14 WB01D.3@20 WB01D.12@3
WB01D.16@3 WB01D.17@17 WB01E.6@10 WB01H.3@8 WB01H.6@4 WB01H.6@5 WB01I.2@39
WB01I.2@42 WB01I.3@24 WB01I.3@32 WB01I.4@12 WB01I.23@4 WB01I.23@9 WB01I.23@10
WB01I.23@11 WB01I.25@3 WB01I.27@9 WB02A.4@3 WB02A.4@20 WB02A.28@6 WB02B.13@4
WB02B.32@1 WB02B.40@10 WB02B.40@14 WB02B.40@16 WB02C.21@6 WB02C.21@14 WB02C.29@1
WB02C.35@1 WB02C.35@3 WB02D.10@2 WB02D.10@5 WB02D.11@4 WB02D.13@11 WB02D.13@12
WB02F.3@20 WB02G.19@13 WB02H.4@1 WB02H.4@3 WB02H.36@4 WB02H.51@3 WB02I.7@8
WB02J.5@5 WB02K.59@2 WB02K.69@4 WB03A.4@8 WB03A.4@10 WB03A.7@2 WB03A.8@22 WB03A.8@30
WB03A.18@3 WB03C.2@1 WB03C.2@4 WB03D.20@28 WB03E.16@19 WB03E.24@18 WB03F.3@28
WB03F.26@20 WB03F.27@39 WB03F.37@12 WB03F.42@64 WB03F.44@11 WB03F.44@12 WB03F.44@13
WB03F.44@14 WB03F.44@15 WB03G.23@2 WB03G.23@23 WB03G.23@34 WB03H.6@14 WB03H.41@9
WB03H.46@4 WB03H.46@8 WB04B.9@53 WB04B.9@69 WB04B.11@12 WB04B.11@13 WB04B.13@3
WB04C.2@10 WB04C.6@20 WB04C.6@21 WB05A.7@15 WB05A.7@16 WB05B.2@42 WB05B.2@51
WB05B.2@71 WB05B.4@10 WB05B.6@9 WB05B.10@21 WB06A.15@7 WB06B.17@23 WB06B.22@1
WB06B.25@31 WB06B.25@33 WB06C.2@11 WB06C.6@16 WB06D.2@26 WB06D.4@6 WB06D.8@28
WB06E.4@44 WB06E.4@84 WB06E.4@85 BC000.11@3
""".split())
NEGATED=set("""SW19.41@2 SW25.32@12 SW74C.2@2 SW79.30@6 LS04.2@26 NJ78.3@1
WB01A.20@76 WB01C.12@14 WB01D.11@24 WB01D.17@12 WB01E.4@4 WB02E.14@2 WB02I.22@36
WB02K.2@13 WB03A.34@3 WB03B.12@3 WB03D.33@3 WB03D.33@4 WB03D.43@9 WB03E.24@9 WB03E.24@24
WB03F.53@8 WB04A.7@68 WB05A.11@21 WB06B.14@35 WB06B.17@17""".split())
# 同一引文中的“必”不落在这些处置上。
OTHER=set("""SW31.13@1 SW35.44@3 SW35.44@13 SW35.44@14 SW65.3@2 SW65.3@3 SW70B.38@14
SW71A.31@75 SW74B.40@44 SW74C.19@5 SW74C.19@6 SW79.28@4 SW79.28@5 SW79.28@6
LS25.2@8 LS50.10@12 LS50.10@14 LS64.16@10 LS64.16@11 LS64.16@12 LS66.17@2 LS66.17@3
LS66.17@4 LS66.17@5 LS66.17@6 LS66.17@7 LS71.6@18 LS71.6@19 LS71.6@20 LS71.6@22
LS71.16@30 LS71.16@31 LS71.16@32 LS71.16@33 LS71.16@38 LS71.16@39 LS71.16@40 LS71.16@41
LS71.16@42 LS71.16@43 LS71.16@44 LS71.16@45 LS74.21@33 LS74.21@34 LS74.21@35
LS74.21@47 LS74.21@48 LS74.21@49 LS74.21@50 LS74.21@54 LS78.3@50 LS78.20@3 LS78.20@4
LS78.20@5 LS78.20@6 LS78.20@7 LS78.20@9
WB00A.13@22 WB00C.17@5 WB00C.17@6 WB01A.20@73 WB01A.20@74 WB01A.20@75
WB01B.8@29 WB01D.17@16 WB01I.4@13 WB01I.4@14 WB01I.4@15 WB01I.23@12 WB01I.27@8
WB02C.29@2 WB02C.35@2 WB02C.35@4 WB02E.16@13
""".split())
# 分项的主要结论另有所指，另存被“必”限定的判断，不能丢掉或误加到主结论上。
NESTED={
 "SW19.37@5":("病之且死","先传至所不胜"),
 "SW19.75@7":("知病脉","先知经脉"),
 "SW42.61@7":("热厥例","数醉或饱入房"),
 "LS37.2@16":("立明堂","阙庭张"),
 "LS74.10@14":("手坚按两鼻窍而疾偃","声应于针"),
 "LS78.11@9":("贼风入","腠理开"),
 "WB01A.16@2":("不依法","病不除"),
 "WB02B.44@16":("病久","入络"),
 "WB02C.30@2":("无汗不能自通","热发黄"),
 "WB02E.16@13":("邪久羁","归血络"),
 "WB02H.52@8":("攻里致洞泄寒中","转坏证"),
 "WB03B.2@49":("不知人身阴阳相抱","未识仲景用鸡子黄之妙"),
}
POSSIBLE_MUST={"SW31.13@2","SW74D.14@11","WB00C.17@7"}


def modal_scope(it,out):
    key=it["id"]
    if "必" not in it["quote"]:
        return
    args=out["bind"]
    mode=it["mode"]
    if key in DIRECT:
        if mode in ("陈述","否定"):
            if it["relation"] in ("预期","预见","法当") and not out.get("strength")=="necessary":
                args["forecast_strength"]="necessary"
            else:
                out["strength"]="necessary"
    elif key in NEGATED:args["negated_modality"]="necessary"
    elif key in NESTED:
        a,b=NESTED[key]
        args["embedded_implication"]=dict(fact=a,requires=b,strength="necessary")
    elif key in POSSIBLE_MUST:args.update(outer="possible",inner="necessary")
    elif mode=="宜" and key[:2] in ("SW","LS","WB") and key not in OTHER:
        args["obligation"]="required"
    elif mode=="设问":args["question_scope"]="necessity"
    elif key in ("WB02D.13@4","WB02D.13@5","WB00C.3@1","WB00B.6@50"):
        args["attributed_modality"]="necessary"
    elif key in ("WB03I.7@20","WB03I.7@21","WB05C.12@1"):
        args["condition_strength"]="necessary"


def registry(items,read):
    require(all(k in items and "必" in items[k]["quote"] for k in DIRECT|NEGATED|OTHER|NESTED.keys()|POSSIBLE_MUST),
            "必字适用范围定位失效")
    out={}
    for k,i in items.items():
        if "必" not in i["quote"]:continue
        f=read(k)
        a=f["args"]
        scope=next((tag for tag in ("negated_modality","embedded_implication","obligation","forecast_strength",
                         "scope_options","outer","condition_strength","attributed_modality","question_scope","embedded_strength")
                         if tag in a),None)
        if scope is None:scope="head" if f["strength"]=="necessary" else "other_clause"
        out[k]=scope
    return out
