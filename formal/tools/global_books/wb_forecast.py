"""吴氏及所引文献的预断。保留陈述、肯否、引述层和原断语，仅分清判断与事件发生。"""
from global_ledger import require

# 按所断之事及上下文选取。引文即使有预断，也不因此自动成为吴氏采纳的规则。
_GROUPS=(
 ("forecast","七八日为诊时，一日半、一日及其后第四日为预断。喘甚者死也在热病预后文内。",
  "00B.18@10 00B.18@11 00B.18@13 00B.18@15"),
 ("forecast","原病篇引热病生死之断。吴氏下文另论虽有死征而犹有生者，不能作已观察到的生死。",
  "00B.19@2 00B.20@2 00B.20@3 00B.20@5 00B.20@15"),
 ("forecast","热病九不刺逐证预断生死。禁刺另有分项，不能据禁令断言死亡。第五证汗出异读沿用原校读。",
  "00B.21@2 00B.21@4 00B.21@6 00B.21@8 00B.21@10 00B.21@13 00B.21@15 00B.21@17 00B.21@19"),
 ("forecast","两脉争见据以断死期，三日是预断的期限，未记具体死亡事件。",
  "00B.22@2 00B.23@2 00B.33@44 00B.33@52"),
 ("forecast","注文以阴未耗尽、热入骨髓、舌本烂而热不止分别论生死，不作已见结局。",
  "00B.25@10 00B.30@8 00B.33@26"),
 ("forecast","交、汗脉不应及失志为引文中断死之据。虽愈必死另有明示必然语气。",
  "00C.1@3 00C.2@11 00C.2@13 00C.2@15"),
 ("possible","其寿可立而倾明言可，限病留不去的危险。","00C.2@10"),
 ("forecast","五脏热病据气逆断死期，日干属所断日期。吴氏另释逢所不胜之日。",
  "00C.4@12 00C.5@16 00C.7@11 00C.9@13 00C.11@13 00C.13@12"),
 ("forecast","虚甚则死为预断。引经与吴氏论三消饮的各自前件不互补。",
  "00C.22@1 01A.20@51 01A.20@92"),
 ("forecast","两支死不治与注文皆主死合读为危证预断。保留整句，不拆作独立禁令。",
  "01B.26@3 01B.26@4 01B.27@11"),
 ("forecast","分别就小儿暑痫误治、转筋入腹预断病势，所言迅速不表示已发生。",
  "01D.54@7 01I.56@19"),
 ("forecast","误表后舌上津回、正胜及战汗得失各有生死之断，不以判断冒充已见结果。",
  "03A.5@6 03A.12@8 03C.2@10 03C.2@11"),
 ("forecast","去死不远是少阴温病本支预断，未给定天数。","03B.2@10"),
 ("expected","疟病以当字言所期，下文仍列不瘥之问。所引金匮与吴氏解释分别保留，必俟另论。",
  "03G.23@15 03G.23@16 03G.23@33"),
 ("forecast","汗论分别由不出、再发致痉及熏灼汗不出断死，各守原前件。",
  "04A.3@6 04A.3@9 04A.3@11"),
 ("forecast","张石顽所述稍迟不救为产后黑色鼻衄预断。保留引述。","05B.2@40"),
 ("forecast","吴氏针对所述小儿连咳用大黄断言其害，未在此记述具体小儿已死亡。",
  "06E.2@19"),
)
_CHANGES={"WB"+k:(mode,basis) for mode,basis,keys in _GROUPS for k in keys.split()}


def bind(loc,it,out):
    k=it["id"]
    if k not in _CHANGES:return out
    strength,basis=_CHANGES[k]
    require(it["mode"]=="陈述" and out.get("strength","actual")=="actual",k)
    out["strength"]=strength
    out.setdefault("bind",{})["previous_strength"]="actual"
    out["basis"]=" ".join(filter(None,(out.get("basis"),basis)))
    return out


def verify(g,research):
    from global_math import freeze
    from global_program import content
    refs=g["citations"]
    p=g["program"]
    def read(k):return g["formulae"][refs[k]["formula"]]
    source={it["id"]:it for loc in research["locations"] if loc["book"]=="温病条辨" for it in loc["items"]}
    for k,(strength,basis) in _CHANGES.items():
        f=read(k)
        ref=refs[k]
        require(f["strength"]==strength and f["mode"]==source[k]["mode"]=="陈述"
                and f["args"].get("previous_strength")=="actual" and basis in ref.get("basis",""),k)
        # 保留旧式作对照，不将它作为另一条规则放入同一配置。
        old=content(k,dict(f,strength="actual"))
        new=content(k,f)
        require(new[0]==strength and old[0]=="actual" and old[1:]==new[1:],k)
        if ref["use"]=="quotation":
            require(not ref.get("laws"),("引用误作本次实际规则",k))
            continue
        rows=[p["laws"][j] for j in ref["laws"] if p["laws"][j][2]=="direct"]
        require(rows and all(h>0 and freeze(p["atoms"][h])==freeze(new) and k in sources
                             for _,h,_,sources in rows),("预断后件",k))
    # 第五证：X16 只对读禁刺条件，不能把汗出异文或禁令当成死亡事实。
    k="WB00B.21@10"
    alt=g["parameters"][k]["original"]
    require(alt["strength"]=="forecast" and alt["when"]==["and","汗大出","呕","下血"] and
            read(k)["when"]==["and","汗不出","呕","下血"] and read("WB00B.21@12")["strength"]=="forbidden",
            "第五禁刺证两读")
    for i,limit in ((10,"一日半死"),(11,"一日死")):
        f=read("WB00B.18@"+str(i))
        require(f["time_role"]=="guard" and f["time"]["days"]==[7,8] and f["object"][1]==limit,limit)
    for k,day in zip(("4@12","7@11","9@13","11@13","13@12"),("庚辛","壬癸","甲乙","丙丁","戊己")):
        f=read("WB00C."+k)
        require(f["time_role"]=="result" and f["time"]["phase"]==day and f["when"]==["and","气逆"],day)
    require(read("WB03G.23@16")["when"]==["and","十五日不瘥"] and
            read("WB03G.23@17")["mode"]=="设问" and "病當愈" in source["WB03G.23@33"]["quote"],"疟病设不瘥")
    # 反例均取现有分项。预后评价、已经记述的经过、数量概括、明示必然和停止条件分别保留。
    for mode,keys in (
        ("necessary","00B.25@11 00C.2@17 03G.23@34"),
        ("expected","00B.18@9 00B.18@14 02G.30@3 03C.16@1"),
        ("possible","00B.20@8 00B.30@9 00B.31@4 00B.32@4"),
        ("actual","00A.3@13 00B.28@6 00B.31@2 01B.20@8 01B.20@9 01D.49@2 01I.24@25 01I.24@30 "
                  "02K.7@9 02K.7@10 02K.7@19 02K.58@1 03C.12@4 03G.16@5 05C.4@24 05B.2@36 06E.4@73")):
        for key in keys.split():require(read("WB"+key)["strength"]==mode,("不可一律弱化",key))
