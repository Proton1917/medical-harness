"""《灵枢》《难经》经脉、经筋、时令、天干和五味的同名主体。保留引文与异文的使用范围。"""

from collections import Counter

from global_ledger import require

_WITNESSES=(
    ("類經","诸经根结开阖病刺","足太陽下者根於至陰穴，上者結於睛明穴，故曰命門者目也。"),
    ("類經","诸经根结开阖病刺","足少陰下者根於湧泉，上者結於廉泉任脈穴也。"),
    ("類經","终始相关注","陽明行足跗之上，厥陰行足跗之內而在二經之中，少陰行足跗之下也。"),
    ("黃帝內經太素","终始相关平按","太陰在下《靈樞》、《甲乙》作少陰"),
    ("靈樞識","经筋第十三引张氏","太陽細筋散於目上。故為目上網。陽明細筋散於目下。故為目下網。"),
    ("類經","营卫三焦","太陰，手太陰也。太陽，足太陽也。內言營氣。外言衛氣。"),
    ("靈樞識","本输第二","少陽屬腎　甲乙作少陰。馬雲。少陽三焦也。"),
    ("類經","脏腑有相合三焦曰孤府","腎以水臟而領水府，理之當然，故腎得兼將兩臟。"),
    ("難經本義","七难","上文言三陽三陰之王脈，此言三陽三陰之王時，當其時則見其脈也。"),
    ("難經經釋","七难","若至日不當甲子，少陽之王大概以六十日，不復以甲子為限。"),
    ("難經經釋","三十三难","金屬陰，辛為陰金，志在從火，故曰非純。商於五音亦屬金。"),
    ("黃帝內經太素","调食","五走：酸走筋，辛走氣，苦走血，咸走骨，甘走肉，是謂五走。"),
)
_BASIS={
    "root":"根、结、络承本段同经。三阳之根由下文手足对举定位，三阴以本输肝、脾、肾诸井核足经。",
    "gate":"开阖枢总论三阴三阳的关系，只用经名。不能由开或枢唯一反推阴阳及某经。",
    "limb":"本段已明手足及经名，或有同段省称。共用主体不消去循行、表里、血气、标本和刺候的不同关系。",
    "terminal":"气绝段的省称承同段手足经。所称冬脉为足少阴的配属，不能改为司天。",
    "exam":"三脉动于足大指之间，按足经分辨其上下位置。太素末项另作太阴，所用底本作少阴。",
    "network":"足阳明之筋上合太阳，以经筋分目上下网。不能由此把经筋直接换作经脉或热病分期。",
    "cycle":"类经以手太阴主内、足太阳主外释营卫昼夜之行。采用此读，保留不分手足的较宽读法。",
    "quantity":"只识别经名，不脱离本篇的血气分量。若另要求各篇同经同值，仍比较原来的两种分量及少阴异读。",
    "taste":"取口味和饮食义。同味的初入、先走、所走、所入与多食之病均守原关系，不能由药味或天干推得多食。",
    "stem":"天干配手经或五行刚柔。天干有辛不等于食辛，辛当归庚不是药名。",
    "calendar":"冬至后所候的三阳三阴王时。与金匮只共用同一时令名，不移用夜半、日数、天气实况或司天配置。",
    "wind":"身之中于风是受风的情形。本句否定必然动脏，不能判必不动脏，也不径作伤寒分称或中风病名。",
}
_DEFER={
    "LS01.20@11":"少阳属肾，马氏指三焦，甲乙另作少阴。三焦之气、所属经及传本异字须另辨，暂不由一般少阳经名引出属肾。",
    "LS01.20@13":"故将两藏的所将主体未明。类经读肾领两腑，不能直接沿分项的少阳主语移作少阳经所领。",
}
_SIX=("少阳","阳明","太阳","太阴","少阴","厥阴")
_FOOT=("足太阳","足少阳","足阳明","足太阴","足少阴","足厥阴")
_HAND=("手太阳","手少阳","手阳明","手太阴","手少阴","手心主")


def _assign():
    bindings={}
    basis={}
    raw={}
    def put(line,indices,word,label,why):
        for i in indices:
            k=f"{line}@{i}"
            require(k not in bindings,k)
            bindings[k]=label
            basis[k]=why
            raw[k]=word
    def channel(line,indices,name,why="limb",word=None):
        put(line,indices,word or name,("channel",name[0],name[1:]),why)
    for j,positions in enumerate(((1,2),(7,8),(4,5),(28,29),(30,31),(32,33,34))):
        c=_FOOT[j]
        channel("LS04.14",positions,c,"root",c[1:])
    for j,word in zip((10,11,12,35,36,37),("太阳","阳明","少阳","太阴","厥阴","少阴")):
        put("LS04.14",[j],word,("channel",word),"gate")
    for j,c in enumerate(("足阳明","足厥阴","足少阴"),13):
        channel("LS08.11",[j],c,"exam",c[1:])
    for line,positions,name in (("LS10.15",[2],"手太阴"),("LS10.18",[2,3],"足少阴"),
                                 ("LS10.19",[2],"足厥阴"),("LS71.5",[2],"手少阴")):
        channel(line,positions,name,"terminal" if line.startswith("LS10") else "limb",name[1:])
    for j,c in enumerate(("太阳","阳明"),21):
        put("LS13.4",[j],c,("sinew","足",c),"network")
    for j,c in enumerate(("手太阴","足太阳"),25):
        channel("LS15.14",[j],c,"cycle",c[1:])
    for j,c in enumerate(("太阳","太阴","少阳","厥阴","少阴","少阴","阳明"),9):
        put("LS64.23",[j],c,("channel",c),"quantity")
    for j,c in enumerate(("阳明","太阳","少阳","太阴","厥阴","少阴")):
        put("LS78.8",[2*j+1,2*j+2],c,("channel",c),"quantity")
    for j,c in enumerate(_SIX,1):
        put("NJ04.20",[j],c,("calendar",c),"calendar")
    put("LS04.2",[25,26],"中风",("scope","身中于风"),"wind")
    for j,c in enumerate("酸苦甘辛咸",6):
        put("LS56.2",[j],c,("taste",c),"taste")
    for j,c in enumerate("酸咸辛苦甘"):
        put("LS60.18",[3+2*j,4+2*j],c,("taste",c),"taste")
        put(f"LS60.{19+j}",((1,10),(2,13),(2,8,9),(2,7),(2,10))[j],c,("taste",c),"taste")
    for first,labels in ((13,"酸辛苦甘咸淡"),(41,"酸辛苦咸甘")):
        for j,c in enumerate(labels,first):
            put("LS78.7",[j],c,("taste",c),"taste")
    for j,c in zip((1,2,3,4,5,6,8,9,10,11),"甲己乙戊丙丁庚癸辛壬"):
        put("LS37.19",[j],c,("stem",c),"stem")
    for line,index,c in (("NJ30.12",[3],"乙"),("NJ30.12",[13],"辛"),("NJ30.13",[2],"辛"),
                         ("NJ30.13",[3],"乙"),("NJ62.9",[5,10],"庚"),("NJ62.9",[7,8],"乙")):
        put(line,index,c,("stem",c),"stem")
    # 明列的手足经脉。每组次序来自该段，并非同一行所有名词都按经脉读。
    for j,c in zip((1,3,4,5,6,7),("足阳明","手阳明","手太阳","足少阳","手少阳","足太阳")):
        channel("LS01.19",[j],c)
    for j,c in enumerate((*_FOOT[:3],*_HAND[:3])):
        channel("LS04.15",range(1+4*j,5+4*j),c)
    channel("LS04.10",[5],"足阳明")
    channel("LS10.21",[3],"足太阴")
    for j,c in enumerate(_FOOT+_HAND,21):
        channel(f"LS11.{j}",range(1,4 if j in (21,27) else 3),c)
    for j,c in enumerate(("足阳明","足太阳","足少阳","足太阴","足少阴","足厥阴")):
        channel("LS11.35",[6+2*j,7+2*j],c)
    channel("LS11.35",[1,2,3],"足阳明")
    channel("LS19.28",[13],"足阳明")
    channel("LS37.7",[11,12],"足少阴",word="少阴之脉")
    for j,c in ((13,"手太阳"),(14,"手太阴"),(18,"足太阴")):
        channel("LS37.14",[j],c)
    channel("LS37.18",[14],"足阳明")
    channel("LS37.18",[27],"足厥阴")
    channel("LS37.19",[7],"手阳明")
    for j,c in zip((2,5,8,10,12,14,16,18,20,22,24,26),
                   ("足太阳","足少阳","足少阴","足厥阴","足阳明","足太阴",*_HAND)):
        channel("LS50.9",[j,j+1],c)
    for j,c in enumerate(("手太阴","足少阴","足阳明"),2):
        channel("LS60.12",[j],c)
    channel("LS60.14",[1],"足阳明")
    channel("LS60.15",[1],"足少阴")
    for j,c in zip((5,13,21,29,37),("手少阴","足少阴","足太阴","手太阴","足厥阴")):
        channel("LS64.19",range(j,j+4),c)
    channel("LS66.20",[2,3,4],"足少阴")
    channel("LS71.4",range(13,24),"手太阴")
    channel("LS71.5",[1,12,14],"手少阴")
    for j,c in enumerate(("足阳明","足少阳","足太阳","手阳明","手少阳","手太阳"),25):
        channel("LS78.8",[j],c)
    for j,c in zip((1,2,3,4,8,9,11,12,15,16,18,19),
                   ("手太阴","手阳明","足少阴","足太阳","足厥阴","足少阳",
                    "手太阳","手少阴","手心主","手少阳","足太阴","足阳明")):
        channel("NJ16.19",[j],c)
    for j,c in enumerate(("手太阴","手阳明","足阳明","足太阴","手少阴","手太阳",
                          "足太阳","足少阴","手心主","手少阳","足少阳","足厥阴"),6):
        channel("NJ22.8",[j],c)
    channel("NJ22.13",[2,3],"足少阴","terminal")
    channel("NJ22.15",[3],"足厥阴","terminal")
    channel("NJ22.16",[2,3],"手太阴","terminal")
    return bindings,basis,raw


BIND,_FAMILY,_RAW=_assign()


def _root_sites(read):
    # 不靠穴名同字给手足归属，按本输中明名的脏腑、起处与所述经脉核对。
    cases=[]
    for j,(line,start,ending) in zip((1,7,4,28,30,32),(
        ("LS01.15",1,20),("LS01.15",21,40),("LS01.15",41,66),
        ("LS01.14",21,37),("LS01.14",38,56),("LS01.14",1,20))):
        k=f"LS04.14@{j}"
        origin=f"{line}@{start}"
        named=f"{line}@{ending}"
        source,entry,end=map(read,(k,origin,named))
        require(source["relation"]=="根" and entry["subject"][1]==end["subject"][1] and
                source["object"][1]==entry["object"][1] and end["object"][1]=="足"+source["subject"][1] and
                BIND[k]==("channel","足",source["subject"][1]),k)
        cases.append(dict(root=k,point=source["object"][1],entry=origin,channel=named))
    return cases


def _compare(read):
    from global_books import jg_senses, sw_senses

    # 只比较主体是否同指，原有前件、问答、力度及取用配置仍须另给。
    names={**BIND,**sw_senses.BIND,**jg_senses.BIND}
    rows=[]
    for a,b,match,why in (
        ("NJ04.20@1","JG01B.8@5",True,"冬至后以甲子候少阳。金匮另有夜半，七难另言各六十日。"),
        ("NJ04.20@1","LS04.14@12",False,"少阳王时与开阖枢的少阳。"),
        ("LS13.4@21","LS04.14@1",False,"目上网是经筋，至阴为足经根。"),
        ("LS04.14@1","LS04.15@1",True,"两处均为足太阳根于至阴。"),
        ("LS04.14@1","LS04.15@13",False,"手太阳根少泽，不能由足太阳根至阴移用。"),
        ("LS04.14@28","SW05.46@1",True,"太阴根隐白同属足经。"),
        ("LS04.14@35","SW05.47@1",True,"开阖枢总论三阴。"),
        ("LS10.18@2","LS71.5@2",False,"足少阴的冬脉与手少阴心脉。"),
        ("LS10.18@3","NJ22.13@3",True,"足少阴与骨髓。温、濡不作同义替换。"),
        ("LS10.15@2","NJ22.16@3",True,"手太阴与皮毛。"),
        ("LS10.19@2","NJ22.15@3",True,"足厥阴与肝脉。"),
        ("LS37.19@10","NJ30.12@13",True,"辛为天干，分别配手经与商音。"),
        ("LS37.19@10","LS60.18@7",False,"天干辛不能提供所食辛味。"),
        ("LS60.18@7","LS78.7@14",True,"五味之辛同名。走气与入肺仍分列。"),
        ("LS60.18@5","SW21.42@4",True,"两书同取咸走血。"),
        ("LS64.23@10","SW21.51@7",True,"太阴经名同而表内血气值可不同。"),
        ("LS64.23@10","LS11.24@2",False,"太阴总称不无条件指足太阴。"),
    ):
        require((names[a]==names[b])==match,(a,b))
        rows.append(dict(pair=[a,b],same=match,keys=[list(names[a]),list(names[b])],
                         results=[read(k)["object"][1] for k in (a,b)],why=why))
    return rows


def _ranges(read):
    channels={}
    for ch in _SIX:
        values={}
        for prefix,ids in (("SW21.51",range(2,8)),("LS64.23",(9,10,11,12,13,15)),("LS78.8",range(1,13))):
            outcomes={}
            for n in ids:
                k=f"{prefix}@{n}"
                a=read(k)["args"]
                if a["channel"]!=ch:
                    continue
                for key in ("blood_high","qi_high"):
                    if key in a:
                        require(key not in outcomes and type(a[key]) is bool,k)
                        outcomes[key]=a[key]
            values[prefix]=[outcomes["blood_high"],outcomes["qi_high"]]
        channels[ch]=values
    require({c for c,x in channels.items() if x["LS64.23"]!=x["LS78.8"]}=={"厥阴"} and
            {c for c,x in channels.items() if x["SW21.51"]!=x["LS78.8"]}=={"太阴"},"血气逐篇")
    tastes={}
    for prefix,ids in (("LS60.18",(3,5,7,9,11)),("LS78.7",range(41,46)),("SW21.42",(2,4,6,8,10))):
        for j in ids:
            f=read(f"{prefix}@{j}")
            require(f["relation"]=="走" and f["when"]==["and"],prefix)
            tastes.setdefault(f["subject"][1],{})[prefix]=f["object"][1]
    require(len(tastes)==5 and all(len(v)==3 for v in tastes.values()) and
            {w for w,p in tastes.items() if len(set(p.values()))>1}=={"苦","咸"},"五走逐篇")
    return dict(channels=channels,tastes=tastes,order=["血多","气多"],
                boundary="相同主体可有多条关系。只有另加跨篇同分量同值或一味一去向的条件，才会排斥另一记载。")


def generate(research,read,overrides):
    locs={l["key"]:l for l in research["locations"]}
    def cite(k):
        p,n=k.split("@")
        loc=locs[p]
        i=loc["items"][int(n)-1]
        require(i["id"]==k and i["quote"]==loc["text"][i["start"]:i["end"]],k)
        return dict(book=loc["book"],chapter=loc["chapter"],line=loc["line"],clause=loc["clause"],
                    quote=i["quote"],mode=i["mode"],layer=i["layer"],speaker=i["speaker"])
    items={}
    for k in BIND:
        f=read(k)
        ref=cite(k)
        require(f["subject"][1]==_RAW[k] and f["mode"]==ref["mode"] and
                all(x["subject"]==f["subject"] for x in overrides.get(k,{}).values()),k)
        items[k]=dict(ref,subject=_RAW[k],family=_FAMILY[k],relation=f["relation"],object=f["object"][1],
                      when=f["when"],strength=f["strength"],time=f["time"])
    require(read("LS04.2@26")["args"]["negated_modality"]=="necessary" and
            read("NJ57.7@1")["args"]["disease"]=="中风","中风非必动脏")
    require(read("LS64.23@14")["mode"]=="异文" and read("LS37.7@11")["mode"]=="设问" and
            read("LS37.7@12")["mode"]=="否定","语气")
    for j,ch in enumerate(_SIX,1):
        f=read(f"NJ04.20@{j}")
        require(f["subject"][1]==ch and f["relation"]=="王时" and
                f["object"][1]=="第"+"一二三四五六"[j-1]+"甲子",ch)
    require(read("NJ04.20@7")["object"][1]=="六十日" and
            "冬至之後，甲子夜半少陽起" in locs["JG01B.8"]["text"] and
            "冬至之後，得甲子少陽王" in locs["NJ04.20"]["text"],"两处甲子")
    roots=_root_sites(read)
    comparison=_compare(read)
    extra=set(_DEFER)|{"NJ04.20@7","NJ04.20@8","NJ57.7@1","LS71.5@1","LS01.20@12","LS01.20@14"}
    for row in roots:
        extra.update([row["entry"],row["channel"]])
    extra.update(k for row in comparison for k in row["pair"] if k not in BIND)
    return dict(bindings={k:list(v) for k,v in BIND.items()},items=items,limits=_BASIS,deferred=_DEFER,
                witnesses=[dict(book=b,section=sec,quote=q,url=f"https://jicheng.tw/tcm/book/{b}/index.html")
                           for b,sec,q in _WITNESSES],
                sources={k: cite(k) for k in sorted(extra)},roots=roots,comparison=comparison,ranges=_ranges(read),
                counts=dict(Counter(x[0] for x in BIND.values())),
                scope="仅由同一主体套入原关系，仍须原有条件、例外、语气及读法。手足、经筋、司天、王时、受病分期与疾病分类不靠同名互换。")


def verify(research,read,overrides,data):
    require(data==generate(research,read,overrides),"灵枢难经同名主体重放")
    require(len(BIND)==296 and set(_DEFER).isdisjoint(BIND),"同名主体分母")
    for k in ("LS60.18@4","LS60.18@6","LS60.18@8","LS60.18@10","LS60.18@12"):
        require(read(k)["when"]==["and","多食"],k)
    require(all(BIND[f"LS04.15@{n}"][:2]==("channel","足") for n in range(1,13)) and
            all(BIND[f"LS04.15@{n}"][:2]==("channel","手") for n in range(13,25)),"手足方向")
