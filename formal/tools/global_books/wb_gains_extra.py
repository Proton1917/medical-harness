"""同诊命名之后的湿温与湿疟。类内列举、同次所见及他书转述分开。"""
from global_ledger import require
from outline import FORMAL

_NOTES={}
def _note(stem,nums,line,passage,reason):
    for n in nums:
        k="WB"+stem+"@"+str(n)
        require(k not in _NOTES,k)
        _NOTES[k]=(line,passage,reason)


_note("01A.3",[6],69,"有暑溫、有濕溫、有秋燥","上焦首条明列湿温为温病一类，仍许当次湿温归到吴氏温病。不可逆推九类。")
_note("01A.5",[9],71,"濕溫者，長夏初秋，濕中生熱，即暑病之偏於濕者也。",
      "首条注明释病名归属，湿温属暑病偏湿。保留类属明断，不能据此代填第三十五条本次暑之偏湿的观察。")
_note("01D.12",[6,7],193,"下文濕溫論中，不惟不忌辛溫，且用辛熱也。",
      "第二十四条注明说湿温不忌辛温，且列用辛热。后句论书中治法，未说每位病人已用辛热，更未许可强行发汗。")
_note("01F.2",[2,3],263,"午後身熱，狀若陰虛，病難速已，名曰濕溫。",
      "第四十三条七候共承状若阴虚、病难速已。相似不等于确诊阴虚，难速已未给病日上限。")
_note("01F.3",[8,9],264,"非若寒邪之一汗即解，濕熱之一涼即退，故難速已。",
      "吴氏说明湿温难速已，连否两项类比，未说患者刚接受过两种治法。底本后者作溫熱，CM069 作濕熱，按各本分别读。")
_note("01F.3",[29],264,"再按濕溫較諸溫病勢雖緩而實重","比较湿温与诸温的病势，未给每次观察的轻重分级。")
_note("02J.1",[1,2],762,"濕甚為熱，瘧邪痞結心下，舌白口渴，煩躁自利，初身痛，繼則心下亦痛，瀉心湯主之。",
      "中焦七十四条两项与舌白口渴等同为泻心汤前件，见 WB02J.paths。八十五条命名湿疟不能倒推本条两项病机。")
_note("02K.2",[1],821,"此熱少濕多之證。","此指第八十五条舌白脘闷、寒起四末、渴喜热饮一支。热少湿多不能推广给第七十四条。")
_note("02K.2",[11,12,13],821,"故方法以苦辛通降，純用溫開，而不必苦寒也。",
      "苦辛通降、纯用温开承本条喜热饮一支。苦寒之必要性被否定，不能作禁用苦寒。")
_note("03F.4",[28],1096,"其間錯綜變化，不可枚舉。","下焦四十二条后统论湿温变化。不可枚举说明列项没有穷尽，未给数目上界。")
_note("03F.4",[29,30,31],1096,"其在上焦也，如傷寒。其在下焦也，如內傷。其在中焦也，或如外感，或如內傷。",
      "三焦各限病位。上焦如伤寒、下焦如内伤，中焦两种相似可选且未说互斥。如字不据以定病名、病因。")
_note("03F.4",[32,33],1096,"至人之受病也，亦有外感，亦有內傷，使學者心搖目眩，無從捉摸",
      "亦有两处均为明说，分别断湿温病因有外感、有内伤。旧式迫使个体二选至少一，今按类别保留两项，并未断同患两因。无从捉摸说学者辨证。")
_note("03F.4",range(34,49),1096,"其變證也，則有濕痹水氣，咳嗽痰飲，黃汗黃痹，腫脹瘧疾，痢疾淋症帶症，便血疝氣痔瘡癰膿等證",
      "其变证也则有是对病类的明断。逐一列入湿温变证，等证未尽其数。旧式由湿温名直接得到个体全部变证，原文未说已发生、同时发生或仅能择一。")
_note("03F.4",[49],1096,"較之風火燥寒四門之中，倍而又倍","承变证种类之多与风火燥寒四门比较，无分母不作固定倍数或发病概率。")
_note("04C.6",[26,27],1302,"濕溫門則不惟不忌，芩連仍重賴之，蓋欲其化燥也。",
      "卷四吴又可温病禁黄连论。吴氏转说湿温门重赖芩连，化燥为所欲。并非人人已服或服后已经化燥。")

_MEMBERS="湿痹 水气 咳嗽 痰饮 黄汗 黄瘅 肿胀 疟疾 痢疾 淋症 带症 便血 疝气 痔疮 痈脓".split()
_FEVER=["舌白脘闷","寒起四末","渴喜热饮"]
_CAUSES=["外感","内伤"]


def bind(loc,it,out):
    k=it["id"]
    if k not in _NOTES:return out
    stem,num=k.split("@")
    n=int(num)
    a=out.setdefault("bind",{})
    out["basis"]=out.get("basis","")+_NOTES[k][2]
    # 明写所论为一门的辨治或病势，不改变原断语的肯否、模态与药名。
    def topic(name):
        require(it["subject"]=="湿温",k)
        a.update(class_topic=name,current_observation=False,class_key=["class","WB","湿温"])
        out["quantifier"]=("instance" if k in ("WB01D.12@7","WB04C.6@26") or
                          (stem=="WB03F.4" and 32<=n<=48) else "unspecified")
    if k=="WB01A.5@9":
        topic("湿温病名")
        a.update(classified="湿温",definition_of="湿温",diagnostic_guard=False)
    elif k=="WB01D.12@7" or stem=="WB04C.6":
        topic("湿温门用药")
        a.update(method_listed=True,performed=None)
    elif stem=="WB01F.3":
        topic("湿温病势")
        if n==9:a.update(source_word="溫熱之一涼則退",parallel_word="濕熱之一涼即退")
    elif stem=="WB02J.1":
        word="湿甚为热" if n==1 else "疟邪痞结心下"
        require(("濕甚為熱" if n==1 else "瘧邪痞結心下") in it["quote"],k)
        out.update(role="premise",joint=[k,"WB02J.1@9"])
        a.update(premise=word,component=word,shared_course=True)
    elif stem=="WB02K.2":
        out.update(guard=["and",*_FEVER],quantifier="instance")
        a.update(antecedents=["WB02K.1@6"],shared_course=True)
    elif stem=="WB03F.4":
        if n in (28,49):
            topic("湿温变证")
            a.update(exhaustive=False)
        elif n==32:
            # 每一项独立进入执行表。亦有……亦有……不取成个体二择或兼见。
            require(a.get("choice_op")=="any" and a["alternatives"]==_CAUSES,k)
            a.update(legacy_choice=dict(subject=it["subject"],object=it["object"],
                                        alternatives=a.pop("alternatives"),choice_op=a.pop("choice_op"),
                                        exclusive=a.pop("exclusive")))
            for field in ("theme","cause","direction"):a.pop(field,None)
            topic("湿温病因")
            out.update(predicate="includes",relation="包括",object="外感与内伤")
            a.update(collection="湿温病因",members=_CAUSES,exhaustive=False,
                clauses=[dict(subject=["class","湿温"],object=["cause",word],mode="陈述",
                              predicate="includes",relation="包括",strength="actual",
                              args=dict(collection="湿温病因",member=word,current_observation=False,
                                        class_topic="湿温病因",class_key=["class","WB","湿温"]))
                         for word in _CAUSES])
        elif n==33:
            topic("湿温辨证")
            a.update(learner="学者",patient_outcome=False)
        elif 34<=n<=48:
            require(it["object"]==_MEMBERS[n-34],k)
            for field in ("from_state","to_state"):a.pop(field,None)
            topic("湿温变证")
            out.update(predicate="includes",relation="包括")
            a.update(collection="湿温变证",member=it["object"],direction="scope_only",exhaustive=False)
            if n==39:
                a.update(source_word="黃癉",parallel_word="黃痹")
                out["basis"]+="底本作黃癉，CM069 此处作黃痹，未用异本改写底本。"
    return out


def gains(research,read,overrides):
    """保留接入命名前后的核读，含不再由病名独立触发的两项泻心汤前件。"""
    by={s["key"]:s for s in research["locations"] if s["book"]=="温病条辨"}
    archive="溫病條辨_1"
    pages=(FORMAL/".lake"/"tmp"/"library"/(archive+".txt")).read_text(encoding="utf-8").splitlines()
    result={}
    for k,(line,q,why) in _NOTES.items():
        key,number=k.split("@")
        loc=by[key]
        x=loc["items"][int(number)-1]
        f=read(k)
        alt=pages[line-1]
        require(q in alt and x["id"]==k and x["speaker"]=="吴瑭" and x["quote"] and
                x["quote"]==loc["text"][x["start"]:x["end"]],k)
        subject="湿温" if k in ("WB01F.2@2","WB01F.2@3") and x["subject"]=="本证" else x["subject"]
        require(f["mode"]==x["mode"] and f["subject"][1]==subject and
                (f["object"][1]==x["object"] or k=="WB03F.4@32" and f["object"][1]=="外感与内伤"),k)
        require(all(y["subject"]==f["subject"] and y["mode"]==f["mode"] for y in overrides.get(k,{}).values()),k)
        if k=="WB03F.4@39":why+="底本黃癉，CM069 作黃痹，未据后者改读。"
        ev=dict(archive=archive,line=line,start=alt.index(q),quote=q,scope="异本只作同段对照，底本原词及分项照存。")
        result[k]=dict(line=loc["line"],chapter=loc["chapter"],clause=loc["clause"],
            quote=x["quote"],layer=x["layer"],speaker=x["speaker"],scope=why,evidence=[ev],
            subject=f["subject"],claim=f["object"],relation=f["relation"],strength=f["strength"],
            when=f["when"],unless=f["unless"],time=f["time"],time_role=f["time_role"],
            prior=dict(subject=x["subject"],relation=x["relation"],object=x["object"],
                       when=x["conditions"],mode=x["mode"]))
    return result


def verify(g,research):
    from global_math import freeze
    from global_program import content,subclaims
    p=g["program"]
    refs=g["citations"]
    def read(k):return g["formulae"][refs[k]["formula"]]
    def rules(k,kind="direct"):
        return [p["laws"][j] for j in refs[k].get("laws",()) if p["laws"][j][2]==kind and
                p["laws"][j][3].get(k,0)&4]
    def terms(xs):return {(freeze(p["atoms"][abs(x)]),x>0) for x in xs}
    def body(k):
        law,=rules(k)
        return terms(law[0])
    reviewed=gains(research,read,g["parameters"])
    label=(("class","WB","湿温"),True)
    for k in reviewed:
        f=read(k);a=f["args"]
        if "class_key" in a:
            require(a["class_key"]==list(label[0]) and a["current_observation"] is False and
                    body(k)=={label} and f["frame"]=="entity",k)
        if k.startswith("WB03F.4@"):
            require(f["strength"]=="actual" and f["mode"]=="陈述",k)
    # “亦有”给足两种成因；中焦“或如”仍是相似性的析取。原选择式不得在两处混用。
    k="WB03F.4@32"
    f=read(k)
    a=f["args"]
    require(a.get("choice_op") is None and a["legacy_choice"]["choice_op"]=="any" and
            a["members"]==_CAUSES and a["exhaustive"] is False,k)
    parts=list(subclaims(f))
    require([s["object"][1] for s in parts]==_CAUSES and all(
        s["subject"]==["class","湿温"] and s["strength"]=="actual" and s["predicate"]=="includes"
        and s["args"]["current_observation"] is False for s in parts),k)
    laws=rules(k,"subclaim")
    require(len(laws)==2 and all(terms(l[0])=={label} and l[1]>0 for l in laws) and
            {freeze(p["atoms"][l[1]]) for l in laws}=={freeze(content(k,s)) for s in parts},k)
    for n,area in ((29,"上焦"),(30,"下焦"),(31,"中焦")):
        k=f"WB03F.4@{n}"
        f=read(k)
        require(f["predicate"]=="analogy" and f["args"]["entails_identity"] is False and
                f["when"]==["and",area] and body(k)=={label,(("observed",area),True)},k)
        if n==31:require(f["args"]["choice_op"]=="any" and f["args"]["alternatives"]==_CAUSES,k)
    heads=set()
    for n,word in enumerate(_MEMBERS,34):
        k=f"WB03F.4@{n}";f=read(k);a=f["args"]
        require(f["predicate"]=="includes" and a["collection"]=="湿温变证" and
                a["member"]==f["object"][1]==word and a["exhaustive"] is False,k)
        head=rules(k)[0][1]
        require(head>0 and freeze(p["atoms"][head])==freeze(content(k,f)),k)
        heads.add(head)
    require(len(heads)==15,"十五项变证未逐项发出")
    # 七十四条两项均只作泻心汤前件，不能由八十五条的命名反造病机。
    target="WB02J.1@9"
    for n,word in ((1,"湿甚为热"),(2,"疟邪痞结心下")):
        k=f"WB02J.1@{n}"
        require(refs[k]["use"]=="parameter" and refs[k]["role"]=="premise" and
                refs[k]["laws"]==refs[target]["laws"] and (("observed",word),True) in body(target),k)
    for n in (1,11,12,13):
        k=f"WB02K.2@{n}"
        require(read(k)["when"]==["and",*_FEVER] and len(body(k))==4,k)
    require(read("WB02K.2@13")["args"]["negated_modality"]=="necessary","不必苦寒")
    return True
