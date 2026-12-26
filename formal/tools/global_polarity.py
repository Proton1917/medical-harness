"""同一绑定的明示正反。按实际词位裁读，不从字首有‘不’‘无’等字推断极性。"""
from collections import defaultdict
from global_ledger import require
from global_books import (polar_digest,polar_duration,polar_system,polar_pulse,polar_clinical,
                          polar_urine,polar_fever)

BOOKS=(polar_digest,polar_duration,polar_system,polar_pulse,polar_clinical,polar_urine,polar_fever)
BIND={pair:view for m in BOOKS for pair,view in m.BIND.items()}
SUBJECTS={key:view for m in BOOKS for key,view in getattr(m,"SUBJECTS",{}).items()}
NOTES={pair:reason for m in BOOKS for pair,reason in m.NOTES.items()}
BASIS={pair:reason for m in BOOKS for pair,reason in m.BASIS.items()}
require(len(BIND)==sum(len(m.BIND) for m in BOOKS) and len(BASIS)==sum(len(m.BASIS) for m in BOOKS)==187 and
        len(SUBJECTS)==sum(len(getattr(m,"SUBJECTS",{})) for m in BOOKS),"同一词位重复裁读或候选漏查")
SLOTS=defaultdict(dict)
for (key,term),row in BIND.items():SLOTS[key][term]=row
RESOLVERS=tuple(m.bind for m in BOOKS if hasattr(m,"bind"))


def bind(loc,it,out):
    for change in RESOLVERS:out=change(loc,it,out)
    key=it["id"]
    reasons=[]
    for word in SLOTS.get(key,()):
        if note:=NOTES.get((key,word)):
            if note not in reasons and note not in out.get("basis",""):reasons.append(note)
    if reasons:out["basis"]=" ".join(filter(None,[out.get("basis"),*reasons]))
    return out


def _term(entry,val):
    from global_math import SENSES
    name,affirmed,*obj=entry
    require(name and isinstance(affirmed,bool) and len(obj)<=1,("肯否参数",entry))
    word=SENSES.get(name,name)
    token=("observed_on",tuple(obj[0]),word) if obj else ("observed",word)
    return token,affirmed==val


def resolve(k,term,val=True):
    entry=BIND.get((k,term))
    return _term(entry,val) if entry is not None else None


def subject(k):
    return _term(SUBJECTS[k],True)


def attach(k,f):
    """只将实际存在于本读法的条件写入式中。另一读法若改词，应再次查表。"""
    from global_math import normal_forms
    a=f["args"]
    if k in SUBJECTS:a["signed_subject"]=list(SUBJECTS[k])
    if k not in SLOTS:return
    requested=set(a.get("observations",()))
    for field in ("when","unless"):
        requested.update(word for clause in normal_forms(f[field]) for word,_ in clause)
    uptake={word:list(entry) for word,entry in SLOTS[k].items() if word in requested}
    if uptake:a["signed_terms"]=uptake


def index(g):
    from global_math import freeze,normal_forms
    p=g["program"]
    codes={freeze(x):i for i,x in enumerate(p["atoms"]) if i}
    # 只把已裁读的词位接到它的说明。词对不参与 resolve 的推理。
    extra={("利止","利止"):("利不止","利止"),("有病","病"):("无病","有病"),
           ("不解","病解"):("病不解","病解"),("伤寒","伤于寒"):("非伤寒","伤寒"),
           ("不知","知"):("不知","已知"),("不知","得汗"):("不知","已知"),
           ("已知","得汗"):("不知","已知"),("已下","下"):("未下","已下")}
    records={}
    for k,words in SLOTS.items():
        c=g["citations"][k]
        refs={}
        for word,row in words.items():
            term,pos=resolve(k,word)
            note=NOTES.get((k,word))
            pair=(word,row[0])
            if not note:
                if pair in extra:pair=extra[pair]
                elif pair[::-1] in BASIS:pair=pair[::-1]
                elif pair not in BASIS:
                    choices=[v for v in BASIS if v[1]==row[0]]
                    require(len(choices)==1,("正项须指定本处的裁读依据",k,pair,choices))
                    pair,=choices
                note=BASIS[pair]
            # 原词及其反面可能在同一析取的不同支。只列实际使用本词的方向与读法。
            variants=g["parameters"].get(k,{})
            signed_masks=defaultdict(int)
            for kind,bit in (("original",1),("selected",14)):
                f=variants.get(kind,g["formulae"][c["formula"]])
                if word not in f["args"].get("signed_terms",{}):continue
                values={v for path in normal_forms(f["when"])+normal_forms(f["unless"],True)
                        for w,v in path if w==word}
                if word in f["args"].get("observations",()):values.add(True)
                for value in values:signed_masks[codes[term]*(1 if value==pos else -1)]|=bit
            positions=[[j,x,mask] for j in c.get("laws",()) for x in p["laws"][j][0]
                       if (mask:=signed_masks.get(x,0)&p["laws"][j][3][k])]
            require(positions and note,("肯否无说明或没有实发",k,word))
            refs[word]=dict(term=term,affirmed=pos,reason=note,positions=positions)
        records[k]=dict(values=refs,branches=c.get("laws",[]))
    subject_positions={}
    for k in SUBJECTS:
        term,positive=subject(k)
        x=codes[term]*(1 if positive else -1)
        positions=[[j,x,p["laws"][j][3][k]] for j in g["citations"][k]["laws"] if x in p["laws"][j][0]]
        require(positions,("主语肯否无实发",k))
        subject_positions[k]=dict(term=term,affirmed=positive,positions=positions,
            reason=g["citations"][k]["basis"])
    return dict(items=records,subjects=SUBJECTS,subject_positions=subject_positions,fever_evidence=polar_fever.citations(),
                reviews=[[w,v,reason] for (w,v),reason in sorted(BASIS.items())],
                scope="仅按给定分项取同一人同次同位的明否。反对整个析取、反对某个合取、未记一项各有逻辑。"
                      "已确认词位看分项和实际前件。候选词对和释义理由本身不产生任何规则。")


def verify(g,research):
    from global_math import freeze
    require(freeze(index(g))==freeze(g["polarities"]),"肯否查回或论域错误")
    check_positions(g)
    for mod in BOOKS:mod.verify(g,research)
    for k,words in SLOTS.items():
        c=g["citations"][k];fs=[g["formulae"][c["formula"]],*g["parameters"].get(k,{}).values()]
        seen=set()
        for f in fs:
            args=f["args"]
            for w,row in args.get("signed_terms",{}).items():
                require(freeze(words[w])==freeze(row),("条件项误接",k,w))
                seen.add(w)
        require(set(words)==seen,("新旧释读均未取到词位",k,set(words)-seen))
    return True


def check_positions(g):
    """由实际规则读回每个词位，另对有相反支和有异读的位置校准原句范围。"""
    from global_math import freeze
    p=g["program"]
    positions=g["polarities"]
    seen={}
    for k,part in positions["items"].items():
        for word,row in part["values"].items():
            marks=[]
            for j,x,mask in row["positions"]:
                body,_,_,sources=p["laws"][j]
                require(x in body and freeze(p["atoms"][abs(x)])==freeze(row["term"]) and
                        mask and sources[k]&mask==mask,("肯否未实发",k,word,j))
                marks.append((j,x,mask))
            require(marks and len(marks)==len(set(marks)),("词位引用丢失或重复",k,word))
            seen[k,word]=marks
    require(seen.keys()==BIND.keys(),"条件词位总账不齐")
    for k,word,count,bits in (("SH05A.4@1","未发热",1,[15]),("SW19.49@3","脉不实坚",1,[15]),
                         ("WB02A.4@7","来不粗",2,[15,15]),("WB02A.4@7","去不粗",2,[15,15]),
                         ("LS01.8@38","不中",1,[14]),("SH08C.1@10","热不潮",2,[1,14])):
        marks=seen[k,word]
        require(len(marks)==count and all(x<0 for _,x,_ in marks) and
                sorted(mask for _,_,mask in marks)==bits,("明否错接另一支或另一读法",k,word))
    left,right=({j for j,_,_ in seen["WB02A.4@7",w]} for w in ("来不粗","去不粗"))
    require(len(left&right)==1 and left|right==set(g["citations"]["WB02A.4@7"]["laws"]),
            "来去俱不粗与单向不粗分支错位")
