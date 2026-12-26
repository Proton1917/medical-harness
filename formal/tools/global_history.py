"""回指、题举数、候选分组和失载分开。仅在具体计数单位下验算，不能以段数校字。"""
from itertools import product
from pathlib import Path
from global_ledger import require

PARALLELS = (
    ("金匱玉函經","金匮玉函经","辨發汗吐下後病形證治第十九","辨可溫病形證治第二十",
        "發汗後，水藥不得入口，為逆。",94),
    ("脈經","脉经","病發汗吐下以後證第八","病可溫證第九",
        "師曰：病人脈微而澀者，此為醫所病也",25),
    ("千金翼方","千金翼方","發汗吐下後病狀第五","霍亂病狀第六",
        "三十證，方一十五首",63),
)


def entries():
    for archive,title,section,_,quote,_ in PARALLELS:
        yield dict(scope="counts",archive=archive,title=title,section=section,
                   quote=quote,url=f"https://jicheng.tw/tcm/book/{archive}/index.html",
                   reading="合篇文本，不能以自然段数断定宋本的逐证对应。")
    yield dict(scope="counts",archive="千金翼方",title="千金翼方",section="太陽病用陷胸湯法第六",
               quote="三十一證　方一十六首",url="https://jicheng.tw/tcm/book/千金翼方/index.html",
               reading="同数异篇。三十一证在陷胸汤法标题下，不能移给宋本发汗后篇。")


def check_sections(folder):
    for book,_,start,end,quote,n in PARALLELS:
        path=folder/("library" if book=="金匱玉函經" else "SH")/(book+".txt")
        lines=path.read_text(encoding="utf-8").splitlines()
        i,j=lines.index(start),lines.index(end)
        require(j-i-1==n and quote in lines[i+1],("异本目录",book))
        if book=="千金翼方":
            anchor=lines.index("太陽病用陷胸湯法第六")
            require("三十一證" in lines[anchor+1] and anchor<i,"三十一证不可跨篇")


def chapter_counts(research):
    fs={f["id"]:f for batch in research["studies"] for f in batch["findings"]}
    rows={p["key"]:p for p in research["locations"]}
    text=fs["SH17.references"]["data"]
    solutions=[]
    for x in text["readings"]:
        # 第23条是这组试算的底数。第120、121条须共同取舍。
        selected=[(23,0)]
        if x["with_history"]:
            selected.extend([(120,1),(120,2)] if x["split_days"] else [(120,0)])
            selected.append((121,0))
        if x["with_formula"]:
            selected.extend([(166,1),(166,2)] if x["split_subjects"] else [(166,0)])
        require([list(p) for p in selected]==x["units"] and len(selected)==x["count"],"四证分组")
        if len(selected)==4 and selected not in solutions:solutions.append(selected)
    require(len(solutions)==2,"两组得四的读法")
    outputs={}
    for item,expected in (("SH17.4",31),("SH17.6",4),("SH22.3",48)):
        base=rows[item]
        scopes={"SH17.4":"前有详说","SH17.6":"太阳篇","SH22.3":"前三阴三阳篇"}
        require(base["items"][1]["object"]==scopes[item],item)
        candidates=[]
        for row in rows.values():
            if row["batch"][:2]!="SH" or not row["clause"] or row["line"]>=base["line"]:continue
            if item=="SH17.6" and "太阳" not in row["chapter"]:continue
            if item=="SH22.3" and not any(w in row["chapter"] for w in ("太阳","阳明","少阳","太阴","少阴","厥阴")):continue
            # 这是已给范围的出处域，域内位置仍需逐证书证才能定为对应项。
            if "〔"+row["clause"]+"〕" in row["text"]:candidates.append(row["key"])
        require(len(candidates)>expected,item)
        outputs[item+"@3"]=dict(total=expected,declared_by=item+"@1",reference=item+"@2",
            range=scopes[item],candidate_passages=candidates,slots=list(range(1,expected+1)),
            assignments=None,role="unresolved_relation",unit="证",
            projections=solutions if expected==4 else [],
            limits="候选出处域不赋值为明细。一个条号可含多个证位，不要求条与证一一对应。")
    return dict(headers=outputs,supplement=dict(title="千金翼方",after=30,other_topic=31),
        contrasts=[dict(book=title,chapter=first,next=last,paragraphs=count,unit="两个题名间电子文本行数")
                   for _,title,first,last,_,count in PARALLELS],
        proof="MedicalHarness.Global.OpenReadings.three_counts",
        candidate_proofs=fs["SH17.references"]["proofs"])
