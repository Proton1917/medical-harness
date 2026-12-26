"""旧表的同处相反语气按新前件逐对复验。原先可以给齐文字条件，不表示补全后的证据一定相容。"""
from collections import Counter
from itertools import product
from global_ledger import require
from global_conflicts import legal
from global_math import CONFIGS

SCOPE={
    "SW19.31":"同一评定中善恶须互斥的前提另给，文字标签不推出互斥。",
    "SW65.13":"SWB.1327.a 按间传与以次相传分开。同段所间数不能同时为零与正数。",
    "LS42.3":"《病传》间一至四脏和依次相传不属于同一比较段的同一个间隔数。",
    "SW74C.28":"保留引述层。近远与汗下限定同方次、同一奇偶义时按 SW74C.order 分两读试验。",
    "SH05A.5":"同一诊次脉静与脉数急能否同指，须定脉位与时刻。",
    "SH06C.24":"按 SH.469.1 的原定顺序及实际首项各取一值，不推断第二次处置已经发生。",
    "SH06D.42":"前段先极吐下的正反或与末段病史推断同真，须在同一病史比较。",
    "SH08C.8":"转矢气须同一次试后观察。便微硬的程度能否算硬另给解释。",
    "SH08C.10":"脉短与脉自和的关系并未在此题定为互斥。",
    "SH08E.6":"成注以初硬后溏为无燥屎。此附加信息须有据才排除两支共用。",
}


def original_pairs(research,program,citations,read):
    laws=program["laws"]
    out=[]
    for pair in research["contrasts"]["pairs"]:
        lhs,rhs=pair["negative"],pair["other"]
        row=lhs.split("@")[0]
        left,right=read(lhs),read(rhs)
        require(left["object"][1]==right["object"][1],row)
        data={}
        for n,name in enumerate(CONFIGS):
            mask=1<<n
            both=[[j for j in citations[k].get("laws",[]) if laws[j][3][k]&mask and
                   laws[j][2] not in ("detail","embedded")] for k in (lhs,rhs)]
            cases=[]
            for a,b in product(*both):
                combined=set(laws[a][0]+laws[b][0])
                if legal(program["atoms"],combined):
                    cases.append([a,b])
            data[name]=dict(first=both[0],second=both[1],can_supply=cases)
        main=data["joint"]
        if not main["first"] or not main["second"]:
            status="引述另验"
        elif not main["can_supply"]:
            status="条件已相斥" if not pair["joint_literals"] else "语义相斥"
        else:
            status="须对齐同一次观察"
        if row=="SH06D.42" and pair["joint_literals"]:
            status="病史推断相冲"
        out.append(dict(left=lhs,right=rhs,original=pair["joint_literals"],result=status,
                     reason=SCOPE.get(row,"明示正反条件互斥。缺一项仍保留未知。"),profiles=data))
    require(len(out)==29 and sum(x["original"]for x in out)==14,"原语气对照分母")
    return dict(cases=out,counts=dict(Counter(x["result"] for x in out)))
