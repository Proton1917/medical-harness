"""冲突的来源、层次与裁断。所有诊次假设限于试算，未据此声称古人观察过合并病例。"""
from collections import defaultdict,Counter
from itertools import product
from global_ledger import require
from global_math import CONFIGS,freeze

NORM_CASES={
    "SH06A.43@2":("下后身重心悸","第49条的浮数与下后观察是否同刻须另证。成注分开津液不足与恢复后自行汗出。"),
    "SH06A.44@3":("尺中迟","第50条寸关浮紧与尺中迟可以分部诊。把浮一律作为同次最终许可，才和本禁令相冲。"),
    "SH06C.16@1":("咽喉干燥","《医宗金鉴》明确区分可汗之证与最终禁令。正文两项判断均保留。"),
    "WB06C.6@48":("兼风自汗","卷一对举伤寒与伤风，卷六明列兼风自汗。以卷一为无例外最终判断才发生冲突。")
}


def key_refs(prog,links,step,mask):
    refs=[]
    for k,bits in prog["laws"][step][3].items():
        if not bits&mask:continue
        if k in ("strict_order","norms"):continue
        if k.startswith("shared/"):refs+=prog["shared"][k[7:]]["sites"]
        elif k.startswith("options/"):refs.append(k[8:])
        elif k.startswith("chain/"):refs+=k[6:].split("~")
        elif k.startswith("link/"):refs+=links[k[5:]]
        else:refs.append(k)
    return sorted(set(refs))


def cases(prog,profile,assignment,coverage,links,stories):
    """每一份最小反证由编号回指，避免复制原句和删项后的完整赋值。"""
    src={r["id"]:r["sources"] for r in links}
    n=1<<CONFIGS.index(profile)
    edge={j:key_refs(prog,src,j,n) for j in coverage["cone"]}
    affected=set()
    clusters=defaultdict(list)
    classes=Counter()
    branch=defaultdict(list)
    inputs={frozenset(prog["inputs"][x["input"]]):x["input"] for x in assignment["bad"]}
    for j,(facts,chain) in enumerate(coverage["cores"]):
        citations=sorted({k for z in chain for k in edge[z]})
        affected.update(citations)
        words={k.split("@")[0] for k in citations}
        atoms=[prog["atoms"][abs(a)] for a in facts]
        scopes={freeze(a) for a in atoms if a[0] in ("patient_class","scope","class","material","formulation","selected_formula")}
        if any(k in NORM_CASES for k in citations) and len(scopes)==1:
            reason="passage"
        elif any(any(s.startswith(("shared/","link/class.","link/winter.link")) for s in prog["laws"][z][3]) for z in chain):
            reason="alignment"
        elif len(scopes)>1:reason="multiple_types"
        elif len(words)>1:reason="same_decision"
        else:reason="same_occasion"
        classes[reason]+=1
        if prog["laws"][chain[-1]][1]==0:
            end=prog["laws"][chain[-1]][0]
            goal=prog["atoms"][abs(end[0])]
            label=goal[1:] if goal[0] in ("advised","forbidden","permitted") else goal
        else:
            heads=[prog["laws"][z][1] for z in chain]
            target=next(a for a in heads if (-a in facts or -a in heads))
            label=prog["atoms"][abs(target)]
        clusters[freeze(label)].append(j)
        for x,u in inputs.items():
            if x.issuperset(facts):branch[u].append(j)
    lines=sorted({k.split("@")[0] for k in affected})
    claims=set()
    for k in lines:claims.update(stories[k])
    return dict(scope=profile,by_target=[[list(target),ids] for target,ids in clusters.items()],
        scope_counts=dict(classes),touched_items=sorted(affected),touched_locations=lines,
        related_questions=sorted(claims),by_tested_input={str(k):v for k,v in sorted(branch.items())},
        boundary="目标相同只按同一次试算的同一动作或观察比较。题目只按同处引文回指，不能据此改变原题结论。")


def resolutions(program,profiles,conflicts,links,research):
    stories={p['key']:p['findings']+p['table_uses'] for p in research['locations']}
    result={k:cases(program,k,profiles[k],conflicts[k],links,stories) for k in CONFIGS}
    decisions=[]
    for k,(test,comment) in NORM_CASES.items():
        indices=[]
        for n,row in enumerate(program["laws"]):
            if row[3].get(k,0)&4:indices.append(n)
        require(indices,test)
        decisions.append(dict(item=k,topic=test,laws=indices,statement=comment,
            authority="wind" if k.startswith("WB") else "pulse",
            profiles=["joint","strict"],secondary="指征与最终处置分层的解释另试，均保留原判断。"))
    ratings={
       "passage":"已回查相关正文、旧表和注释。适用域不同的读法并存。",
       "alignment":"额外的同名同义、同值或同规则假设。撤去该前提不能视作删去任一原句。",
       "multiple_types":"输入另行要求同一对象兼属数类。仅为形式输入，原文未必容许或记载同见。",
       "same_decision":"同一对象的跨条语气比较。需要共同时间、操作和相同所指，不能由同名断言这些条件成立。",
       "same_occasion":"同段共用时点与对象的条件试算。原文未给出的共现只作候选。"}
    # 指征、禁令与最后准许分列。令指征和禁止同真，仍不把“可”当成实际已汗。
    advice=[dict(floating=p,dry=d,permitted_indication=p,prohibition=d,final=p and not d,
                 same_final_obligations_compatible=not (p and d)) for p,d in product((False,True),repeat=2)]
    return dict(profiles=result,domains=ratings,adjudicated=decisions,alternative=advice,
        proofs=["MedicalHarness.Global.Combined."+n for n in
           ("source_branches","overlap_iff","uniform_refuted","indications_not_final")])
