"""下、吐、攻里与方证。投影公共规则表的直接前件；加强假设、传本和注家释读分别试算。"""
import json
from collections import defaultdict
from itertools import product
from global_ledger import require
from outline import FORMAL

LEAN="MedicalHarness.Global.Books.SH.Limits."
GOALS=("下","下法","吐","攻","攻里","攻痞","桂枝汤","大承气汤","调胃承气汤","小承气汤")
# 仅此一处借用另书的完整反向分支，明确列为对照，不跨书归并病名。
COMPARISON="WB02H.51@2"
SOURCES="""
205 玉139 太陽病，下之，其氣上衝者，可與桂枝湯；不沖者，不可與之。 下后仍须有上冲或明示不上冲。
205 成489 若氣上衝者，里不受邪，而氣逆上，與邪爭也，則邪仍在表 所据气上冲不能用外证未解简单替代。
369 成639 今汗出而喘，為邪氣擁甚，桂枝湯不能發散，故不可更行桂枝湯。 另试汗出而喘的限定。
562 玉250 此非湯證，以嘔故知極吐下也。（123） 异本末无再列调胃承气汤。
562 成863 以嘔，知胃氣先曾傷動也。 由呕推曾伤动，不将所有欲呕都作已经吐下。
562 鉴1322 「以嘔」之下，當有闕文。 王肯堂疑缺文，不能据此自补肯否。
562 鉴1324 「但欲嘔」至末，申明上文之意。 方有执取申明读法。
562 鉴1325 若未經極吐、下，但欲嘔不嘔，胸中痛微溏者，是痛非吐所傷，溏非下所致，調胃之法不可用矣。 喻昌保留未曾极吐下例。
697 玉293 大下以後，不可更行桂枝湯 限大下的另一传本。
697 鉴149 又有下後身無大熱，汗出而喘者，知邪亦不在表而在肺，故亦不可更行桂枝湯 另试三候合取，勿以此改写底本。
704 鉴589 表解乃可攻痞 许可在表解后。
831 玉343 潮熱，大便微堅者，可與大承氣湯，不堅者勿與之 微坚与不坚相对，无日数限制。
831 成1139 若不轉失氣，是胃中無燥屎 另试不转时排除燥屎。
831 鉴920 故凡服承氣湯不轉矢氣者，慎不可攻也。 承气汤后明示不转，有别于未试和未记录。
841 鉴925 明日又不大便，脈反微澀者，裏虛也，為難治，不可更與承氣湯也。 次日另有脉便条件。
902 成1210 其腹微滿，初硬後溏，是無燥屎 附加释义只及对应阶段。
1145 成1492 胸中實，則吐而物出；若膈上有寒飲，則但乾嘔而不吐也 实吐与干呕专在同次事件比较。
1261 成1611 先與四逆湯溫里；身疼痛，為表未解，利止里和，與桂枝湯攻表。 利止里和是进一步的注家解释。
2595 心1004 故曰不可下之。 欲吐的禁下支。
2697 心1102 然必先溫其里。而後攻其表。 两段不可倒置。
"""
BOOKS={"玉":"金匱玉函經","成":"註解傷寒論","鉴":"醫宗金鑑·訂正仲景全書傷寒論註","心":"金匱要略心典"}


def _sources(rows):
    out=[]
    archive={}
    for pair in SOURCES.strip().splitlines():
        n,ref,q,scope=pair.split(" ",3)
        name=BOOKS[ref[0]]
        if name not in archive:
            archive[name]=(FORMAL/".lake"/"tmp"/"library"/(name+".txt")).read_text(encoding="utf-8").splitlines()
        j=int(ref[1:])
        t=archive[name][j-1]
        require(q in t,(ref,q))
        out.append(dict(location=rows[int(n)]["key"],line=j,archive=name,quote=q,start=t.index(q),scope=scope,
                        url="https://jicheng.tw/tcm/book/"+name.replace("·","/")+"/index.html"))
    return out


def _inputs(f):
    from global_math import normal_forms
    return [set(x+y) for x,y in product(normal_forms(f["when"]),normal_forms(f["unless"],True))]


def _hit(f,positive,negative=()):
    known={(x,True) for x in positive}|{(x,False) for x in negative}
    return any(t<=known for t in _inputs(f))


def _candidates(research,read,overrides,config):
    """以完整的带符号前件和公共对象键配对。不同子句的析取分支分别计数。"""
    from global_program import Table,content,APPLIED,circumstances,norm,ordered_codes
    from global_math import BOOKS as MODULES,contextualize
    from global_choices import use
    from global_conflicts import legal
    table=Table()
    pairs=defaultdict(lambda:([],[]))
    for l in research["locations"]:
        if l["batch"][:2] not in ("SH","JG") and l["key"]!=COMPARISON.split("@")[0]:
            continue
        for i in l["items"]:
            k=i["id"]
            if k[:2]=="WB" and k!=COMPARISON:
                continue
            f=overrides.get(k,{}).get("original" if config=="original" else "selected",read(k))
            if f["strength"] not in APPLIED or f["object"][1] not in GOALS:
                continue
            m=MODULES[k[:2]]
            details=contextualize(l,i,{})
            cite=dict(m.classify(l,i),role=details.get("role"),attribution=details.get("attribution"))
            if use(k,i,cite,config)!="rule":
                continue
            target=content(k,f)
            if len(target)!=3 or target[1] not in ("act","prescribe"):
                continue
            for j,body in enumerate(circumstances(k,f)):
                needs=ordered_codes(table.code(x,t) for x,t in body)
                require(legal(table.atoms,needs),k)
                pairs[target[2]][target[0]=="forbidden"].append((k,j,needs))
    out={}
    for name in GOALS:
        pos,neg=pairs[norm(name)]
        merged=[]
        rejected=[]
        for (x,i,p),(y,j,n) in product(pos,neg):
            if x==COMPARISON and y==COMPARISON:continue
            union=ordered_codes(p+n)
            if not legal(table.atoms,union):
                rejected.append([x,i,y,j])
            else:
                merged.append([x,i,y,j])
        out[name]=dict(positive=len(pos),negative=len(neg),candidates=merged,input_inconsistent=rejected)
    # 唯一列出的跨书攻里支。不得为使两者可并而丢掉温病的先后、病因或阴性证据。
    require(out["攻里"]["negative"]>0 and out["攻里"]["positive"]>0,COMPARISON)
    return out


def _history(read):
    prefix="SH06D.42@"
    yes,no,infer,last=[read(prefix+i) for i in ("1","2","4","5")]
    require(yes["mode"]=="宜" and no["mode"]=="禁" and infer["args"]["inferred_history"]=="先极吐下" and
            yes["when"]==no["when"]+["先极吐下"] and no["unless"]==["or","先极吐下"] and
            infer["when"]==last["when"]==["and","但欲呕","胸痛","微溏"],"第123条")
    front=no["when"][1:]
    direct=[]
    for h in (None,False,True):
        pos=front+(["先极吐下"] if h is True else [])
        neg=["先极吐下"] if h is False else []
        direct.append(dict(history=h,advice=_hit(yes,pos,neg),ban=_hit(no,pos,neg)))
    trials=[]
    # 一次固定的前段禁方例和齐备末段。第四列问的是末句另行建议，不能据缺文补作禁令。
    for same_history,same_decision,accept_inference,separate_advice in product((False,True),repeat=4):
        witnesses=[]
        for previous,give in product((False,True),repeat=2):
            if same_history and previous or same_decision and give:continue
            if accept_inference and not previous or separate_advice and not give:continue
            witnesses.append([False,previous,False,give])
        impossible=same_history and accept_inference or same_decision and separate_advice
        require(bool(witnesses)!=impossible,"病史与用方分别对齐")
        trials.append(dict(same_history=same_history,same_decision=same_decision,
                           inference=accept_inference,tail_advice=separate_advice,models=witnesses))
    return dict(items=[prefix+str(i) for i in range(1,6)],front=front,tail=last["when"][1:],
                direct=direct,trials=trials,model_columns=["前段病史","末段病史","前段允方","末段允方"],
                minimum=[["same_history","inference"],["same_decision","tail_advice"]],
                proofs=[LEAN+"history_iff",LEAN+"split_iff"],
                scope="前段明确无先极吐下，末段三候齐备。分开决定病史、处置是否同一以及是否接受末段推断和独立建议。")


def _trial(read):
    keys=[f"SH08C.8@{j}" for j in (5,6,7,8,9,10,11,15)]
    positive,negative=read(keys[1]),read(keys[4])
    require(positive["when"]==["and","少与小承气汤","转矢气"] and
            negative["unless"]==["or","转矢气"] and
            all(read(k)["time"]["event"]=="试小承气汤" for k in keys),"第209条")
    frames=[]
    for tried,report in product((False,True),(None,False,True)):
        terms=(["少与小承气汤"] if tried else [])+(["转矢气"] if report is True else [])
        neg=["转矢气"] if report is False else []
        eligible=[k for k in keys if tried and _hit(read(k),terms,neg)]
        harm=[k for k in keys[5:7] if tried and _hit(read(k),terms+["试后","攻之"],neg)]
        require((keys[1] in eligible)==(tried and report is True) and
                (keys[4] in eligible)==(tried and report is False) and
                bool(harm)==(tried and report is False),"转矢气")
        frames.append(dict(tried=tried,gas=report,supported=eligible,if_attacked=harm))
    return dict(items=keys,branches=frames,other_trial=["SH08C.13@2","SH08C.13@3","SH08C.13@6"],
                caution="第214条转气与此处转矢气未作同义替换。禁令不保证未曾施行。",proof=LEAN+"trial")


def _paired_order(read):
    records=[]
    for prefix in ("SH12B.37","JG17B.13"):
        keys=[prefix+"@"+str(i) for i in range(1,5)]
        base=["下利","腹胀满","身体疼痛"]
        first=[k for k in keys if _hit(read(k),base)]
        after=[k for k in keys if _hit(read(k),base+["已温里"])]
        require(first==[keys[0],keys[2]] and after==keys and
                all(read(keys[i])["time"]["event"]=="温里" for i in (1,3)),prefix)
        records.append(dict(ordered=keys,initial_support=first,additional_after=[keys[1],keys[3]]))
    return dict(passages=records,condition=base,extra_condition="已温里",
                alternative=["利止","里和"],proof=LEAN+"sequence_open",
                scope="初次计划明示先后。温里建议不证明已经温里，已温里也不证明利止里和。")


def _exterior(read):
    before,after=read("SH07B.40@2"),read("SH07B.40@4")
    require(before["unless"]==["or","表解"] and after["when"][-1]=="表解" and
            read("SH07B.40@1")["mode"]=="否定" and read("SH07B.40@1")["object"][1]=="表解","第164条")
    unknown=_hit(before,before["when"][1:])
    explicit=_hit(before,before["when"][1:],["表解"])
    require(not unknown and explicit,"表解缺证")
    return dict(items=["SH07B.40@1","SH07B.40@2","SH07B.40@3","SH07B.40@4"],
                onset=dict(observations=before["when"][1:],conclusion=["not","表解"],ban=explicit),
                later=dict(observations=after["when"][1:],allowed=_hit(after,after["when"][1:])),
                unknown_without_diagnosis=unknown,proof=LEAN+"exterior")


def _opposition(read):
    """对齐开关只改变推论范围，不修改受比较的原规则。限制性解释另列未能同给的理由。"""
    from global_program import circumstances,content
    from global_conflicts import legal
    tests=[]
    for yes,no,issue in (
        ("SH05B.10@1","SH07B.35@1","第15条下后上冲与第162条下后禁更行，后者是否另承汗出而喘无大热"),
        ("SH05B.5@1","SH05B.10@3","第13条四候齐与第15条下后明确不上冲，同一决策是否两支都适用"),
        ("SH12B.37@4","SH07B.35@1","温里后攻表另有下后禁令，须有两段病史"),
        ("SH08C.8@1","SH08C.8@2","便微硬是否已排除便不硬"),
        ("SH08C.1@8","SH08C.8@2","由手足汗出判断已硬是否与同次不硬相斥"),
        ("SH08E.6@1","SH08E.6@3","初硬后溏与胃有燥屎是否按成注相斥"),
        ("SH11B.69@3","SH11B.69@4","实吐与干呕是否同一次呕吐观察"),
        ("SH08C.1@6",COMPARISON,"同一人得阳明和湿温两种归属时，仍须各自完整前件与同一攻里决定"),
        ("JG14A.16@6","JG17A.9@1","水病脉证及欲吐是否同见，不能把可下当作已下"),
        ("SH08C.16@3","SH20.19@1","过经与太阳外证未解是否同一时段"),
    ):
        a,b=read(yes),read(no)
        same=content(yes,a)[1:]==content(no,b)[1:]
        require((same or no=="SH07B.35@1" and b["relation"]=="再与") and b["mode"]=="禁",issue)
        combos=[]
        for left,right in product(circumstances(yes,a),circumstances(no,b)):
            labels=[None]
            facts=set()
            for term,val in left+right:
                if term not in labels:labels.append(term)
                facts.add(labels.index(term) * (1 if val else -1))
            require(legal(labels,facts),issue)
            combos.append([[list(labels[abs(z)]),z>0] for z in sorted(facts,key=abs)])
        tests.append(dict(items=[yes,no],issue=issue,observations=json.loads(json.dumps(combos)),shared_target=same,
                          extra=[] if same else ["当前给桂枝汤也就是本次再与桂枝汤"]))
    return tests


def _readings(read):
    """明文前件的原位重放与带证据的额外解释。模型列不混同患者、观察及决策。"""
    # 15 / 162 仅比较两条都位于下后的输入。未记录上冲仍保持未知。
    g=[]
    for rising,qualified in product((None,False,True),(None,False,True)):
        facts=["下后"]+(["气上冲"] if rising is True else [])
        neg=["气上冲"] if rising is False else []
        p=_hit(read("SH05B.10@1"),facts,neg)
        n=_hit(read("SH05B.10@3"),facts,neg)
        broad=_hit(read("SH07B.35@1"),facts,neg)
        limited=broad and qualified is True
        g.append(dict(rises=rising,asthma_sweat_without_high_heat=qualified,
            allowed_15=p,forbidden_15=n,forbidden_162=broad,scoped_162=limited,
            same_repeat_collision=p and broad,scoped_same_repeat_collision=p and limited))
    # 第209条初诊、试后与214条转气分开，不能以未给转气为不转。
    first=["谵语","潮热","脉滑疾","已服一升"]
    later=[]
    for turns in (None,False,True):
        pos=first+(["转气"] if turns is True else [])
        neg=["转气"] if turns is False else []
        later.append(dict(turns=turns,repeat=_hit(read("SH08C.13@2"),pos,neg),
                          stop=_hit(read("SH08C.13@3"),pos,neg)))
    # 加上释义后，检查两支前件的同次可达性，不以不可达作汤证已反驳。
    restrictions=[]
    for left,right,rule,incompatible in [
        ("SH08C.8@1","SH08C.8@2","便微硬属于硬，且不硬明否同次同部",["便微硬","便不硬"]),
        ("SH08E.6@1","SH08E.6@3","腹微满初硬而后溏按成注释作无燥屎",["胃有燥屎","腹微满","初硬"]),
        ("SH11B.69@3","SH11B.69@4","按成注，实吐有物和但干呕无物不在同一次发作合取",
         ["饮食入口即吐","干呕"])]:
        a,b=read(left),read(right)
        combined=set(a["when"][1:]+b["when"][1:])
        require(set(incompatible)<=combined and _hit(a,combined) and _hit(b,combined),rule)
        controls=[]
        for same,accept,transfer in product((False,True),repeat=3):
            feasible=not (same and accept)
            # 许可与禁令指同次且均作最终要求才发生规范冲突。
            result="前件不相容" if not feasible else "同次规范冲突" if same and transfer else "相容"
            controls.append(dict(same_observation_and_decision=same,extra_meaning=accept,
                                 final_authority=transfer,outcome=result))
        restrictions.append(dict(items=[left,right],assumption=rule,comparison=incompatible,tests=controls))
    return dict(guizhi=g,repeat_214=later,restrict=restrictions,proof=LEAN+"simultaneous")


def _chain(read):
    """跨条对照只明示一条由诊断到处置的候选路径，不把所有同词自动连通。"""
    a,b=read("SH08C.8@5"),read("SH08E.6@1")
    require(a["object"][1]=="有燥屎" and b["when"][-1]=="胃有燥屎","燥屎对象")
    paths=[]
    for trial,gas,align,site in product((False,True),(None,False,True),(False,True),(False,True)):
        direct=["阳明下后","懊憹","烦"]
        evidence=(["少与小承气汤"] if trial else [])+(["转矢气"] if gas is True else [])
        found=_hit(a,evidence,["转矢气"] if gas is False else [])
        if found and align and site:
            direct.append("胃有燥屎")
        paths.append([trial,gas,align,site,found,_hit(b,direct)])
    return dict(sources=["SH08C.8@5","SH08E.6@1"],
        columns=["试服","转矢气","同一观察","有据限定在胃","209判断有燥屎","238此支有可攻依据"],
        fixed=["阳明下后","懊憹","烦"],trials=paths,
        limit="最后一列只表示第238条这一路的支持。第209条另有可攻原句，不可混作该路成功。")


def generate(research,read,overrides):
    rows={l["line"]:l for l in research["locations"] if l["batch"][:2] in ("SH","JG")}
    cases=_candidates(research,read,overrides,"joint")
    raw=_candidates(research,read,overrides,"original")
    # 阻止重贴原始前件。每个四元组为两项索引及其第几组析取分支，序号从零起。
    return dict(candidates=cases,original_changes={k:x for k,x in raw.items() if x!=cases[k]},
                scope="两书与温病中焦第63条。只按同一主体绑定、同一行动或同一处方的直接规范比较；不把下、下法、攻、攻里合并。",
                format=["宜或可分项","前件分支索引","禁分项","前件分支索引"],
                history=_history(read),test_dose=_trial(read),paired_order=_paired_order(read),
                exterior=_exterior(read),examples=_opposition(read),alternatives=_readings(read),
                chain=_chain(read),evidence=_sources(rows))


def verify(research,read,overrides,data):
    from global_program import circumstances,content
    from global_math import freeze
    from global_conflicts import legal
    require(freeze(data)==freeze(generate(research,read,overrides)),"同次方证比较重放")
    for name,d in data["candidates"].items():
        require(len(d["candidates"])+len(d["input_inconsistent"])==d["positive"]*d["negative"],name)
        for expected,group in [(True,d["candidates"]),(False,d["input_inconsistent"])]:
            for x,i,y,j in group:
                l,r=read(x),read(y)
                require(content(x,l)[1:]==content(y,r)[1:],(x,y))
                seq=circumstances(x,l)[i]+circumstances(y,r)[j]
                atoms=[None]
                signed=set()
                for a,v in seq:
                    if a not in atoms:atoms.append(a)
                    signed.add(atoms.index(a)*(1 if v else -1))
                require(legal(atoms,signed)==expected,(x,y))
    require([x["advice"] for x in data["history"]["direct"]]==[False,False,True] and
            [x["ban"] for x in data["history"]["direct"]]==[False,True,False],"病史未知不得作否定")
    require(sum(bool(x["models"]) for x in data["history"]["trials"])==9,"两项对齐试验")
    require([x["stop"] for x in data["alternatives"]["repeat_214"]]==[False,True,False] and
            [x["repeat"] for x in data["alternatives"]["repeat_214"]]==[False,False,True],"续服与停止")
    require(sum(x[-1] for x in data["chain"]["trials"])==1,"跨条燥屎前提")
