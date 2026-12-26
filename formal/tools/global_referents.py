"""改正误接后仍按原两端检验。每次只追加一个具体同指条件，原病者、病史和判断均保留。"""
from itertools import product
from global_ledger import require
from global_math import freeze
from global_program import ordered_codes,TOPIC
from global_replay import invoke,emit
from global_solver_trials import _solve,_audit
from global_pulse_terms import A,B,C,F,N,T,THIN,P,PAST,CHI,SINGLE_FLOAT,LOCATED
from global_state_space import _functions
from global_conflicts import legal

_PROOFS=["MedicalHarness.Global.Interpretation.Referents."+x for x in
    ("matter_iff","reduction_iff","false_merge","projected_pair_iff","add_denial_iff",
     "strengthened_conflict_iff","distinct_sites","distinct_foci","reference_open")]
_PROOFS += ["MedicalHarness.SemanticAudit."+x for x in
            ("no_inheritance_block","label_limit","permission_domain","examinee_not_ill")]


def _plan(g):
    p,ids,read,direct,head=_functions(g)
    table=p["laws"]
    fixed=g["instantiation"]["profiles"]["joint"]["shared"]["forced_or_selected"]
    cols={};edges=[];flags=[];groups=[]
    def probe(xs):
        key=ordered_codes([*xs,*fixed])
        return cols.setdefault(key,len(cols))
    def branch(k):
        j,=direct(k)
        return set(table[j][0])
    def compare(k,l,mode,argument,targets=None):
        ends=list(targets or (head(k),head(l)))
        marker=len(p["atoms"])+len(flags)
        flags.append(["assumption","same_referent",mode,*argument])
        edges.append([[*ends,marker],0,"integrity",{"merge/"+mode:4}])
        tests=[]
        for j,h in product(direct(k),direct(l)):
            given=set(table[j][0])|set(table[h][0])
            require(legal(p["atoms"],given),(k,l))
            combined=given|{marker}
            reduced=set(combined)
            if mode=="focus":
                # 18.4 已有“自汗出”，与 3.13 的“汗出”同诊时可供后一项。
                # 保留全给试验并额外重算撤掉这一冗余输入后的极小性。
                require({ids["observed","自汗出"],ids["observed","perspiration"]}<=given,"缺少两种汗候")
                reduced.remove(ids["observed","perspiration"])
            tests.append(dict(laws=[j,h],base=probe(given),merged=probe(combined),
                 withdrawals=[[v,probe(combined-{v})] for v in ordered_codes(combined)],
                 minimum=probe(reduced),
                 releases=[[v,probe(reduced-{v})] for v in ordered_codes(reduced)]))
        groups.append(dict(sources=[k,l],identity=marker,arguments=argument,target=ends,tests=tests))
    compare("SH01.20@6","JG03.45@5","sweat_window",["解时","病中"])
    compare("SH06A.39@1","JG14A.5@6","outcome_time",["复下","汗出"])
    for k in ("SH06A.22@5","SH06A.42@6","SH06B.55@1"):
        for l in ("SH06C.24@2","SH06C.24@4"):
            compare(k,l,"appraisal",[read(k)["args"]["appraisal_target"],read(l)["args"]["appraisal_target"]])
    eye=ids["observed","脓已成","目候所诊病灶"]
    intestine=ids["observed","脓已成","肠痈"]
    compare("JG03.45@9","JG18.8@7","focus",["目候所诊病灶","肠痈"],[eye,-intestine])
    prior=branch("JG12A.23@3")
    later=branch("JG12A.23@4")
    when=later-prior-{ids["observed","利反快"]}
    require(len(when)==1 and p["atoms"][next(iter(when))][0]=="time","留饮后时")
    seq=prior|when
    path=dict(sources=[f"JG12A.23@{i}" for i in range(1,7)],
              targets=[head(f"JG12A.23@{i}") for i in range(3,7)],full=probe(seq),
              removed=[[x,probe(seq-{x})] for x in ordered_codes(seq)],
              ordinary=probe([ids[TOPIC],ids["observed","自利"]]))
    controls={}
    for k in ("JG03.45@9","JG18.8@10","JG18.8@7",
              "SH01.18@1","SH01.19@2","SH01.15@1","SH06A.43@2","SH06A.44@3",
              "SH08B.16@1","JG10.10@1","WB02B.24@1","WB02H.52@1","SH15.21@6"):
        controls[k]=probe(branch(k))
    return dict(groups=groups,sequence=path,controls=controls,extra=flags,added=edges,
                fixed=fixed,inputs=[list(row) for row in cols])


def _system(g,d):
    p=g["program"]
    return (dict(p,laws=p["laws"]+d["added"],atoms=p["atoms"]+d["extra"],inputs=d["inputs"]),
        [*g["profiles"]["joint"]["active"],*range(len(p["laws"]),len(p["laws"])+len(d["added"]))])


def build(g):
    d=_plan(g)
    p,active=_system(g,d)
    result=_solve(p,active,d["inputs"])
    failed={z["input"] for z in result["bad"]}
    cases=[test for group in d["groups"] for test in group["tests"]]
    return dict(d,**result,proofs=_PROOFS,summary=dict(pairs=len(d["groups"]),cases=len(cases),
        compatible=sum(r["base"] not in failed for r in cases),
        incompatible_merged=sum(r["merged"] in failed for r in cases),
        minimal_releases=sum(len(r["releases"]) for r in cases),
        withdrawals=sum(len(r["withdrawals"]) for r in cases),
        recovered=sum(i not in failed for r in cases for _,i in r["withdrawals"])),
        scope="保持原受事和所有原判断。只在试加明确的同指前提时，才检验两项相反结论同给。"
              "撤项只是求最小反证的对照，不改底本事实或医学规则。")


def verify(g):
    d=g["referents"]
    require(all(d[k]==v for k,v in _plan(g).items()) and d["proofs"]==_PROOFS and
            all(k in g["dependencies"] for k in _PROOFS),"同指证书或证明引用被改写")
    p,active=_system(g,d)
    _audit(p,active,d)
    get=lambda i:set(d["model"][i])
    for group in d["groups"]:
        for r in group["tests"]:
            require(get(r["base"]).issuperset(group["target"]) and not get(r["merged"]),(group["sources"],"同指"))
            core=set(d["inputs"][r["minimum"]])
            require(not get(r["minimum"]) and core<=set(d["inputs"][r["merged"]]) and
                    all(bool(get(i))==(a in core) for a,i in r["withdrawals"]),
                    ("遗漏可由同次所见重得的条件",group["sources"]))
            require(all(get(i) and core-{a}==set(d["inputs"][i])
                        for a,i in r["releases"]),("极小反证撤项仍冲突",group["sources"]))
    chain=d["sequence"]; targets=set(chain["targets"])
    require(get(chain["full"])>=targets and get(chain["ordinary"]).isdisjoint(targets) and
            all(not targets<=get(i) for _,i in chain["removed"]),"误将自利直接当作全例")
    require(d==build(g),"同指试设回代变化")
    ids={freeze(a):i for i,a in enumerate(p["atoms"]) if i}
    for k,must,never in (
        ("SH01.18@1",[F,N],[A,B]),("SH01.19@2",[B],[F,N]),
        ("SH01.15@1",[F,T],[A,C]),("SH06A.43@2",[PAST],[F,N,A,B]),
        ("SH06A.44@3",[C,CHI],[F,T,A]),("SH08B.16@1",[F,T],[A,C]),
        ("JG10.10@1",[F,N],[A,B])):
        seeds=d["inputs"][d["controls"][k]]
        require(set(map(ids.get,must))<=set(seeds) and not set(map(ids.get,never)).intersection(seeds),("脉名及其分量",k))
    for k in ("WB02B.24@1","WB02H.52@1"):
        require(-ids[F] in d["inputs"][d["controls"][k]],("脉不浮失去明否",k))
    for k in SINGLE_FLOAT:
        require(all(ids[A] in p["laws"][j][0] for j in g["citations"][k]["laws"] if
                    p["laws"][j][2]=="direct"),("明文脉浮只按浮字处理",k))
    return True


def replay(g):
    d=g["referents"]
    p,active=_system(g,d)
    print(invoke(["--run","Replay.lean"],emit([(p,dict(d,active=active),None)]),1),flush=True)
