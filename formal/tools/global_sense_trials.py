"""按未区分义项的旧主体重放同一套判断。保留所有原规则及肯否，只对照当时的实参。"""
from collections import Counter
from global_senses import BIND
from global_math import freeze
from global_program import norm,ordered_codes
from global_class_keys import classify_subject
from global_ledger import require
from global_solver_trials import _solve,_audit
from global_replay import emit,invoke

_PRIMARY=("direct","record","existence","embedded","subclaim")


def _prior(k,f):
    if k=="SH06C.30@12":return "scope","中风"
    if k in ("WB01A.12@1","WB01A.12@2"):return "channel","太阴"
    if "recipe" in f:return "formulation",f["recipe"]
    s=f["subject"][1]
    if label:=classify_subject(k,s):return label
    if f["frame"]=="material":return ("material",f["args"].get("material",s))
    if f["frame"]=="recipe":return ("selected_formula",norm(f["args"].get("prescription",s)))
    return "scope",norm(s)


def program(g):
    p=g["program"]
    atoms=p["atoms"].copy()
    ids={freeze(x):i for i,x in enumerate(atoms) if i}
    laws=p["laws"].copy()
    changes=[]
    for j,(xs,y,kind,refs) in enumerate(laws):
        sources=[k for k in refs if k in BIND and ids.get(BIND[k]) in xs]
        if not sources:continue
        require(all(k in sources or g["citations"][k]["use"]=="parameter" for k in refs),("旧主体牵连其他来源",j))
        old=set()
        for k in sources:
            branch="original" if refs[k]==1 else "selected"
            f=g["parameters"].get(k,{}).get(branch,g["formulae"][g["citations"][k]["formula"]])
            candidate=_prior(k,f)
            if candidate not in ids:
                ids[candidate]=len(atoms)
                atoms.append(list(candidate))
            old.add((ids[BIND[k]],ids[candidate]))
        require(len(old)==1,("同律多引原有异义",sources))
        typed,previous=next(iter(old))
        if previous==typed:continue
        replaces=list(ordered_codes(previous if x==typed else x for x in xs))
        laws[j]=[replaces,y,kind,refs]
        changes.append([j,typed,previous])
    return dict(p,laws=laws,atoms=atoms),changes


def _domain(p,run):
    targets=[j for j in run["active"] if p["laws"][j][2] in _PRIMARY]
    index={};tests={}
    for j in targets:
        key=tuple(p["laws"][j][0])
        tests[j]=index.setdefault(key,len(index))
    return [list(xs) for xs in index],tests


def _summary(g,profile,bad,tests):
    actual=g["profiles"][profile]
    rejected={x["input"] for x in bad}
    previous=[j for j,i in tests.items() if i in rejected]
    typed=set(actual["unreachable"])
    return dict(branches=len(tests),before=previous,after=actual["unreachable"],
        old_only=sorted(set(previous)-typed),typed_only=sorted(typed-set(previous)))


def build(g):
    p,changes=program(g)
    profiles={}
    for name in ("joint","strict"):
        run=g["profiles"][name]
        inputs,tests=_domain(p,run)
        result=_solve(p,run["active"],inputs,name)
        profiles[name]=dict(result,summary=_summary(g,name,result["bad"],tests))
    return dict(changes=changes,extra=p["atoms"][len(g["program"]["atoms"]):],profiles=profiles,
      scope="其余实参、原文及规则固定，恢复辨义前的主体。只比较最小前件逐支可否局部实现。"
            "强统一另有必需列矛盾，局部见证不能作为整体模型。")


def verify(g):
    p,changes=program(g)
    d=g["sense_trials"]
    require(d["changes"]==changes and d["extra"]==p["atoms"][len(g["program"]["atoms"]):] and
            set(d["profiles"])=={"joint","strict"},"旧主体重放未逐项回指")
    for name,row in d["profiles"].items():
        run=g["profiles"][name]
        inputs,tests=_domain(p,run)
        _audit(p,run["active"],dict(row,inputs=inputs),name)
        require(row["summary"]==_summary(g,name,row["bad"],tests) and len(tests)==run["branches"],
                "误合试验漏分支")
    require(d["profiles"]["strict"]["summary"]["old_only"],"未保存误合反例")
    return True


def replay(g):
    p,_=program(g)
    tasks=[]
    for name,row in g["sense_trials"]["profiles"].items():
        run=g["profiles"][name]
        inputs,_=_domain(p,run)
        tasks.append((dict(p,inputs=inputs),dict(row,active=run["active"]),None))
    print(invoke(["--run","Replay.lean"],emit(tasks),len(tasks)),flush=True)
