"""统一验收入口。用独立 JSON 解析器和原始底本复查 Lean 交付。"""
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import json
import re
import subprocess
import os
from outline import ROOT, FORMAL, BOOKS, TITLES, INDEX, make
from register import AUDIT, DEPS, PLAN, current, render
from check_data import check_all
from controls import exercise
from reasoning_checks import check_arithmetic, check_minimal, check_new_studies
from verify_semantics import check_semantics
from verify_global import validate as check_global

OUTPUT = ROOT / "data" / "medical-harness.json"
STATES = ("已证明", "已反驳", "前提不足", "前提矛盾", "验证未完成")
STANDARD = {"propext","Classical.choice","Quot.sound"}

def ensure(ok, description):
    if not ok: raise ValueError(description)

def unique(items):
    result={}
    for k,v in items:
        ensure(k not in result, "JSON 重复键 "+k)
        result[k]=v
    return result

def load_json(raw):
    return json.loads(raw,object_pairs_hook=unique)

def review_axioms(log):
    matches=re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^]]*)\])",log,re.M)
    checked={name:set(filter(None, re.split(r",\s*", deps))) for name,deps in matches}
    wanted=set(re.findall(r"^#print axioms (\S+)",AUDIT.read_text(),re.M))
    ensure(set(checked)==wanted and wanted, f"实际公理审计不完整 {sorted(wanted - checked.keys())[:12]}")
    for name,deps in checked.items():
        ensure(deps<=STANDARD, f"{name} 的公理依赖超出范围 {deps-STANDARD}")
    return checked

def locate(doc):
    files={f:[""]+(ROOT/"corpus"/(f+".txt")).read_text(encoding="utf-8").splitlines()
           for f in set(BOOKS.values())}
    rows=doc["research"]["locations"]
    outline=make()
    ensure(INDEX.read_text(encoding="utf-8")==outline, "定位清单过期")
    ensure(len(rows)==len(outline.splitlines())==7504,"原文行数不符")
    keys={}
    for r,record in zip(rows,outline.splitlines()):
        key,batch,n,h,clause,role,anchor=record.split("\t")
        original=files[BOOKS[batch[:2]]][int(n)]
        ensure((r["key"],r["batch"],r["line"],r["chapter_line"],r["clause"],r["role"],r["book"])==
               (key,batch,int(n),int(h),None if clause=="-" else clause,role,TITLES[batch[:2]]),f"定位错误 {key}")
        ensure(r["text"]==original and original.startswith(anchor) and key not in keys, f"底本不符 {key}")
        keys[key]=r
    return files,keys

def check_original(doc,files):
    ensure(doc["schema_version"]==3,"格式版本错误")
    seen=set()
    for p in doc["passages"]:
        src=p["source"]
        lines=files[Path(src["file"]).stem]
        ensure(src["id"] not in seen and p["text"]=="\n".join(lines[src["line_start"]:src["line_end"]+1]), src)
        seen.add(src["id"])
    ensure(len(seen)==16,"旧引文缺失")
    t=doc["topics"]
    ensure(set(t)==set("yangming temporal prevention exceptions materia_medica".split()),"旧专题缺失")
    meds=t["materia_medica"]["entries"]
    ensure([r["number"] for r in meds]==list(range(241,366)),"下品编号不符")
    for r in meds:
        start=r["source"]["line_start"]
        ensure([r["heading"],r["body"]]==files["神农本草经"][start:start+2] and r["evidence"] in r["body"],r["title"])
    ensure(Counter(r["toxicity"]["asserted"] for r in meds)=={True:68,False:52,None:5},"毒性投影错误")
    scope=doc["research"]["checked_scope"]
    ensure([k["display"] for k in scope]==["风温","温热","温疫","温毒","暑温","湿温","秋燥","冬温","温疟"],"九类名录错误")
    for k,v,item in zip(scope,[True,True,True,False,False,False,None,True,False],t["exceptions"]["kinds"]):
        ensure(k["stated"] is v and item["in_scope"] is v and k["display"]==item["name"],"第四条范围不符")
    ensure(len(t["exceptions"]["kinds"])==9,"温病分支缺失")
    ensure(t["yangming"]["predicates"]["G"]=="胃家实","简体显示不符")
    ensure(t["temporal"]["observations"][1]["fever"] is False and
           t["temporal"]["observations"][0]["fever"] is None,"未记与否定混淆")

def check_claim(f,batch,locations,checked):
    name=f["id"]
    ensure(name.startswith(batch+".") and f["question"].strip() and f["result"].strip(),name)
    ensure(f["status"] in STATES and f["premises"] and f["evidence"],"证据不完整 "+name)
    if f["status"]!="验证未完成":
        ensure(f["proofs"] and f["data"] is not None,"证据不完整 "+name)
    ensure(set(f["proofs"])<=checked.keys(),f"{name} 尚未审计 {set(f['proofs'])-checked.keys()}")
    refs=set()
    for q in f["evidence"]:
        p=locations[q["key"]]
        ensure(q["quote"].strip() and q["quote"] in p["text"],f"{name} 错引 {p['key']}")
        refs.add(p["batch"])
    ensure(batch.startswith("X") or batch in refs,"没有本批依据 "+name)
    return refs

def check(doc,checked):
    files,locs=locate(doc)
    check_original(doc,files)
    groups=doc["research"]["studies"]
    available=current()
    ensure(available==set(PLAN)|set(DEPS),"分批计划与实际入口不一致")
    ensure(available=={g["batch"] for g in groups} and len(available)==len(groups),"批次遗漏或重复")
    findings={}
    for g in groups:
        k=g["batch"]; refs=set()
        ensure(g["findings"], "空批次 "+k)
        for f in g["findings"]:
            ensure(f["id"] not in findings,"重号 "+f["id"])
            refs.update(check_claim(f,k,locs,checked))
            findings[f["id"]]=f
        if k in DEPS:
            ensure(DEPS[k]<=available,k+" 依赖未就绪")
            ensure(DEPS[k]<=refs,f"{k} 未逐项关联 {sorted(DEPS[k]-refs)}")
    stats=check_all(doc,files,locs,findings)
    stats.update(check_semantics(doc,locs,files,checked))
    stats["算术校读"]=check_arithmetic(doc,findings)
    stats["前提组合"]=check_minimal(findings)
    stats.update(check_new_studies(doc,findings,files))
    exercise(doc,files,locs,findings,checked,check_claim,check_original)
    print("独立核验",dict(stats),flush=True)
    return locs,findings

def invoke(args):
    print("+",*args,flush=True)
    proc=subprocess.run(args,cwd=FORMAL,encoding="utf-8",stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if proc.returncode:
        errors=[s for s in proc.stdout.splitlines() if "error" in s or "错误" in s]
        raise RuntimeError("\n".join(errors[:25])+"\n"+proc.stdout[-1500:])
    return proc.stdout

def run(write=False):
    os.chdir(FORMAL)
    tmp=FORMAL/".lake"/"tmp"
    tmp.mkdir(parents=True,exist_ok=True)
    os.environ.update(LEAN_PATH=".lake/build/lib/lean",TMPDIR=str(tmp))
    ensure("version 4.28.0," in invoke(["lean","--version"]),"Lean 工具链不符")
    for path,data in render(current()):
        ensure(path.read_text()==data, "审计或入口过期 "+path.name)
    build=invoke(["lake","--wfail","build"])
    print(build.splitlines()[-1],flush=True)
    invoke(["lake","env","leanchecker","MedicalHarness"])
    log=invoke(["lake","env","lean","Audit.lean"])
    checked=review_axioms(log)
    print(f"公理依赖审阅 {len(checked)}，其中 {sum(not v for v in checked.values())} 无依赖。",flush=True)
    generate=["lake","env","lean","--run","Export.lean"]
    legacy=invoke(generate+["--v3"])
    if write:
        raw=invoke(generate)
        ensure(raw.startswith(legacy[:-2]+',\n"global":'),"原版本 3 投影有变化")
        # 安装的就是写前验证过的完整内容。再独立运行 --check 从原始资料逐字重算。
        # 先在同一项目内暂存，避免长时间的重编译或中途写入打断正在查询的进程。
        with TemporaryDirectory(dir=tmp) as work:
            draft=Path(work)/OUTPUT.name
            draft.write_text(raw,encoding="utf-8")
            candidate=load_json(raw)
            del raw
            check(candidate,checked)
            check_global(candidate,checked,kernel=False)
            del candidate
            OUTPUT.parent.mkdir(exist_ok=True)
            draft.replace(OUTPUT)
    invoke(generate+["--check"])
    raw=OUTPUT.read_text(encoding="utf-8")
    ensure(raw.startswith(legacy[:-2]+',\n"global":'),"原版本 3 字段无法逐字复现")
    doc=load_json(raw)
    del raw,legacy
    locs,findings=check(doc,checked)
    check_global(doc,checked)
    print(f"验收通过，底本 {len(locs)} 行，{len(current())} 批，{len(findings)} 题，{dict(Counter(f['status'] for f in findings.values()))}。",flush=True)
    return doc,checked

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write",action="store_true",help="通过检查后重建交付 JSON")
    parser.add_argument("--reports",action="store_true",help="核对分批报告，配合 --write 可重建")
    args=parser.parse_args()
    doc,checked=run(args.write)
    if args.reports:
        from reports import reports
        reports(doc,checked,args.write)
        from unified_registry import review
        review(doc,args.write)
