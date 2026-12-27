"""由已确认批号生成公开模块的导入、命题清单及审计入口。"""
from pathlib import Path
import argparse
import re
from outline import FORMAL, PLANS, plans

PKG=FORMAL/"MedicalHarness"
STUDIES=PKG/"Studies"
AGGREGATE=PKG/"Studies.lean"
UNIFIED=PKG/"Unified.lean"
APPLICATION=PKG/"Application.lean"
AUDIT=FORMAL/"Audit.lean"
BREAK="-- 全书研究与逐条证据"
SOURCE=re.compile(r"(?m)^\s*import MedicalHarness.Studies\.(\w+)\b")
CLAIM=re.compile(r"(?m)^(?:@\[[^\]\n]*\]\s*)?(?:theorem|lemma)\s+([\w'.]+)")
SUPPLEMENT=("SWMore","LSMore","NJMore","SHMore","JGMore","WBMore","BCMore",
            "Passages","Appendix","WBPassages","NumericReadings","NumericCases","Conflict","YearReading",
            "NJReading","VariantChecks","ReadingConsequences","ScopedReadings")
PLAN=[k for k,*_ in plans()]
CROSS=(PLANS/"跨经典联合证明.md").read_text(encoding="utf-8")
DEPS={"X"+s[:2]:set(re.findall(r"\b(?:SW|LS|SH|JG|NJ|WB|BC)\d{2,3}[A-Z]?\b",s))
      for s in re.split("^### X",CROSS,flags=re.M)[1:]}

def current():
    return set(SOURCE.findall(AGGREGATE.read_text()))-set(SUPPLEMENT) if AGGREGATE.exists() else set()

def ordered(ids):
    known=set(PLAN)|set(DEPS)
    if ids-known:
        raise ValueError(sorted(ids-known))
    first=["SW02","LS55","NJ77","SH08A","JG01A","WB01A","BC000","BC001"]
    keys=list(dict.fromkeys(first+PLAN+list(DEPS)))
    return [k for k in keys if k in ids]

def modules(ids):
    seen={}
    def visit(k):
        if k not in seen:
            f=STUDIES/(k+".lean")
            body=f.read_text(encoding="utf-8")
            seen[k]=body
            for sub in SOURCE.findall(body):
                visit(sub)
    for k in ordered(ids)+list(SUPPLEMENT):visit(k)
    return seen

def public_names(files):
    pairs={}
    for path in files:
        text=path.read_text(encoding="utf-8")
        stack=[]
        for line,s in enumerate(text.splitlines(),1):
            if s.startswith("namespace "):
                stack.append(s.split()[1])
            elif s.startswith("end ") and stack and s.split()[1]==stack[-1]:
                stack.pop()
            elif m:=CLAIM.match(s):
                name=".".join([*stack,m[1]])
                if not stack or name in pairs:
                    raise ValueError(f"定理定位冲突 {path.name} {line} {name}")
                pairs[name]=(path,line)
    return pairs

def render(ids):
    keys=ordered(ids)
    known=modules(ids)
    imports=[f"import MedicalHarness.Studies.{k}" for k in keys+list(SUPPLEMENT)]
    rows=[f'  ("{k}",{k}.findings)' for k in keys]
    s="import MedicalHarness.Review\n"+"\n".join(imports)+"\n\nnamespace MedicalHarness.Studies\n\n"
    s+="/-- 每个批号对应一组可独立回查的命题。 -/\n"
    s+="private def initial : List Review.Group := [\n"+",\n".join(rows)+"]\n\n"
    s+="private def additions := "+" ++ ".join(k+".findings" for k in SUPPLEMENT)+"\n\n"
    s+="def groups : List Review.Group := initial.map fun (k,rows) =>\n  (k,rows ++ additions.filter (fun r => r.id.startsWith (k ++ \".\")))\n\n"
    s+="#guard (groups.map (·.2.length)).sum == (initial.map (·.2.length)).sum + additions.length\n\nend MedicalHarness.Studies\n"
    chapters=sorted((PKG/"Unified").glob("*.lean"))
    contents=sorted((PKG/"Unified").rglob("*.lean"))
    unified="".join(f"import MedicalHarness.Unified.{p.stem}\n" for p in chapters)
    applications=sorted((PKG/"Application").glob("*.lean"))
    application="".join(f"import MedicalHarness.Application.{p.stem}\n" for p in applications)
    extra=list(public_names([PKG/"Evidence.lean",PKG/"Concordance.lean",PKG/"Vocabulary.lean",
                           PKG/"Semantics.lean",PKG/"SemanticBridge.lean",PKG/"SemanticAudit.lean"]+
                           [STUDIES/(k+".lean") for k in sorted(known)] +
                           sorted((PKG/"Global").rglob("*.lean")) + contents + applications))
    a=AUDIT.read_text(encoding="utf-8").split(BREAK)[0].rstrip()+"\n\n"+BREAK+"\n"
    existing=set(re.findall(r"^#print axioms (\S+)",a,re.M))
    a+="".join("#print axioms "+name+"\n" for name in extra if name not in existing)
    a+="#eval MedicalHarness.Review.audit MedicalHarness.Studies.groups\n"
    return ((AGGREGATE,s),(UNIFIED,unified),(APPLICATION,application),(AUDIT,a))

def update(ids):
    for p,data in render(ids):
        if not p.exists() or p.read_text(encoding="utf-8")!=data:
            p.write_text(data,encoding="utf-8")

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("codes",nargs="*")
    parser.add_argument("--write",action="store_true")
    args=parser.parse_args()
    ids=current()|set(args.codes)
    for x,required in DEPS.items():
        if x in ids and required-ids:raise SystemExit(f"{x} 仍缺少 {sorted(required-ids)}")
    if args.write:update(ids)
    for path,data in render(ids):
        if not path.exists() or path.read_text(encoding="utf-8")!=data:
            raise SystemExit(f"请先核对 {path.name} 和新命题清单。")
    print(f"已接入 {len(ids)} 组研究。")
