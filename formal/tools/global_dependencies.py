"""从公理审计入口和已编译模块取回逐题证明依赖。打印的名称边仅记录可见引用。
完整性依据是可重放的 Lean 声明及其内核公理集，不用文本匹配断言未显示的依赖不存在。
"""
import os
import re
import subprocess
from global_ledger import require
from register import AUDIT,FORMAL

AXIOMS={"Classical.choice","Quot.sound","propext"}
PRINTED=re.compile(r"(?m)^(?:@\[[^\n]*?\] )?theorem (MedicalHarness\.[\w'.]+?)(?:\.\{[^}]+\})? : ")
REFERENCE=re.compile(r"\bMedicalHarness(?:\.[\w']+)+")


def extract(index):
    public=set(index)
    names=re.findall(r"^#print axioms (\S+)",AUDIT.read_text(encoding="utf-8"),re.M)
    require(len(names)==len(public) and set(names)==public,
            ("未接入 Audit.lean",sorted(public-set(names))[:8]))
    dependencies={}
    for i in range(0,len(names),400):
        part=names[i:i+400]
        code="import MedicalHarness\nset_option pp.fullNames true\nset_option pp.proofs true\n"
        code+="".join("#print "+n+"\n" for n in part)
        code+="".join("#print axioms "+n+"\n" for n in part)
        proc=subprocess.run(["lake","env","lean","--stdin"],input=code,cwd=FORMAL,encoding="utf-8",
             stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
             env=dict(os.environ,LEAN_PATH=".lake/build/lib/lean",TMPDIR=str(FORMAL/".lake/tmp")))
        require(proc.returncode==0,("读取 Lean 声明失败",proc.stdout[-800:]))
        output=proc.stdout
        rows=list(PRINTED.finditer(output))
        require([m[1] for m in rows]==part,("声明定位失败",set(part)-{m[1] for m in rows}))
        namesets=re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^]]*)\])",output,re.M)
        axioms={n:sorted(filter(None,re.split(r",\s*",words))) for n,words in namesets}
        require(set(axioms)==set(part) and all(set(a)<=AXIOMS for a in axioms.values()),"审计公理集不符")
        for j,m in enumerate(rows):
            name=m[1]
            end=rows[j+1].start() if j+1<len(rows) else output.index("'"+part[0]+"' ")
            statement=output[m.end():end].strip()
            typ,sep,body=statement.partition(" :=\n")
            require(sep and body,("证明体缺失",name,statement[:120]))
            deps=sorted(set(REFERENCE.findall(statement))&public-{name})
            dependencies[name]=dict(type=typ,uses=deps,axioms=axioms[name])
    return dependencies


def review(index,deps,checked):
    require(index.keys()==deps.keys()==checked.keys(),"声明或定理依赖不齐")
    for k,record in deps.items():
        require(record["type"] and set(record["axioms"])==set(checked[k])<=AXIOMS and
            record["uses"]==sorted(set(record["uses"])) and k not in record["uses"] and
            all(d in deps and set(deps[d]["axioms"])<=set(record["axioms"])
                for d in record["uses"]),("证明依赖错误",k))
    closed=set()
    def visit(k,ancestors):
        if k in closed:return
        require(k not in ancestors,("证明循环引用",k))
        for name in deps[k]["uses"]:visit(name,ancestors|{k})
        closed.add(k)
    for k in deps:visit(k,set())
    return sum(len(x["uses"]) for x in deps.values())
