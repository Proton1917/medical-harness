"""验收中的负对照。只改动每个例子的内存副本。"""
from copy import deepcopy
from collections import Counter
from check_data import check_drug, terminology, refs_of, four_tables, require
from reasoning_checks import check_arithmetic, check_years

def reject(check, label):
    try:
        check()
    except ValueError:
        return
    raise ValueError("未检出故意制造的错误 "+label)

def exercise(doc,files,locs,findings,checked,claim_check,original_check):
    by_line={(v["batch"][:2],v["line"]):v for v in locs.values()}
    meds={r["number"]:r for name,f in findings.items() if name.startswith("BC") and name.endswith(".table")
          for r in f["data"]}
    lex=doc["research"]["terminology"]
    terminology(lex,meds)
    # 先在未扰动的版本上检查，确保失败确实来自本次改动。
    for key in ("NJ77.forecast","SH22.appendix","WB01A.scope"):
        v=findings[key]
        claim_check(v,key.split(".")[0],locs,checked)
        refs_of(v,locs,by_line)
    f=deepcopy(findings["NJ77.forecast"])
    f["proofs"]=[]
    reject(lambda:claim_check(f,"NJ77",locs,checked),"只保留结论")
    f=deepcopy(findings["NJ77.forecast"])
    f["premises"]=[]
    reject(lambda:claim_check(f,"NJ77",locs,checked),"读法被清空")
    f=deepcopy(findings["WB01A.scope"])
    f["evidence"][0]["key"]=by_line["WB",459]["key"]
    reject(lambda:claim_check(f,"WB01A",locs,checked),"同号错卷")
    f=deepcopy(findings["SH22.appendix"])
    require(f["table_sources"],"附录缺少跨篇回指")
    f["table_sources"]=f["table_sources"][1:]
    reject(lambda:refs_of(f,locs,by_line),"遗漏跨篇回指")
    scope=deepcopy(doc["research"]["checked_scope"])
    scope[6]["stated"]=False
    changed={**doc,"research":{**doc["research"],"checked_scope":scope}}
    reject(lambda:original_check(changed,files),"把秋燥未提误判为排除")
    body=files["神农本草经"]
    lost=deepcopy(meds[53]); lost["others"]=[]
    reject(lambda:check_drug(lost,body),"旋花漏掉其根")
    missing=deepcopy(meds[304]); missing["main"]["toxicity"]=False
    reject(lambda:check_drug(missing,body),"未记误判为无毒")
    for n,field,value in [(53,"scope","主药"),(61,"role","功效"),(213,"scope","主药"),
                          (193,"object","小便")]:
        changed=deepcopy(lex)
        next(r for r in changed["matches"] if r["number"]==n)[field]=value
        reject(lambda:terminology(changed,meds),f"{n} 语义越界")
    changed=deepcopy(lex)
    changed["exact_main"][0]["numbers"].append(193)
    reject(lambda:terminology(changed,meds),"将相近词当成精确功效")
    trial=deepcopy(findings["JG13.branches"])
    trial["data"]["branches"][0]["withdraw"][0]["triggered"]=True
    reject(lambda:four_tables(trial,Counter()),"撤去前提后仍标为触发")
    # 未改动的分支已经过独立复算。这里只替换一个读数，其他证据保留。
    for key,field,value in [
        ("X15.fraction","denominator",4),
        ("X15.emended","total",22120),
        ("LS74.remainders","combined_tenths_if_commensurate",6),
        ("NJ53.seventh","seven_positions",list("心肺肝脾肾心肺肝")),
        ("SW56.preceding","with_four",365),
    ]:
        altered=deepcopy(findings[key])
        require(altered["data"]["adopted"][field]!=value,"对照未引入差异 "+key)
        altered["data"]["adopted"][field]=value
        reject(lambda:check_arithmetic(doc,{**findings,key:altered}),key+" 误用校数")
    key="SW71B.restored"
    for field in ("次序","sky","middle","earth","local_line","reading"):
        altered=deepcopy(findings[key])
        table=altered["data"]["adopted"]
        if field=="次序":
            table[22],table[23]=table[23],table[22]
        else:
            table[22][field]=table[21][field]
        reject(lambda:check_years(doc,{**findings,key:altered}),"六十岁表误改 "+field)
    print("负对照通过。缺证、错卷、丢失回指、未知误判、作用范围扩大、错误触发、计算错误和补文错位均被拒绝。",flush=True)
