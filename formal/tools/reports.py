"""按通过复验的研究记录写分批报告。引文与命题在 JSON 中只有一种标识。"""
from collections import Counter, defaultdict
from pathlib import Path
import re
from outline import ROOT, PLANS, TITLES, BOOKS, plans
from register import PKG, STUDIES, DEPS, CROSS, current, modules, public_names
from lookup import sources, label
from check_data import HEADINGS, require

OUT=ROOT/"docs"/"研究"
STATES=("已证明","已反驳","前提不足","前提矛盾","验证未完成")
TITLES_ORDER=[*TITLES,"X"]
BATCHES={k:(title,book,a,b) for k,title,book,a,b in plans()}
CROSS_TITLES=dict(re.findall(r"^### (X\d+) (.+)$",CROSS,re.M))
NAMES={**TITLES,"X":"跨经典联合证明"}
LIMITS={
 "SW":"同一行内的问答、比喻和列举可能有多种切分。条件表只在各自语境中正向使用。多次引用同一条判断不重复计算概念。",
 "LS":"须区分行度、时点、身体方位和评语。相同数字或相同评语不足以合并对象。部分长段只检验所列关系。",
 "NJ":"设问、答辞、举例和附注分别处理。举例提供实例，只有另列的全称前提才能推广到其他对象。",
 "SH":"逐组核对所选条件。未提供某组证据只说明当前分支缺依据。方名、方后文字与异文须分别追溯。",
 "JG":"正文、校语、附方及回指按来源区分。缺少配伍或组成记录时保留未知，不从同名方补写内容。",
 "WB":"正文、转引与解释各有范围。条件表核查整组需要哪些证据，多个可选分支不表示需要同时采用。",
 "BC":"主药、附载对象、药用部位、状态和未辨归属分别统计。药性指底本文字，不能据此判断现代毒性、疗效或安全性。",
 "X":"结果只在列明的跨书前提下成立。去掉一项前提后，须以反例或独立证明判断原结论是否还能得到。",
}

def proof_positions():
    base=["Yangming","Temporal","Prevention","Exceptions","MateriaMedica","SemanticAudit","Evidence","Concordance","Vocabulary","Semantics","SemanticBridge"]
    files=[STUDIES/(k+".lean") for k in modules(current())]+[PKG/(k+".lean") for k in base]
    return public_names(files)

def esc(text):
    return text.replace("|","\\|").replace("\n"," ").replace("<","&lt;").replace(">","&gt;")

def short(text,n=50):
    return text if len(text)<=n else text[:n]+"…"

def link(p):
    return "../../corpus/"+BOOKS[p["batch"][:2]]+".txt#L"+str(p["line"])

def source_ref(loc,quote=None):
    title=label(loc)
    text=loc["text"] if quote is None else quote
    return f"[{esc(title)} · 第 {loc['line']} 行]({link(loc)})　{esc(short(text,56))}"

def more_links(keys,locs):
    """合并底本中连续出现的引文，跨篇或越过未引段落必断开。"""
    refs=sorted({(k.split(".")[0],int(k.split(".")[1])):locs[k] for k in keys}.items(),
                key=lambda p:(p[1]["book"],p[1]["line"]))
    runs=[]
    for (code,ordn),r in refs:
        if runs and runs[-1][0]==code and runs[-1][1]+1==ordn and runs[-1][2]["chapter_line"]==r["chapter_line"]:
            runs[-1][1]=ordn
            runs[-1][3]=r["line"]
        else:
            runs.append([code,ordn,r,r["line"]])
    result=[]
    for _,_,r,end in runs:
        suffix="" if r["line"]==end else f"–{end}"
        url=link(r)+("" if not suffix else f"-L{end}")
        result.append(f"[《{r['book']}》{r['line']}{suffix} 行]({url})")
    return "、".join(result)

def theorem_ref(n,positions):
    f,line=positions[n]
    return f"[`{n.split('.')[-1]}`](../../{f.relative_to(ROOT)}#L{line})"

def count_text(claims):
    c=Counter(x["status"] for x in claims)
    return "，".join(f"{key} {c[key]} 项" for key in STATES if c[key])

def title(k):
    return CROSS_TITLES[k] if k.startswith("X") else f"《{TITLES[k[:2]]}》{BATCHES[k][0]}"

def next_batch(batch):
    if batch.startswith("X"):return None
    code=batch[:2]
    start={"LS":["LS55"],"SW":["SW02"],"SH":["SH08A"],"JG":["JG01A"],"WB":["WB01A"],
           "NJ":["NJ77"],"BC":["BC000","BC001"]}[code]
    sequence=list(dict.fromkeys(start+[k for k in BATCHES if k.startswith(code)]))
    i=sequence.index(batch)
    return sequence[i+1] if i+1<len(sequence) else None

def case_anchor(case_id):
    return "case-"+case_id.lower().replace(".","-")

def case_ref(case,locs,folder="../校读/"):
    book=locs[case["keys"][0]]["book"]
    return f"[{case['id']}]({folder}{book}.md#{case_anchor(case['id'])})"

def render_group(batch,fs,locs,positions,checked,arithmetic,cases):
    code="X" if batch.startswith("X") else batch[:2]
    refs={q["key"] for f in fs for q in f["evidence"]}
    table={k for f in fs for k in f["table_sources"]}-refs
    proofs=list(dict.fromkeys(p for r in fs for p in r["proofs"]))
    by_axiom=sum(not checked[n] for n in proofs)
    content=[f"# {batch}　{title(batch)}","[全部报告](目录.md) · [核验方法](../形式化方法.md) · "
             f"[分批源码](../../formal/MedicalHarness/Studies/{batch}.lean) · [统一数据](../../data/medical-harness.json)",
             f"本批 {len(fs)} 个研究问题，{count_text(fs)}。"]
    if code=="X":
        content.append("相关分书批次　"+"、".join(f"[{k}]({k}.md)" for k in sorted(DEPS[batch])))
    else:
        desc,book,a,b=BATCHES[batch]
        items=[r for r in locs.values() if r["batch"]==batch and r["role"] not in HEADINGS]
        hit=sum(r["key"] in refs for r in items)
        content.append(f"[底本第 {a}–{b} 行](../../corpus/{book}.txt#L{a}-L{b})共 {len(items)} 个非标题行，"
                       f"本批直接引用其中 {hit} 行。引用行数只供查漏。")
        counts=Counter(p["scope"] for p in items)
        ids=list(dict.fromkeys(c for p in items for c in p["readings"]))
        n=sum(len(p["items"]) for p in items)
        count=sum(x["test"]["full"]=="本项适用" for p in items for x in p["items"])
        content.append(f"本批有分项的正文行 {sum(bool(p['items']) for p in items)}/{len(items)}。"
                       f"共 {n:,} 个分项，其中 {count:,} 项在条件齐备时保留原语气，{n-count:,} 项仅供回查。"
                       f"涉及未决校读 {counts['分项有未决']} 行。"
                       "逐项检查见[语义审计](../语义膨胀检查.md)。")
        if ids:
            content.append("### 本批原文涉及的校读")
            lines=["| 案号 | 题引 | 采用读法或未决问题 |","| --- | --- | --- |"]
            for cid in ids:
                c=cases[cid]
                decision=c["preferred"] or "**未决**　"+c["issue"]
                lines.append(f"| {case_ref(c,locs)} | {esc(c['anchor'])} | {esc(decision)} |")
            content.append("\n".join(lines))
            content.append("表中列本轮校读。下文分别核验各题列明的读法，保留底本分支和反例。")
        related=[n for n,ids in DEPS.items() if batch in ids]
        if related:content.append("对读　"+"、".join(f"[{k} {CROSS_TITLES[k]}]({k}.md)" for k in related))
    content.append(LIMITS[code])
    for f in fs:
        status=f["status"]
        content.extend([f'<a id="study-{f["id"].lower().replace(".","-")}"></a>\n\n## {esc(f["question"])}',f"**{status}**　{esc(f['result'])}",
          "**读法和前提**\n\n"+"\n".join("- "+esc(x) for x in f["premises"])])
        if f["reading_cases"]:
            content.append("**校读对照**　"+"、".join(case_ref(cases[c],locs) for c in f["reading_cases"]))
        changes=[c for c in arithmetic if f["id"] in c["originals"]]
        if changes:
            content.append("**原读复算**　以上结论限于所列的原始前提。相关的[算术校勘文献](../算术校勘文献.md)和校读结果见"+
                           "、".join(f"[{r['topic']}（{r['reading']}）]({r['reading'].split('.')[0]}.md)" for r in changes)+"。")
        revision=next((c for c in arithmetic if c["reading"]==f["id"]),None)
        if revision:
            content.append("**"+revision["decision"]+"**　"+f["data"]["basis"]+"。详见[算术校勘文献](../算术校勘文献.md)。")
            content.append("\n".join(f"- [《{w['book']}》{w['section']}]({w['url']})　{w['quote']}"
                                        for w in f["data"]["witnesses"]))
        citations=list(dict.fromkeys((q["key"],q["quote"]) for q in f["evidence"]))
        shown=citations[:3] if len(citations)>5 else citations
        content.append("**原文依据**\n\n"+"\n".join("- "+source_ref(locs[k],s) for k,s in shown))
        if len(citations)>len(shown):
            remaining=list(dict.fromkeys(k for k,s in citations[len(shown):]))
            content.append("其余引文　"+more_links(remaining,locs))
        if f["table_sources"]:
            content.append("共用表另引　"+more_links(f["table_sources"],locs))
        if f["proofs"]:
            content.append("**Lean 证据**　"+"、".join(theorem_ref(n,positions) for n in dict.fromkeys(f["proofs"])))
        content.append(f"完整引文、假设和计算结果可按 `{f['id']}` [回查](../形式化方法.md#按问题和原文回查)。")
    content+=["## 验收记录",
        f"本批引用 {len(proofs)} 个不同的定理，其中 {by_axiom} 个无公理依赖。"+
        ("其余仅用 Lean 标准公理。" if len(proofs)>by_axiom else "")+
        "全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。",
        f"共涉及 {len(refs)} 个直接引文位置，另有 {len(table)} 个只供查表的出处。"
        "同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。"]
    nxt=next_batch(batch)
    if nxt:content.append(f"下一批可查 [{nxt}　{title(nxt)}]({nxt}.md)。")
    return "\n\n".join(content)+"\n"

def render_index(groups):
    parts=["# 五部经典研究报告目录",
      "[研究总览](../全书研究结果.md) · [逐案校读](../全文校读.md) · [复现和查询](../形式化方法.md) · [分批计划](../五部经典形式化证明推进计划.md)",
      "每个批次的报告按问题列出读法、结论、引文和定理。编号对应底本范围，分书先按文献顺序排列，跨经典研究另列。表中数字为研究问题数量。",
      " · ".join(f"[{n}](#{n})" for n in NAMES.values())]
    by_code={r["batch"]:r["findings"] for r in groups}
    for code in TITLES_ORDER:
        keys=[k for k in [*BATCHES,*DEPS] if k.startswith(code)]
        sub=[x for k in keys for x in by_code[k]]
        parts.extend(["## "+NAMES[code],f"{len(keys)} 组，{count_text(sub)}。"])
        rows=["| 批次与范围 | 问题数 | 已证明 | 已反驳 | 前提不足 | 前提矛盾 | 未完成 |",
              "| --- | ---: | ---: | ---: | ---: | ---: | ---: |"]
        for k in keys:
            f=by_code[k]
            c=Counter(x["status"] for x in f)
            desc=CROSS_TITLES[k] if code=="X" else BATCHES[k][0]
            rows.append(f"| [{k}　{desc}]({k}.md) | {len(f)} | "+" | ".join(str(c[s]) for s in STATES)+" |")
        parts.append("\n".join(rows))
    return "\n\n".join(parts)+"\n"


def rendering_cases(name,code,subset,locs,groups):
    ps=[p for p in locs.values() if p["book"]==name]
    body=[p for p in ps if p["role"] not in HEADINGS]
    total=sum(len(p["items"]) for p in body)
    count=Counter(c["decision"] for c in subset)
    citations=sum(len(c["sources"]) for c in subset)
    questions=[f for g in groups if g["batch"].startswith(code) for f in g["findings"]]
    direct=defaultdict(list)
    for g in groups:
        for f in g["findings"]:
            for key in f["reading_cases"]:direct[key].append(f["id"])
    parts=[f"# 《{name}》全文分项与校读",
           f"[五部校读总表](../全文校读.md) · [本书研究](../研究/目录.md#{name}) · [查询方法](../形式化方法.md#按问题和原文回查)",
           f"本书共 {len(ps):,} 个非空行。除 {len(ps)-len(body)} 个结构行外，{sum(bool(p['items']) for p in body):,}/{len(body):,} 行有分项，"
           f"共 {total:,} 项。单书研究 {len(questions)} 题，{count_text(questions)}。",
           f"校读 {len(subset)} 案，采用 {count['采用']} 案，未决 {count['未决']} 案，共 {citations} 次书证。"
           "各案按首处原文排列。题引相交只说明位置重叠，采用读法以本案的范围和理由为准。",
           LIMITS[code]]
    for c in sorted(subset,key=lambda x:locs[x["keys"][0]]["line"]):
        cid=c["id"]
        p=locs[c["keys"][0]]
        parts.append(f'<a id="{case_anchor(cid)}"></a>\n\n## {cid}　{esc(c["issue"])}')
        parts.append(f'[{label(p)} · 第 {p["line"]} 行]({link(p)})　「{esc(c["anchor"])}」　'
                     f'[本批证明](../研究/{p["batch"]}.md)')
        if len(c["keys"])>1:
            parts.append("相关原文　"+"、".join(f'[{label(locs[k])} · 第 {locs[k]["line"]} 行]({link(locs[k])})'
                                            for k in c["keys"][1:]))
        if c["preferred"]:
            parts.extend(["**采用**　"+esc(c["preferred"]),"**另一读法**　"+esc(c["other"])])
        else:parts.append("**未决**　"+esc(c["other"]))
        parts.append(esc(c["rationale"]))
        ev=[]
        for x in c["sources"]:
            book=x["book"].strip("《》")
            ev.append(f'- {x["evidence"]}　[《{esc(book)}》{esc(x["section"])}]({x["url"]})　「{esc(x["quote"])}」')
        parts.append("\n".join(ev))
        parts.append("题引相交分项　"+"、".join(f'`{uid}`' for uid in dict.fromkeys(
              uid for h in c["anchor_hits"] for uid in h["items"])))
        if direct[cid]:
            parts.append("专门比较　"+"、".join(
                f'[{sid}](../研究/{sid.split(".")[0]}.md#study-{sid.lower().replace(".","-")})'
                for sid in direct[cid]))
    return "\n\n".join(parts)+"\n"


def index_cases(cases,locs):
    pending=[c for c in cases.values() if c["decision"]=="未决"]
    kinds=Counter(w["evidence"] for c in cases.values() for w in c["sources"])
    related={k for c in pending for k in c["keys"]}
    p=["# 五部经典全文校读",
       "[研究总览](全书研究结果.md) · [底本记录](底本与整理记录.md) · [算术校勘](算术校勘文献.md) · [本草专题](本草校读.md)",
       f"共 {len(cases):,} 案，采用 {len(cases)-len(pending):,} 案，未决 {len(pending)} 案。未决案涉及 {len(related)} 个正文行。"
       "同一案的多个书证共同支持一次取舍，不能把网页或短引次数当作独立传本数。",
       "保留本地原文和旧读。采用表示在所列语境下有证据选择一种读法。未决时保留候选和检索到的分歧，不将未知改写成否定。"
       "作者自述不备载、所引说法先天不确定和现存传本分歧分别记录。分批报告仍会展示可供反证的原读。",
       "## 分书索引"]
    rows=["| 分书 | 校读 | 采用 | 未决 | 书证引次 | 关联正文行 |","| --- | ---: | ---: | ---: | ---: | ---: |"]
    for code,name in TITLES.items():
        cs=[c for c in cases.values() if c["id"].startswith(code)]
        n=sum(c["decision"]=="采用" for c in cs)
        rows.append(f"| [《{name}》](校读/{name}.md) | {len(cs)} | {n} | {len(cs)-n} | {sum(len(c['sources']) for c in cs)} | {len({k for c in cs for k in c['keys']})} |")
    rows.append(f"| **合计** | **{len(cases)}** | **{len(cases)-len(pending)}** | **{len(pending)}** | **{sum(kinds.values()):,}** | **{len({k for c in cases.values() for k in c['keys']}):,}** |")
    p.append("\n".join(rows))
    p.append("书证引次按实际阅读材料区分，"+"、".join(f"{k} {kinds[k]:,} 次" for k in ("传本","注释","校记","本文","研究","摘要"))+
        "。本文是项目底本中的互证。摘要只支持实际可读到的文字，未据此推断全文。")
    p.append("## 未决案与证据限度")
    for c in sorted(pending,key=lambda c:(list(BOOKS).index(c["id"][:2]),locs[c["keys"][0]]["line"])):
        pos=locs[c["keys"][0]]
        p.append(f"### {label(pos)}　{esc(c['issue'])}\n\n"
                 f"{case_ref(c,locs,'校读/')}　[「{esc(c['anchor'])}」]({link(pos)[3:]})\n\n"
                 f"{esc(c['rationale'])}")
    p.extend(["## 怎样核实一项校读",
              "分书报告给出原句、采用和对照、理由、逐条书证及相关定理。判断关涉的其他行请同时查阅。多处短引在同一行相交时，按各自的字符范围复核。",
              "```sh\npython3 -B formal/tools/lookup.py --id NJ.336.2\npython3 -B formal/tools/lookup.py --reading 五志过极 --detail\npython3 -B formal/tools/lookup.py --unresolved\n```"])
    return "\n\n".join(p)+"\n"


def gap_report(locs):
    """交接清单保持原状，按旧定位逐行重算分项的当前覆盖。"""
    from semantics import token
    prior=(ROOT/"docs"/"全文形式化缺项.tsv").read_text(encoding="utf-8").splitlines()[1:]
    out=["分工\t分书\t定位标识\t底本\t行号\t交接状态\t交接已录项数\t交接缺字\t本轮分项数\t本轮缺字\t所涉校读"]
    seen=set()
    for ln in prior:
        group,book,key,filename,no,status,n,old,off,quote=ln.split("\t")
        pos=locs[key]
        require(key not in seen and pos["line"]==int(no) and pos["book"]==book and
                pos["text"][int(off):].startswith(quote) and BOOKS[key[:2]]+".txt"==filename,
                "交接原句或位置不符 "+key)
        seen.add(key)
        covered=set(j for x in pos["items"] for j in range(x["start"],x["end"]))
        missing=sum(token(x) and j not in covered for j,x in enumerate(pos["text"]))
        require(pos["items"] and not missing,"交接行仍缺分项 "+key)
        out.append("\t".join([group,book,key,filename,no,status,n,old,str(len(pos["items"])),str(missing),"、".join(pos["readings"])]))
    require(len(seen)==725 and any(p["line"]==798 and "WBC.selection" in p["readings"] for p in locs.values()),
            "交接项数或温病略载说明缺失")
    return "\n".join(out)+"\n"


def report_set(doc,checked):
    positions=proof_positions()
    locs=sources(doc)
    groups=doc["research"]["studies"]
    cases={c["id"]:c for c in doc["research"]["readings"]}
    for g in groups:
        key=g["batch"]
        yield OUT/(key+".md"),render_group(key,g["findings"],locs,positions,checked,doc["research"]["arithmetic"],cases)
    yield OUT/"目录.md",render_index(groups)
    yield OUT.parent/"交接缺项复核.tsv",gap_report(locs)
    yield OUT.parent/"全文校读.md",index_cases(cases,locs)
    for code,name in TITLES.items():
        cs=[c for c in cases.values() if c["id"].startswith(code)]
        yield OUT.parent/"校读"/(name+".md"),rendering_cases(name,code,cs,locs,groups)
    if "global" in doc:
        from global_reports import pages
        yield from pages(doc,checked)

def reports(doc,checked,write=False):
    count=0
    # 先解析全套报告的定理出处，任何一题缺链接时都不更新旧报告。
    pages=list(report_set(doc,checked))
    for path,body in pages:
        if write:path.parent.mkdir(parents=True,exist_ok=True)
        if write and (not path.exists() or path.read_text(encoding="utf-8")!=body):
            path.write_text(body,encoding="utf-8")
        require(path.is_file() and path.read_text(encoding="utf-8")==body,f"报告未同步 {path.name}")
        count+=1
    print(f"已核对 {len(doc['research']['studies'])} 份批次报告、目录、交接复核、校读及全局交付，共 {count} 个文件。",flush=True)
