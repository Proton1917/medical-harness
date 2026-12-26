"""复核原文逐项标注、校读材料和可计算结果。只依赖标准库和本地底本。"""
import argparse
from collections import Counter, defaultdict
from pathlib import Path
import re
import unicodedata
from urllib.parse import urlparse

from outline import BOOKS, TITLES, INDEX, ROOT, FORMAL
from check_data import HEADINGS, require

ITEMS = FORMAL / "semantics"
READINGS = FORMAL / "readings"
LAYERS = set("正文 序跋 注文 引文 校语 方文 目录 图表".split())
MODES = set("陈述 否定 宜 禁 可 推测 设例 设问 语境 待考 异文".split())
ASSERTIVE = ["陈述", "否定", "宜", "禁", "可"]
PASSIVE = MODES - set(ASSERTIVE)
SOURCES = set("传本 注释 校记 研究 摘要 本文".split())
DETAILS = ("layer", "speaker", "subject", "relation", "object", "mode")
REFERENCE = ("book", "section", "quote", "url", "evidence")
CASE = ("id", "keys", "anchor", "issue", "decision", "preferred", "other", "rationale")

def positions(books):
    """逐行对照定位表。范围键采用分书和行号，不能单用条号。"""
    out = {}
    files = {f: [""] + (ROOT / "corpus" / (f + ".txt")).read_text(encoding="utf-8").splitlines()
             for f in {BOOKS[c] for c in books}}
    for record in INDEX.read_text(encoding="utf-8").splitlines():
        key, batch, n, chapter, clause, role, anchor = record.split("\t")
        code = batch[:2]
        if code in books and role not in HEADINGS:
            out[code, int(n)] = (key, files[BOOKS[code]][int(n)])
    return out

def tags(field):
    if not field: return []
    return [v.strip() for v in field.split("&")]

def token(c):
    return c.isalnum() or unicodedata.category(c) in ("So", "Mn", "Mc")

def at(path, n):
    return f"{path.name} 第 {n} 行"

def columns(path):
    for i, text in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        cells = text.split("\t")
        yield i, cells

def load_items(source, codes, first, last):
    grouped = defaultdict(list)
    for path in sorted(ITEMS.glob("*.tsv")):
        code = path.stem[:2]
        require(code in BOOKS, f"分书代码错误 {path.name}")
        if code not in codes: continue
        prev = (0, 0)
        for i, cells in columns(path):
            if cells[0].isdigit() and not first <= int(cells[0]) <= last: continue
            ref = at(path, i)
            require(len(cells)==13 and all(c.isdigit() for c in cells[:3]), ref+" 需要 13 栏和三个数字")
            line, start, end = map(int, cells[:3])
            require((line, start)>=prev, ref+f" 行或起点逆序，上项 {prev}")
            prev = line, start
            require((code,line) in source,ref+f" 第 {line} 行不在正文范围")
            key, text = source[code,line]
            require(0 <= start < end <= len(text) and text[start:end].strip(),ref+f" {key} 引文越界或为空")
            require(all(c.strip()==c for c in cells) and all(cells[3:9]),ref+" 栏位有首尾空白或缺少判断成分")
            require(cells[3] in LAYERS and cells[8] in MODES,ref+f" 未知层次或语气 {cells[3]} {cells[8]}")
            if cells[8] in {"待考","异文","语境"}:
                require(cells[12],ref+" 须说明作用或读法")
            cond, exc = tags(cells[9]), tags(cells[10])
            require(all(cond+exc) and len(set(cond+exc))==len(cond+exc), ref+f" 空条件、重复或相反限定 {cond} {exc}")
            require(not any(c in ("-", "?", "？", "…", "待补") for c in cells[3:]),ref+" 不应用占位符")
            row = dict(zip(DETAILS,cells[3:9]))
            row.update(start=start, end=end, quote=text[start:end], conditions=cond,
                       exceptions=exc, time=cells[11], note=cells[12])
            require(row not in grouped[key],ref+" 同一出处重复了相同的判断")
            grouped[key].append(row)
    for rows in grouped.values():
        rows.sort(key=lambda r:r["start"])
    return grouped

def check_coverage(source, items):
    missed = []
    for (code,n),(key,text) in source.items():
        covered=bytearray(len(text))
        for r in items.get(key,[]):
            a,b=r["start"],r["end"]
            covered[a:b]=b'1'*(b-a)
        gap=[i for i,c in enumerate(text) if not covered[i] and token(c)]
        if not items.get(key) or gap:
            missed.append(f"{code}:{n} {key} "+("无记录" if not items.get(key) else
                          f"缺 {gap[0]} 起的 {''.join(text[i] for i in gap)[:36]}"))
    require(not missed, f"尚缺 {len(missed)} 行\n"+"\n".join(missed[:35]))

def load_cases(source, codes):
    cases = {}
    links = defaultdict(list)
    for path in sorted(READINGS.glob("*.tsv")):
        code = path.stem[:2]
        require(code in BOOKS, f"校读文件缺少分书代码 {path.name}")
        if code not in codes: continue
        for i,cells in columns(path):
            ref = at(path,i)
            require(len(cells)==13 and all(cells[:5]+cells[6:]) and
                    all(c==c.strip() for c in cells),ref+" 校读栏位不齐或有首尾空白")
            cid, numbers, anchor, issue, decision, preferred, other, why = cells[:8]
            require(cid.startswith(code) and re.fullmatch("[a-zA-Z0-9_.]+",cid),ref+" 书证标识与分书不符")
            locs = [(code,int(n)) for n in numbers.split(",")]
            require(all(v in source for v in locs) and len(locs)==len(set(locs)), ref+" 校读行号不符")
            require(anchor in source[locs[0]][1],ref+" 题引不符 "+anchor)
            require(decision in ("采用","未决") and (decision=="采用")==bool(preferred),ref+" 裁决与采用读法不相符")
            require(cells[12] in SOURCES and urlparse(cells[11]).scheme in {"http","https"} and
                    urlparse(cells[11]).netloc,ref+" 出处类别或链接不符")
            keys = [source[v][0] for v in locs]
            meta=dict(zip(CASE,[cid,keys,anchor,issue,decision,preferred,other,why]))
            if cid not in cases:
                cases[cid]=dict(meta,sources=[])
                for key in keys:links[key].append(cid)
            require(all(v==cases[cid][k] for k,v in meta.items()),ref+" 同一问题的裁决冲突 "+cid)
            witness=dict(zip(REFERENCE,cells[8:]))
            require(witness not in cases[cid]["sources"],ref+" 重复书证 "+cid)
            cases[cid]["sources"].append(witness)
    for c in cases.values():
        require(any(w["evidence"]!="本文" for w in c["sources"]),c["id"]+" 需要外部校勘依据")
    return cases, links

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--book",choices=list(BOOKS), help="只检查一个分书")
    parser.add_argument("--first",type=int, default=1)
    parser.add_argument("--last",type=int, default=10**7)
    parser.add_argument("--readings",action="store_true",help="同时验证本书校读与待考记录")
    parser.add_argument("--cases-only",action="store_true",help="只验证校读清单")
    args=parser.parse_args()
    codes=[args.book] if args.book else list(BOOKS)
    full=positions(codes)
    source={v:t for v,t in full.items() if args.first<=v[1]<=args.last}
    require(source,"没有符合所选区间的正文")
    if not args.cases_only:
        items=load_items(source,codes,args.first,args.last)
        check_coverage(source,items)
        print("原文分项回查通过",len(items),"行",sum(map(len,items.values())),"项",
              dict(Counter(r["mode"] for rs in items.values() for r in rs)))
    if args.readings or args.cases_only:
        cases,links=load_cases(full,codes)
        if not args.cases_only:
            missing=[k for k,rs in items.items() if any(r["mode"]=="待考" for r in rs) and
                     not any(cases[c]["decision"]=="未决" for c in links[k])]
            require(not missing,f"待考项缺未决记录 {missing[:20]}")
        print("文字校读",dict(Counter(c["decision"] for c in cases.values())))

if __name__=="__main__":
    main()
