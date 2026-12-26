"""按文献网址比对校读短引，只忽略空白。需要本机书页或摘要存档。"""
import argparse
from collections import Counter
from pathlib import Path
import json
import re
from outline import FORMAL,ROOT,BOOKS,TITLES
from semantics import load_cases,positions
from check_data import require


def index(folder):
    refs={}
    for path in sorted(folder.rglob("sources.tsv")):
        for text in path.read_text(encoding="utf-8").splitlines():
            if not text.strip():continue
            key,url=text.split("\t")
            f=path.parent/(key+".txt")
            if f.is_file():refs[url]=f
    for path in folder.rglob("downloads"):
        if not path.is_file():continue
        for row in path.read_text(encoding="utf-8").splitlines():
            if row.startswith("200 "):
                _,_,fn,url=row.split()
                f=(path.parent/fn).with_suffix(".txt")
                if f.is_file():refs[url]=f
    for f in folder.glob("*/W*.json"):
        if re.fullmatch(r"W[0-9]+",f.stem):
            refs["https://api.openalex.org/works/"+f.stem]=f
    return refs


def normalize(s):
    return re.sub(r"\s+","",s)


def read_source(path,url):
    raw=path.read_text(encoding="utf-8")
    if path.suffix==".json":
        data=json.loads(raw)
        require(url.endswith("/"+data["id"].split("/")[-1]),"摘要文号与链接不符 "+url)
        words=data["abstract_inverted_index"]
        raw="".join(w for _,w in sorted((i,w) for w,ix in words.items() for i in ix))
    return normalize(raw)


def match(cases,folder):
    refs=index(folder)
    by_book={title:[] for title in TITLES.values()}
    for (code,_),(_,text) in positions(BOOKS).items():
        by_book[TITLES[code]].append(normalize(text))
    cache={}
    bad=[]
    kinds=Counter()
    for item in cases:
        for s in item["sources"]:
            url=s["url"]
            q=normalize(s["quote"])
            kind=s["evidence"]
            if kind=="本文":
                book=s["book"].split("（")[0]
                ok=any(q in row for row in by_book.get(book,[]))
            elif url in refs:
                if url not in cache:cache[url]=read_source(refs[url],url)
                ok=q in cache[url]
                if "openalex.org/" in url:ok=ok and kind=="摘要"
            else:
                ok=False
            if ok:kinds[kind]+=1
            else:bad.append((item["id"],s["book"],q[:35],url if url not in refs else "原字不符"))
    require(not bad,f"缺少来源或引文不符 {len(bad)} 次，{bad[:20]}")
    print("已逐字回查书证",sum(kinds.values()),"次，外部网址",len(cache),"个。",dict(kinds))
    return kinds


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--library",type=Path,default=FORMAL/".lake"/"tmp",help="书页存档根目录")
    a=p.parse_args()
    match(load_cases(positions(BOOKS),BOOKS)[0].values(),a.library)
