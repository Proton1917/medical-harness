"""从已审定的分批边界和篇题生成 Lean 读取的定位表。无参数只检查。"""
import argparse
from pathlib import Path
import re

FORMAL = Path(__file__).resolve().parent.parent
ROOT = FORMAL.parent
PLANS = ROOT / "docs" / "证明批次"
INDEX = FORMAL / "outline.tsv"
BOOKS = {"SW":"黄帝内经", "LS":"黄帝内经", "NJ":"难经", "SH":"伤寒杂病论",
         "JG":"伤寒杂病论", "WB":"温病条辨", "BC":"神农本草经"}
TITLES = dict(zip(BOOKS, ("素问","灵枢","难经","伤寒论","金匮要略","温病条辨","神农本草经")))
LENGTHS = dict(zip(BOOKS, (1944,566,357,1055,1358,1458,766)))
DIGITS = "〇一二三四五六七八九"
NUM = "[〇一二三四五六七八九十]+"
BOUNDARY = re.compile(r"^\| \*\*([A-Z0-9]+)\*\* \| \[([^]]+)\]\(\.\./\.\./corpus/([^)]+?)\.txt#L(\d+)-L(\d+)\)")
# 短题与紧接的正文分开。卷四至六按论题而非行首序号定位。
WB_HEADS = {1,3,7,24,84,207,265,294,332,355,382,440,597,627,714,954,
            969,1125,1158,1224,1335,1344,1420,1497}
PREFACES = {"SW": {1,3,5,12,2088}, "LS":{2139}, "SH":{1,3,5,14},
            "JG":{1493,1495}, "BC":{1,3,19,26,33,40,402,764}, "NJ":{1}}

def number(t):
    if "十" in t:
        tens, ones = t.split("十")
        return 10*(DIGITS.index(tens) if tens else 1) + (DIGITS.index(ones) if ones else 0)
    return int("".join(str(DIGITS.index(c)) for c in t))

def plans():
    for file in dict.fromkeys(BOOKS.values()):
        for line in (PLANS / (file+".md")).read_text(encoding="utf-8").splitlines():
            m = BOUNDARY.match(line)
            if m:
                k, label, title, begin, end = m.groups()
                if title != file or BOOKS[k[:2]] != file:
                    raise ValueError(line)
                yield k, label, file, int(begin), int(end)

def is_heading(code, n, text):
    if n in PREFACES.get(code, ()):
        return True
    if code == "WB":
        return n in WB_HEADS or (n>=1344 and len(text)<=21 and not any(c in text for c in "。（　，"))
    if code == "NJ":
        return re.fullmatch(NUM+"難", text)
    if code in {"SW","LS","JG","SH"}:
        return n == 151 and code=="SH" or re.fullmatch(".{0,30}第"+NUM, text)
    return False

def classify(c,n,t,current):
    if is_heading(c,n,t):
        return n, (str(number(t[:-1])) if c=="NJ" and n>1 else "-"), "篇题"
    chapter, clause = current
    if c == "BC":
        m = re.match("^("+NUM+")　",t)
        if m and n>=42:
            return chapter, str(number(m[1])), "药名"
        return chapter,clause,("药文" if n>=42 else "目录" if n>=19 else "总论")
    if c == "WB" and 24<=n<1344:
        if 413<=n<=426:
            return chapter, clause, "方下分项"
        m = re.match("^("+NUM+")、",t)
        if m:
            return chapter,str(number(m[1])),"条文"
    if c in ("SH","JG"):
        if t=="〔附方〕":
            return chapter,"-","附方题"
        m=re.match(r"^〔(\d+(?:\.\d+)?)〕",t)
        if m:
            return chapter,m[1],"条文"
    if c=="LS" and re.fullmatch("第"+NUM+"章",t):
        return chapter,clause,"章题"
    if c=="LS" and n in (2829,2830,2831,2833,2834,2835):
        return chapter,clause,"图表"
    if c=="NJ" and re.match(NUM+"難曰",t):
        return chapter,clause,"问"
    return chapter,clause,"原段"

def make():
    files={b:[""]+(ROOT/"corpus"/(b+".txt")).read_text(encoding="utf-8").splitlines()
           for b in set(BOOKS.values())}
    state,counts,seen,output={},dict.fromkeys(BOOKS,0),set(),[]
    for k,_,book,a,b in plans():
        c=k[:2]
        lines=files[book]
        ordinal=0
        for n in range(a,b+1):
            t=lines[n]
            if not t.strip():
                continue
            if (book,n) in seen:
                raise ValueError(f"底本位置重复 {book} {n}")
            seen.add((book,n))
            chapter,clause,role=classify(c,n,t,state.get(c,(0,"-")))
            if not chapter:
                raise ValueError(f"缺篇题 {k} {n}")
            state[c]=chapter,clause
            counts[c]+=1
            ordinal+=1
            anchor=t if role in ("药名","篇题") else t[:12]
            output.append("\t".join((f"{k}.{ordinal}",k,str(n),str(chapter),clause,role,anchor)))
    expected={(book,n) for book,lines in files.items() for n,t in enumerate(lines) if t.strip()}
    if counts!=LENGTHS or seen!=expected:
        raise ValueError(f"原文覆盖变化 {counts}, 缺项 {sorted(expected-seen)[:5]}")
    return "\n".join(output)+"\n"

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write",action="store_true")
    args=parser.parse_args()
    content=make()
    if args.write:
        INDEX.write_text(content, encoding="utf-8")
    if INDEX.read_text(encoding="utf-8") != content:
        raise SystemExit("原文定位表已变化，先核读差异再决定是否重建。")
    print(f"底本定位核对通过，共 {len(content.splitlines())} 个非空行。")
