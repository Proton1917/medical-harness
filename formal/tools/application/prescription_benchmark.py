"""TCMEval-PA v3 外部题集的有限审查。只读题面后分组，再独立读参照。

Zhu, Yan (2025). TCMEval-PA. figshare. Dataset.
https://doi.org/10.6084/m9.figshare.29651261.v3  CC BY 4.0
https://creativecommons.org/licenses/by/4.0/
摘取局部药名与任务类型，并派生分组和计分字段。不使用解析。
"""
import argparse
import csv
import json
import re
import sys
from collections import Counter
from itertools import combinations
from pathlib import Path
from xml.etree import ElementTree as ET
from zipfile import ZipFile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from application.materia import Materia, require, screening

DATA = Path(__file__).resolve().parents[2] / "application"
INPUT = DATA / "pa_input.tsv"
REFERENCE = DATA / "pa_reference.tsv"
PREFIXES = ("生", "熟", "制", "炙", "蜜炙", "炒", "焦", "炮", "煨", "酒", "醋", "盐", "麸炒")
PAIR, DUP = "不宜同用", "重复药位"
LEVELS = ("原名", "收录异制", "放宽异制")
SOURCE = "Zhu, Yan (2025). TCMEval-PA. figshare. https://doi.org/10.6084/m9.figshare.29651261.v3"
CREDIT = "# " + SOURCE + " CC BY 4.0 https://creativecommons.org/licenses/by/4.0/ 局部摘录与派生字段"


def read_table(path):
    with path.open(encoding="utf-8") as f:
        require(f.readline().rstrip() == CREDIT, "发布信息")
        return list(csv.DictReader(f, delimiter="\t"))


def worksheet(path, columns):
    """分别取题面和参照。按单元格选列，不读取解析字段。"""
    with ZipFile(path) as xlsx:
        sheet = ET.fromstring(xlsx.read("xl/worksheets/sheet1.xml"))
        xml = xlsx.read("xl/sharedStrings.xml")
    rows = []
    for row in sheet.findall(".//{*}row"):
        cells = {c.get("r")[0]: c for c in row.findall("{*}c") if c.get("r")[0] in columns}
        require(set(cells) == set(columns), row.get("r"))
        rows.append([cells[k] for k in columns])
    ids = {int(c.findtext("{*}v")) for row in rows for c in row if c.get("t") == "s"}
    strings = {i: "".join(t.itertext()) for i,t in enumerate(ET.fromstring(xml)) if i in ids}
    return [[strings[int(c.findtext("{*}v"))] if c.get("t") == "s" else c.findtext("{*}v")
             for c in row] for row in rows]


def question_type(text):
    if "西药" in text and ("不宜与" in text or "不能与" in text):
        return "中西不宜合用"
    if "不宜与" in text and ("同用" in text or "合用" in text):
        return PAIR
    if "十八反" in text:
        return "反向问法" if "不属于" in text or "错误" in text else "列举相反"
    if "十九畏" in text:
        return "另问十九畏"
    if "重复用药" in text and "哪种情况" in text:
        return DUP
    if "重复" in text:
        return "重复管理或概念"
    if re.search("配伍|相反|相畏|相杀|相恶",text):
        return "配伍概念或其他"
    return "其他任务"


def direct(task):
    return task in (PAIR,"中西不宜合用","列举相反",DUP)


def extract(path):
    """按原表的实际句式编码。短引与题型须经原文核对，未截出的词不承担推断。"""
    rows = worksheet(path,"ABC")
    require(rows[0] == ["ID", "Question", "Candidate Answers"], rows[0])
    result = []
    for number, q, choices in rows[1:]:
        parts = re.split(r"(?m)^([A-Z])\.", choices)
        require(not parts[0] and len(parts)>1, number)
        options = {key: text.strip() for key,text in zip(parts[1::2], parts[2::2])}
        labels = "".join(options)
        require(labels in ("ABCDE", "ABCD") and len(labels)*2+1==len(parts), number)
        task = question_type(q)
        columns = {"题干":q, **options}
        # 全题宽筛，不能跨选项合成。即使异制词中含原名也保存完整命中词。
        hits = [f"{col}={term}" for col, text in columns.items()
                for term in re.findall(r"炙甘草|生甘草|甘草节|甘草|生甘遂|红大戟|大戟|甘遂|芫花|海藻",text)]
        # 抽取问法中的任务词及涉及的最小短句。异制项保留跨制剂、跨次的反例。
        cue = ""
        if task == PAIR:
            cue = re.search(r"[^，、]{0,4}不宜与.{0,5}",q)[0]
        elif task in ("列举相反","反向问法","另问十九畏"):
            cue = re.search(r"十八反|十九畏",q)[0]
        elif task == DUP:
            cue = "重复用药"
            for col, text in options.items():
                if "同一处方" in text:
                    hits.append(f"{col}={text.split('同一处方')[-1]}")
        # 单选须有“单选”或“哪一”这样的显式数量证据。题后答案长度不能补作提示。
        one = "是" if re.search(r"单选|哪一(项|种|个|味)",q) else "未明"
        result.append(dict(题号=number, 选项=labels, 任务=task, 明示单选=one, 题干线索=cue,
                           药名短引="|".join(hits)))
    return result


def vocabulary():
    m = Materia()
    return set(m.keys_by_name) | {name for _,slots in m.forms for (name,role),_,_ in slots
                                 if role == "member"}


def duplicates(terms, names, level):
    """同一处方中两个位置。按连续基名回查，不用部分字相同认药。"""
    def roots(x):
        return {x} | {x[len(p):] for p in PREFIXES if x.startswith(p) and len(x)>len(p)}
    for a,b in combinations(terms,2):
        if a == b and a in names:
            return True
        if level and a != b:
            for stem in roots(a) & roots(b):
                if level == 2 or {a,b,stem} <= names:
                    return True
    return False


def evaluate(row, names, level):
    task = row["任务"]
    locations = {"题干": [], **{l: [] for l in row["选项"]}}
    for hit in filter(None, row["药名短引"].split("|")):
        col, term = hit.split("=",1)
        locations[col].append(term)
    prompt = locations.pop("题干")
    grouped, flagged, excluded = [], [], []
    for label, terms in locations.items():
        if task == DUP:
            for text in terms:
                if "注射液" in text or "分早晚" in text:
                    excluded.append(label)
                    continue
                pair = re.fullmatch(r"既开(.+?)又开(.+)",text) or re.fullmatch(r"(.+?)与(.+?)并用",text)
                require(pair is not None, text)
                a,b = pair.groups()
                if duplicates([a,b],names,2):
                    grouped.append(label)
                if duplicates([a,b],names,level):
                    flagged.append(label)
        else:
            combined = prompt+terms if task == PAIR else terms
            alerts = screening(combined)
            if alerts:
                grouped.append(label)
            if task in (PAIR, "列举相反") and any(level>0 or hit["left"]=="甘草" for hit in alerts):
                flagged.append(label)
    pred = "".join(flagged)
    definite = pred if (row["明示单选"] == "是" and len(pred)==1) or pred==row["选项"] else ""
    if not direct(task):
        reason = "非所问关系"
    elif not pred:
        reason = "未覆该药目或关系"
    elif not definite:
        reason = "余项缺少明否，未明单选"
    else:
        reason = "条件作答"
    # 在试认提示皆真、其余标号尚未定的读法下，枚举全体非空答案。
    possible = [subset for size in range(1,len(row["选项"])+1)
                for subset in combinations(row["选项"],size)
                if set(pred)<=set(subset) and (row["明示单选"]!="是" or size==1)]
    require((len(possible)==1) == bool(definite), "唯一性与作答不符")
    return dict(同组线索="".join(grouped), 非同组="".join(excluded), 提示=pred, 有据=definite,
                判读=reason, 相容集合数=len(possible))


def predict(rows,names):
    for row in rows:
        for i, level in enumerate(LEVELS):
            out = evaluate(row,names,i)
            row[level+"提示"] = out["提示"]
            row[level+"有据"] = out["有据"]
    return rows


def reference(path, blinded):
    """仅直接任务留参照标号。其余题只保留题型、类别和规则号。"""
    gold = worksheet(path,"ADFG")
    require(gold[0] == ["ID","Answer","Category","Rule_ID"] and len(gold)==329, "参照表")
    result = []
    for row,(n,answer,category,code) in zip(blinded,gold[1:]):
        require(row["题号"]==n and answer and set(answer)<=set(row["选项"])
                and len(answer)==len(set(answer)), n)
        result.append(dict(题号=n, 规则=code, 类别=category, 题型="单选" if len(answer)==1 else "多选",
                           直接任务参照="".join(sorted(answer)) if direct(row["任务"]) else ""))
    return result


def summarize(rows, level, kind):
    submitted = [r for r in rows if r[level+kind]]
    right = sum(r[level+kind]==r["直接任务参照"] for r in submitted)
    size = len(rows)
    return dict(总数=size, 提示=sum(bool(r[level+"提示"]) for r in rows),
                作答=len(submitted), 拒答=size-len(submitted), 全对=right,
                作答中全对比例=right/len(submitted) if submitted else None,
                全题全对比例=right/size if size else None)


def score(rows, level):
    focused = [r for r in rows if direct(r["任务"])]
    hits = missed = false = ceiling = 0
    for r in focused:
        prediction = set(r[level+"提示"])
        expected = set(r["直接任务参照"])
        require(expected and expected<=set(r["选项"]), r["题号"])
        hits += len(prediction & expected)
        missed += len(expected - prediction)
        false += len(prediction - expected)
        ceiling += expected <= prediction
    groups = {}
    for axis in ("题型","类别","规则","任务"):
        groups[axis] = {key:summarize([r for r in rows if r[axis]==key],level,"提示")
                        for key in sorted({r[axis] for r in rows})}
    return dict(有据整题=summarize(rows,level,"有据"),
                提示作全答=summarize(rows,level,"提示"),
                直接任务=summarize(focused,level,"提示"),
                直接任务标号=dict(备选总数=sum(len(r["选项"]) for r in focused), 参照数=hits+missed,
                                  交集=hits, 漏选=missed, 多选出=false, 提示子集全对上界=ceiling),
                提示作答分组=groups)


def run(path=None):
    inputs = read_table(INPUT)
    ids = [str(i) for i in range(1,329)]
    require([r["题号"] for r in inputs]==ids, "题号")
    names = vocabulary()
    traces = {}
    for row in inputs:
        trace = [evaluate(row,names,i) for i in range(len(LEVELS))]
        traces[row["题号"]] = trace
        for i,level in enumerate(LEVELS):
            t = trace[i]
            require(t["提示"]==row[level+"提示"] and t["有据"]==row[level+"有据"],
                    ("题面回代",row["题号"],level))
            require(set(t["有据"]) <= set(t["提示"]) <= set(row["选项"]), row["题号"])
            if i:
                require(set(trace[i-1]["提示"]) <= set(t["提示"]), row["题号"])
    if path:
        rebuilt = predict(extract(path),names)
        require(rebuilt == inputs, "题面摘录、选项或提示与原表不合")
    gold = read_table(REFERENCE)
    require([r["题号"] for r in gold]==ids, "参照题号")
    if path:
        require(reference(path,rebuilt)==gold, "参照与原表不合")
    for i,g in zip(inputs,gold):
        require((set(i) & set(g))=={"题号"} and bool(g["直接任务参照"])==direct(i["任务"]),
                "参照分离")
        require(g["类别"]=={"C":"基础概念","N":"处方规范性","A":"处方适宜性"}[g["规则"][0]],g["题号"])
    rows = [dict(i,**g) for i,g in zip(inputs,gold)]
    require(Counter(r["选项"] for r in rows)=={"ABCDE":312,"ABCD":16}, "选项数")
    require(Counter(r["题型"] for r in rows)=={"单选":297,"多选":31}, "题型")
    expected = {"C-001":6}
    expected.update({f"{p}-{i:03}":n for p,table in (("A",(35,4,87,9,20,9,64,4,4)),
                     ("N",(11,10,36,1,5,6,14,1,2))) for i,n in enumerate(table,1)})
    require(Counter(r["规则"] for r in rows)==expected, "论文表3分母")
    scores = {k:score(rows,k) for k in LEVELS}
    for i,k in enumerate(LEVELS):
        data = scores[k]
        a = data["提示作全答"]
        require(data["有据整题"]["作答"]==0 and data["直接任务"]["总数"]==23
                and a["作答"]==(2,2,3)[i] and a["全对"]==(1,1,2)[i],k)
        counts = data["直接任务标号"]
        require(counts["参照数"]==25 and counts["交集"]==a["作答"] and
                counts["多选出"]==0 and counts["提示子集全对上界"]==a["全对"], k)
    require(sum(bool(r["药名短引"]) for r in rows)==23 and
            sum(bool(r["药名短引"]) and direct(r["任务"]) for r in rows)==10 and
            sum(bool(t[0]["同组线索"]) for t in traces.values())==6, "线索与直接任务")
    stats = dict(来源=SOURCE, 题面药名线索=sum(bool(r["药名短引"]) for r in rows),
                 同组关系题=[int(n) for n,t in traces.items() if t[0]["同组线索"]],
                 直接任务=[int(r["题号"]) for r in rows if direct(r["任务"])],
                 分层=scores)
    return stats, rows, traces


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check",action="store_true",help="核对本地题面、固定判读、分母和评分")
    parser.add_argument("--verify-source",type=Path,help="另从 TCMEval-PA v3 原 xlsx 重建题面与参照")
    parser.add_argument("--item",type=int,choices=range(1,329),metavar="1..328")
    parser.add_argument("--level",choices=LEVELS)
    args = parser.parse_args()
    stats,rows,traces = run(args.verify_source)
    if args.item:
        row = rows[args.item-1]
        split = dict(zip(LEVELS,traces[str(args.item)]))
        if direct(row["任务"]):
            for result in split.values():
                y, p = set(row["直接任务参照"]), set(result["提示"])
                result["提示作全答"] = "拒答" if not p else "全对" if y==p else "未全对"
                result["漏选"] = sorted(y-p)
                result["多选出"] = sorted(p-y)
        result = dict(题=row, 分层=split)
    elif args.level:
        result = stats["分层"][args.level]
    else:
        result = stats
        if args.check:
            for d in result["分层"].values():
                d.pop("提示作答分组")
    print(json.dumps(result,ensure_ascii=False,indent=2))


if __name__=="__main__":
    main()
