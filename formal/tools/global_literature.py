"""分项标识与现代文献对读。短引仅与本地存档核对，不向主表添加医学规则。"""
import json
import re
from collections import Counter,defaultdict
from outline import ROOT,FORMAL
from global_ledger import require
from witnesses import normalize,read_source,index

HERE=ROOT/"docs"/"建模复核"/"现代研究"
FILES={"SH":"伤寒论","WB":"温病条辨","JG":"金匮要略","LS":"灵枢与难经","SW":"素问","BC":"神农本草经"}
HEADER="分项 争点 状态 OpenAlex 题名 短引 能支持的范围 尚不能裁定".split()


def read(doc):
    citations=doc["global"]["citations"]
    rows=[]
    documents={}
    by=defaultdict(list)
    library=index(FORMAL/".lake"/"tmp")
    for code in FILES:
        lines=(HERE/(code+".tsv")).read_text(encoding="utf-8").splitlines()
        require(lines[0].split("\t")==HEADER and len(lines)>1,("文献字段缺失",code))
        for line_no,line in enumerate(lines[1:],2):
            keys,topic,status,number,title,q,scope,limit=line.split("\t")
            items=keys.split(",")
            require(topic and limit and scope and items and len(items)==len(set(items))
                    and set(items)<=set(citations),("分项定位",code,line_no))
            r=dict(table=code,line=line_no,items=items,topic=topic,status=status,scope=scope,limit=limit)
            if status=="摘要":
                require(re.fullmatch("W[0-9]+",number) and title and q and len(q)<=45,(code,line_no))
                url="https://api.openalex.org/works/"+number
                path=FORMAL/".lake"/"tmp"/"GlobalReadings"/(number+".json")
                require(path.is_file() and url in library,("文献无存档",number))
                original=json.loads(path.read_text(encoding="utf-8"))
                require(original["id"].split("/")[-1]==number and original["title"]==title
                        and original.get("abstract_inverted_index") and normalize(q) in read_source(path,url),
                        ("摘要或题名不符",number))
                reference=dict(title=title,year=original["publication_year"],url=original["id"],doi=original.get("doi"))
                require(type(reference["year"]) is int and documents.setdefault(number,reference)==reference,
                        ("文号不唯一",number))
                r.update(work=number,quote=q)
            else:
                require(status=="未得可核摘要" and not(number or title or q),("未获记录不应有短引",code,line_no))
            for k in items:by[k].append(len(rows))
            rows.append(r)
    return dict(works=documents,entries=rows,by_item=dict(by))


def summary(data):
    return dict(records=len(data["entries"]),papers=len(data["works"]),items=len(data["by_item"]),
                gaps=sum(r["status"]!="摘要" for r in data["entries"]))


def render(data):
    m=summary(data)
    out=["# 现代研究与原文分项对读","",
         "[研究结论](../../全局一致性研究结果.md) · [各书建模复核](../共同延拓.md) · [文献核验入口](../../../formal/tools/global_literature.py)","",
         f"核到 **{m['papers']} 篇摘要**，共 {m['records']} 条对读记录，回指 {m['items']} 个不同分项。"
         f"其中 {m['gaps']} 个问题未取得能直接回答它的摘要。题名、年份及短引按 OpenAlex 的记录复核，"
         "短引只忽略空白。未取得摘要不等于学界没有相关研究。","",
         "这些文献用来说明词义、诊察范围或竞争读法。读者可从下表回到原摘要和底本分项。"
         "不同读法在模型中的后果另由联合表检验。标题、词频和摘要不直接生成成员关系、等价替换或疗效判断。","",
         "六张制表符分隔表是可直接按分项号连接的补充书目。分项栏用英文逗号分列 ID，其他字段保留原文。"
         "未得可核摘要的行保留检索范围，未设文号。每次运行统一验收的报告检查都会复核这些表。","",
         "| 议题 | 表内记录 | 已核摘要 | 未得直接摘要 |","| --- | ---: | ---: | ---: |"]
    for code,name in FILES.items():
        rows=[x for x in data["entries"] if x["table"]==code]
        got=sum("work" in x for x in rows)
        out.append(f"| [{name}]({code}.tsv) | {len(rows)} | {got} | {len(rows)-got} |")
    for code,name in FILES.items():
        out.extend(["","## "+name,""])
        for r in data["entries"]:
            if r["table"]!=code:continue
            ref=f"[{code}.tsv 第 {r['line']} 行]({code}.tsv#L{r['line']})"
            out.extend(["### "+r["topic"],"",ref+"　"+"、".join("`"+i+"`" for i in r["items"]),""])
            if "work" in r:
                doc=data["works"][r["work"]]
                out.extend([f"[{doc['title']}]({doc['url']})（{doc['year']}）。摘要短引如下。","","> "+r["quote"],""])
            else:out.extend(["未得可核摘要。",""])
            out.extend([r["scope"]+" "+r["limit"],""])
    return "\n".join(out)
