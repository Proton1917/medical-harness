"""本草明载关系的有限形式概念分析。对象是药条中的主体与适用条件，属性是带角色的完整词项。
未入某外延只表示这份表未载。闭包中的关联不进入医学推论。"""
from collections import Counter
from itertools import combinations
from global_books.bc import require
from global_books.bc_regions import _key

_NS="MedicalHarness.Global.Books.BC.Limits."
_TYPES=("effect","indication")
_BOOK="神农本草经"


def _records(research,read,overrides,base):
    """分书序号只区分药条，同条同一主体的同一条件不依出现位置另开对象。"""
    for loc in research["locations"]:
        if loc["book"]!=_BOOK or not loc["clause"]:
            continue
        for item in loc["items"]:
            k=item["id"]
            f=overrides.get(k,{}).get("original",read(k)) if base else read(k)
            if f["predicate"] in _TYPES and f["mode"]=="陈述":
                a=f["args"]
                require(f["subject"][1]==a["bearer"] or a["scope"]=="clause",k)
                obj=(int(loc["clause"]),_key(f))
                yield k,obj,(f["predicate"],f["object"][1]),a


def _matrix(records):
    cells={}
    meanings={}
    for k,obj,attr,a in records:
        # 完整词项相同仍检查动作、对象、内部肯否及分项结构有无变义。
        signature=(a.get("action"),a.get("target"),a.get("result_positive"),
                   [(p["action"],p["target"]) for p in a.get("components",[])])
        require(meanings.setdefault(attr,signature)==signature,(k,attr))
        cells.setdefault(obj,{}).setdefault(attr,[]).append(k)
    attributes=sorted(meanings)
    code={term:j for j,term in enumerate(attributes)}
    rows=[sorted([[code[word],*ids] for word,ids in terms.items()]) for terms in cells.values()]
    return dict(attributes=[list(x) for x in attributes],articles=[x[0] for x in cells],rows=rows)


def _bits(mask):
    while mask:
        bit=mask & -mask
        yield bit.bit_length()-1
        mask-=bit


def _intersections(masks,full):
    # 从空族交开始。每增一行，已有交集原样保留，同时加入与该行的交。
    closed={full}
    for mask in masks:
        closed.update({old & mask for old in closed})
    return closed


def _rows(matrix):
    return [sum(1<<cell[0] for cell in row) for row in matrix["rows"]]


def _columns(matrix):
    columns=[0]*len(matrix["attributes"])
    for j,row in enumerate(matrix["rows"]):
        for k,*_ in row:
            columns[k]|=1<<j
    return columns


def _intersection(ids,sets,full):
    for i in ids:
        full &= sets[i]
    return full


def _analyse(matrix):
    rows=_rows(matrix)
    cols=_columns(matrix)
    full=(1<<len(rows))-1
    concepts=[]
    # 底元素（空外延）和无共同属性的顶元素单列，不参与候选证据。
    empty=[]
    for mask in sorted(_intersections(rows,(1<<len(cols))-1)):
        intent=list(_bits(mask))
        extent=list(_bits(_intersection(intent,cols,full)))
        if intent and extent:
            concepts.append([intent,extent])
        else:
            empty.append("intent" if not intent else "extent")
    require(set(matrix["articles"])==set(range(1,366)),"主药条序范围")
    # 每一对至少同见一次才计入方向候选。互相包含只计一对。
    pairs=Counter()
    seen=set()
    for row in rows:
        for x,y in combinations(_bits(row),2):
            if (x,y) in seen:
                continue
            seen.add((x,y))
            a,b=cols[x],cols[y]
            if a==b:
                pairs["equal"]+=1
            elif a&b in (a,b):
                pairs["proper"]+=1
            else:
                pairs["overlap"]+=1
    pairs["disjoint"]=len(cols)*(len(cols)-1)//2-len(seen)
    # 只统计不自反、单属性到单属性的方向。相等按两个方向，各自保留支持数。
    candidates=Counter()
    mixed=[]
    for x,y in sorted(seen):
        for a,b in ((x,y),(y,x)):
            if cols[a]&cols[b]!=cols[a]:
                continue
            if cols[a] & (cols[a]-1):
                candidates["multiple"]+=1
                if matrix["attributes"][a][0]!=matrix["attributes"][b][0]:
                    outside=full & ~(cols[a]|cols[b])
                    mixed.append(dict(left=a,right=b,both=list(_bits(cols[a])),
                                      rightOnly=list(_bits(cols[b]&~cols[a])),
                                      addLeftAt=next(_bits(outside),None)))
            else:
                candidates["single"]+=1
    totals=dict(entries=len(set(matrix["articles"])),objects=len(rows),attributes=len(cols),
                incidences=sum(len(row) for row in matrix["rows"]),
                citations=sum(len(cell)-1 for row in matrix["rows"] for cell in row),
                nonempty=len(concepts),multiple=sum(len(e)>1 for _,e in concepts),
                mixed=sum(len({matrix["attributes"][a][0] for a in intent})>1 for intent,_ in concepts))
    return dict(matrix=matrix,concepts=concepts,boundaries=empty,pairs=dict(pairs),totals=totals,
                directional=dict(candidates),crossRole=mixed)


def closure(table,terms):
    """同一对象上全部给定属性相交。无实例时不据空族交返回其他属性。"""
    m=table["matrix"]
    index={tuple(a):j for j,a in enumerate(m["attributes"])}
    seed=[index[tuple(t)] for t in terms]
    extent=[j for j,row in enumerate(m["rows"]) if set(seed)<={c[0] for c in row}]
    if not extent:
        return dict(extent=[],intent=[],supported=False)
    intent=sorted(set.intersection(*[{c[0] for c in m["rows"][j]} for j in extent]))
    return dict(extent=extent,intent=intent,supported=True)


def _comparisons(table):
    m=table["matrix"]
    effect=lambda x:("effect",x)
    indication=lambda x:("indication",x)
    whole,qi,center=effect("补中益气"),effect("益气"),effect("补中")
    pairs=[
        ([whole],[center,qi]),([center],[qi]),([effect("轻身")],[effect("耐老")]),
        ([effect("杀鱼")],[effect("杀虫")]),([effect("通利九窍")],[effect("通利血脉")]),
        ([effect("下血")],[indication("下血")]),([effect("利小便")],[indication("小便不利")]),
        ([effect("益气")],[effect("补虚")]),([effect("通神明")],[effect("轻身")])]
    result=[]
    for a,b in pairs:
        x,y=closure(table,a),closure(table,b)
        left,right=set(x["extent"]),set(y["extent"])
        require(left and right,(a,b))
        result.append(dict(terms=[[m["attributes"].index(list(t)) for t in ts] for ts in (a,b)],
                      leftOnly=sorted(left-right),rightOnly=sorted(right-left),both=sorted(left&right),
                      shared=closure(table,a+b)))
    return result


def _open(table):
    """在同一已知对象增加一个未载关系，其他所有格保留。不能把补值当作校读。"""
    matrix=table["matrix"]
    tokens=[["effect","通利九窍"],["effect","通利血脉"]]
    x,y=[matrix["attributes"].index(t) for t in tokens]
    rows=_rows(matrix)
    cols=_columns(matrix)
    target=next(j for j,row in enumerate(matrix["rows"])
                if any("BC001.3@10" in cell for cell in row))
    require(cols[x]==cols[y] and cols[x] and not rows[target]&((1<<x)|(1<<y)),"明载同外延")
    experiments=[]
    for extra in ([],[x],[y]):
        l=cols[x]|((1<<target) if x in extra else 0)
        r=cols[y]|((1<<target) if y in extra else 0)
        experiments.append(dict(add=extra,leftToRight=l&r==l,rightToLeft=l&r==r))
    return dict(attributes=[x,y],original=list(_bits(cols[x])),object=target,models=experiments,
                scope="菖蒲原有通九窍，不能直接替换成通利九窍。此处只在开放模型中分别补一项，未把假设写入药条。")


# 同一承接选择要同时改变全句。原表的决定尚不能取代缺少的证据。
def _slots(research,read,overrides,tables):
    items={i["id"]:i for loc in research["locations"] if loc["book"]==_BOOK for i in loc["items"]}
    groups={}
    for k,i in items.items():
        original=overrides.get(k,{}).get("original")
        if not original or original["predicate"]!="textual_reading":
            continue
        selected=read(k)
        domain=original["args"]["unresolved_slots"]
        loc=k.split("@")[0]
        group=loc if loc in ("BC001.13","BC001.17","BC216.2") else k
        groups.setdefault(group,[]).append(dict(item=k,slots=domain,role=selected["predicate"],
                                  selected=selected["object"][1],bearer=selected["args"]["bearer"],
                                  conditions=selected["when"],inContext=selected["predicate"] in _TYPES))
    result=[]
    for parts in groups.values():
        first=parts[0]
        record=dict(parts=parts)
        for p in parts:
            if not p["inContext"]:
                p["outsideReason"]="该项校读后是药性、颜色或制法，不当作主治或功效。"
                continue
            term=[p["role"],p["selected"]]
            for name in ("original","adopted"):
                table=tables[name]
                p[name]=closure(table,[term]) if term in table["matrix"]["attributes"] else {
                    "extent":[],"intent":[],"supported":False}
        if "shared_by" in first["slots"]:
            record["subjectTrials"]=[dict(bearer=b,effects=[p["selected"] for p in parts],
                                            requires=["久服"]) for b in first["slots"]["bearer"]]
        if first["item"]=="BC216.2@12":
            record["passage"]=["BC216.2@13","BC216.2@14"]
        result.append(record)
    return result


def generate(research,read,overrides):
    out={}
    spans={i["id"]:(l["key"],i["start"],i["end"]) for l in research["locations"]
           if l["book"]==_BOOK for i in l["items"]}
    for key,base in (("original",True),("adopted",False)):
        table=_analyse(_matrix(_records(research,read,overrides,base)))
        table["comparisons"]=_comparisons(table)
        table["open"]=_open(table)
        table["totals"]["spans"]=len({spans[k] for row in table["matrix"]["rows"]
                                       for cell in row for k in cell[1:]})
        out[key]=table
    out["unresolved"]=_slots(research,read,overrides,out)
    out["scope"]="只取主治与功效，保留完整词项、主药与附属、药用部位、制法、条件、例外和模态。未明载不据为否。交集、闭包和同外延只生成候选。"
    out["encoding"]="行与属性按零起序号回查。每格首数为属性号，后接全部分项号。每个闭包依次列共同属性号和对象号。"
    out["proofs"]=[_NS+x for x in ("extensive","monotone","idempotent","fixed_iff","no_empty_evidence",
                                  "same_extent","open_pair","overlap_only")]
    return out


def _dual(table):
    """从属性列反向枚举全部外延，不使用行交算法的中间结果。"""
    matrix=table["matrix"]
    rows=_rows(matrix)
    cols=_columns(matrix)
    allrows=(1<<len(rows))-1
    allcols=(1<<len(cols))-1
    # 逐一按定义回代，每个非空闭包均有可查见证。
    proved=set()
    for attrs,objects in table["concepts"]:
        require(objects and attrs and attrs==sorted(set(attrs)) and objects==sorted(set(objects)),"空或重项")
        ext=sum(1<<j for j in objects)
        intent=sum(1<<j for j in attrs)
        require(ext==_intersection(attrs,cols,allrows) and
                intent==_intersection(objects,rows,allcols),"闭包投影或外延不符")
        require(ext not in proved,"重复闭包")
        proved.add(ext)
    # 从全对象集往下逐列拓展，已见外延不再入队。
    seen={allrows}
    stack=[allrows]
    while stack:
        x=stack.pop()
        for y in cols:
            z=x&y
            if z not in seen:
                seen.add(z)
                stack.append(z)
    require(seen==proved|{0,allrows} and 0 not in proved and allrows not in proved,"外延全集缺失")
    require(sum(table["pairs"].values())==len(cols)*(len(cols)-1)//2,"属性对覆盖")
    single=multiple=0
    for x,c in enumerate(cols):
        implied=list(_bits(_intersection(_bits(c),rows,allcols)))
        require(c and x in implied,"属性无例")
        if c&(c-1):
            multiple+=len(implied)-1
        else:
            single+=len(implied)-1
    require(table["directional"]==dict(single=single,multiple=multiple),"方向数与单项闭包不符")
    for test in table["crossRole"]:
        a,b,w=(test[k] for k in ("left","right","addLeftAt"))
        require(test["rightOnly"] and cols[a]&cols[b]==cols[a] and
                not (cols[b] & (1<<w)) and (cols[a]|(1<<w)) & ~cols[b],"跨角色反例")
    test=table["open"]
    x,y=test["attributes"]
    w=test["object"]
    require([matrix["articles"][j] for j in test["original"]]==[129,361] and
            matrix["articles"][w]==1 and cols[x]==cols[y],"已见外延不等")
    for trial in test["models"]:
        model=rows.copy()
        model[w]|=sum(1<<i for i in trial["add"])
        require(all(old&new==old for old,new in zip(rows,model)),"修改已有记录")
        for a,b,way in [(x,y,"leftToRight"),(y,x,"rightToLeft")]:
            require(all(not (row & (1<<a)) or bool(row & (1<<b)) for row in model)==trial[way],
                    "开放模型方向")


def verify(research,read,overrides,data):
    require(data==generate(research,read,overrides),"明载外延与重建不符")
    for name in ("original","adopted"):
        table=data[name]
        _dual(table)
        rows=table["matrix"]["rows"]
        source={k:j for j,row in enumerate(rows) for cell in row for k in cell[1:]}
        require(len(source)==table["totals"]["citations"],"分项重复入表")
        for x,y in (("BC181.4@11","BC181.4@20"),("BC201.30@18","BC201.30@11"),
                    ("BC046.16@13","BC046.16@15")):
            require(source[x]!=source[y],"部位、状态或久服条件混用")
        for x,y in (("BC011.30@9","BC011.30@11"),("BC111.18@6","BC111.18@9")):
            require(source[x]==source[y],"同主体条件被误拆")
        for pair in table["comparisons"]:
            a,b=pair["terms"]
            def matches(seed):
                return {j for j,row in enumerate(rows) if set(seed)<={cell[0] for cell in row}}
            left,right=matches(a),matches(b)
            require(pair["leftOnly"]==sorted(left-right) and pair["rightOnly"]==sorted(right-left)
                    and pair["both"]==sorted(left&right),"属性差集或交集")
            if not left&right:
                require(not pair["shared"]["supported"] and not pair["shared"]["intent"],"空交集外推")
    parts=[p for g in data["unresolved"] for p in g["parts"]]
    require(len(parts)==19 and sum(p["inContext"] for p in parts)==16,"原读未定范围")
    original_ids={k for row in data["original"]["matrix"]["rows"] for cell in row for k in cell[1:]}
    for p in parts:
        require(p["slots"] and p["item"] not in original_ids,"底本未定误启用")
        if p["inContext"]:
            require(p["adopted"]["supported"] and any(
                p["item"] in cell[1:] for j in p["adopted"]["extent"]
                for cell in data["adopted"]["matrix"]["rows"][j]),"校读分项落空")
