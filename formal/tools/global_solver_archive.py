"""分段保存已核验的整数表。所有原编号、符号、列序和行序不变，下标从零起。

每页首行是完整原行。后续行的整数列仍原样保存，向量列用下列四种形式。
* 整数 j 指本页第 j 行的同列，j 严格小于当前页内行号。
* [p,s,...] 从前一行同列取前 p 项、后 s 项，中间使用其余明列整数。
* [-1,i,v,...] 保留前一行的长度，只把位置 i 改成 v，位置递增。
* [-2,n,b,i,v,...] 从 b 起连续 n 个整数，只把位置 i 改成 v。

pack 和 open_table 处理单配置的 conflicts 或 provenance，后者按页读回。
pack_global 和 open_global 对统一导出的 global 字段工作，未归档表仍可读。
对原表执行 verify_roundtrip 后，原有 Python 核验及 Lean 回放照常运行。
"""
from collections.abc import Sequence

FORMAT = "integer-pages-v1"
RAW = ("facts","laws")
GROUP = ("switches","laws","witnesses")
INPUTS = ("proof","witnesses")
SUPPORT = ("support",)
MODEL = ("added",)
PARTS = ("components",)


def _check(ok, reason):
    if not ok:
        raise ValueError("整数页归档错误　"+reason)


def _index(i,n):
    if type(i) is not int or not 0<=i<n:
        raise IndexError(f"下标 {i!r} 不在 [0,{n}) 内")
    return i


def _integers(xs):
    _check(type(xs) is list and all(type(v) is int for v in xs),"向量含非整数或不是列表")


def _patch(prev,xs,runs):
    n=len(xs)
    m=len(prev)
    left=0
    while left<m and left<n and xs[left]==prev[left]:left+=1
    right=0
    while left+right<m and left+right<n and xs[-1-right]==prev[-1-right]:right+=1
    end=n-right
    code=[left,right,*xs[left:end]]
    if n==m and end-left>1:
        sparse=[-1]
        for i in range(left,end):
            if prev[i]!=xs[i]:
                sparse.extend((i,xs[i]))
                if len(sparse)>=len(code):break
        if len(sparse)<len(code):code=sparse
    if runs and n:
        run=[-2,n,xs[0]]
        for i,x in enumerate(xs):
            if x!=xs[0]+i:
                run.extend((i,x))
                if len(run)>=len(code):break
        if len(run)<len(code):code=run
    return code


def _restore(before,code,rows,col,max_run):
    if type(code) is int:
        return rows[_index(code,len(rows))][col]
    _integers(code)
    _check(len(code)>=2,"补入段过短")
    op=code[0]
    if op>=0:
        suffix=code[1]
        _check(suffix>=0 and op+suffix<=len(before),"前后缀越界或相交")
        return before[:op]+code[2:]+before[len(before)-suffix:]
    if op==-1:
        out=before.copy()
        start=1
    else:
        _check(op==-2 and len(code)>=3 and 0<code[1]<=max_run,"连续段长度或操作码")
        out=list(range(code[2],code[2]+code[1]))
        start=3
    _check((len(code)-start)%2==0,"替换项缺值")
    last=-1
    for i in range(start,len(code),2):
        pos=code[i]
        _check(last<pos<len(out),"替换位置重复、无序或越界")
        out[pos]=code[i+1]
        last=pos
    return out


def _encode(values,columns,size):
    _check(type(size) is int and size>0,"页长必须为正整数")
    pages=[]
    count=0
    for value in values:
        row=[value] if len(columns)==1 else value
        _check(type(row) is list and len(row)==len(columns),"原行列数错误")
        pos=count%size
        if not pos:
            page=[]
            pages.append(page)
            seen=[{} for _ in columns]
        encoded=[]
        for col,(key,xs) in enumerate(zip(columns,row)):
            if key=="proof":
                _check(type(xs) is int and xs>=0,"反证编号错误")
                encoded.append(xs)
                continue
            _integers(xs)
            first=seen[col].setdefault(tuple(xs),pos)
            if not pos:encoded.append(xs.copy())
            elif first<pos:encoded.append(first)
            else:encoded.append(_patch(prev[col],xs,columns==INPUTS))
        page.append(encoded[0] if len(columns)==1 else encoded)
        prev=row
        count+=1
    return dict(format=FORMAT,columns=list(columns),length=count,page_size=size,pages=pages)


class Rows(Sequence):
    """迭代只保持当前页。对反复跳读的固定边界及补入表，另留实际访问行。"""
    def __init__(self,data,columns,max_run=0):
        _check(type(data) is dict and set(data)=={"format","columns","length","page_size","pages"}
               and data["format"]==FORMAT and data["columns"]==list(columns),"整数页格式或列名不符")
        self.length=data["length"]
        self.size=data["page_size"]
        self.pages=data["pages"]
        self.columns=columns
        self.max_run=max_run
        self.indexed={} if columns in (RAW,INPUTS,MODEL,PARTS) else None
        _check(type(self.length) is int and type(self.size) is int and self.length>=0 and self.size>0
               and type(self.pages) is list and len(self.pages)==(self.length+self.size-1)//self.size,
               "行数与页数不符")
        self.cached=None
        self.rows=None

    def __len__(self):
        return self.length

    def _read(self,page):
        if self.cached==page:return self.rows
        chunk=self.pages[page]
        _check(type(chunk) is list and len(chunk)==min(self.size,self.length-page*self.size),
               "缺行或多行")
        rows=[]
        for line in chunk:
            parts=[line] if len(self.columns)==1 else line
            _check(type(parts) is list and len(parts)==len(self.columns),"行列数错误")
            row=[]
            for col,(key,code) in enumerate(zip(self.columns,parts)):
                if key=="proof":
                    _check(type(code) is int and code>=0,"反证编号错误")
                    row.append(code)
                elif not rows:
                    _integers(code)
                    row.append(code)
                else:
                    row.append(_restore(rows[-1][col],code,rows,col,self.max_run))
            rows.append(row)
        self.cached=page
        self.rows=rows
        return rows

    def _copy(self,row):
        if len(self.columns)==1:return row[0].copy()
        return [x.copy() if type(x) is list else x for x in row]

    def __getitem__(self,i):
        if isinstance(i,slice):
            return [self[j] for j in range(*i.indices(self.length))]
        page,pos=divmod(_index(i,self.length),self.size)
        if self.indexed is None:return self._copy(self._read(page)[pos])
        if i not in self.indexed:self.indexed[i]=self._read(page)[pos]
        return self._copy(self.indexed[i])

    def __iter__(self):
        for p in range(len(self.pages)):
            for row in self._read(p):
                yield self._copy(row)

    def __eq__(self,other):
        return isinstance(other,Sequence) and len(self)==len(other) and all(a==b for a,b in zip(self,other))


def _table(row,convert):
    out=row.copy()
    if "grouped" in row:
        out["cores"]=convert(row["cores"],GROUP)
        out["models"]=convert(row["models"],MODEL)
        out["upper"]=[[x,convert(ys,SUPPORT)] for x,ys in row["upper"]]
    else:
        out["cores"]=convert(row["cores"],RAW)
        out["inputs"]=convert(row["inputs"],INPUTS)
        models=row["models"]
        _check(isinstance(models,dict) and models.get("format")=="deletion-delta-v1",
               "固定输入表需先用 global_solver_storage.pack_all 保存")
        # 一维模型引用表和小型分量字典保留直接索引。
        out["models"]=dict(models,additions=convert(models["additions"],PARTS))
    return out


def pack(row,*,page_size=256):
    """输入为单表、已完成逐删分量编码时的导出结构。小型支持列保持明文。"""
    from copy import deepcopy
    def convert(xs,columns):
        _check(not isinstance(xs,dict),"同一列不能重复归档")
        if columns==SUPPORT and isinstance(xs,list) and len(xs)<24:return [x.copy() for x in xs]
        return _encode(xs,columns,page_size)
    saved=_table(row,convert)
    # 保留的明文部分也与原表分开，以免更改归档会同时改动比较基准。
    for key in ("cone","external","grouped"):
        if key in saved:saved[key]=deepcopy(saved[key])
    if "inputs" in saved:
        saved["models"]["refs"]=row["models"]["refs"].copy()
        saved["models"]["components"]=deepcopy(row["models"]["components"])
    return saved


def open_table(row,*,validation=False):
    """默认按页读取。批量核验时先展开需密集跳读的小表，核心与支持列仍按页读。"""
    def convert(xs,columns):
        if isinstance(xs,dict):
            xs=Rows(xs,columns,len(row["external"]) if columns==INPUTS else 0)
        _check(isinstance(xs,(list,Rows)),"请给出列表或整数页")
        if validation and isinstance(xs,Rows) and columns in (INPUTS,MODEL,PARTS):return list(xs)
        return xs
    return _table(row,convert)


def unpack(row):
    """完整恢复单配置原始导出结构。只查一项时用 open_table。"""
    return _table(open_table(row),lambda xs,_:list(xs))


def _global(g,operation):
    result=g.copy()
    for key in ("conflicts","provenance"):
        if key in g:result[key]={name:operation(row) for name,row in g[key].items()}
    if "modal_trials" in g:
        part=g["modal_trials"]
        result["modal_trials"]=dict(part,cover=operation(part["cover"]))
    return result


def pack_global(g,*,page_size=256):
    """在 global 的浅副本中仅归档原表冲突、语义组及语气试验的独立覆盖表。"""
    return _global(g,lambda row:pack(row,page_size=page_size))


def open_global(g,*,validation=False):
    """返回可供检索的 global 视图。批量验收传 validation=True，再按原流程 unpack_all。"""
    return _global(g,lambda row:open_table(row,validation=validation))


def verify_roundtrip(original,packed):
    """逐配置逐字段对照，显式拒绝字段错序，行内的顺序和正负号逐项比较。"""
    restored=open_table(packed)
    _check(list(original)==list(restored),"表字段或顺序不符")
    for key,value in original.items():
        other=restored[key]
        if isinstance(value,dict):
            _check(list(value)==list(other),"模型字段或顺序不符")
        _check(value==other,"原表读回不符 "+key)
    return True


def _at(xs,i):
    return xs[_index(i,len(xs))]


def deletion(row,index,position,*,base=None):
    """按零基撤项位置取一个见证。固定表 index 指 inputs，语义表指 cores。
    后者用 base=len(program["atoms"]) 区分有符号输入与整组开关。
    """
    if isinstance(row["cores"],dict):row=open_table(row)
    grouped="grouped" in row
    if grouped:
        _check(type(base) is int and base>0,"语义组需要原子表长度")
        core=index
        keys,_,refs=_at(row["cores"],index)
    else:
        core,refs=_at(row["inputs"],index)
        keys,_=_at(row["cores"],core)
    _check(len(keys)==len(refs),"撤项见证与开关数不符")
    removed=_at(keys,position)
    ref=refs[position]
    rest=keys[:position]+keys[position+1:]
    models=row["models"]
    if grouped:
        facts=[a for a in rest if a<base]
        extra=_at(models,ref)
    elif isinstance(models,dict):
        facts=rest
        parts=_at(models["additions"],_at(models["refs"],ref))
        extra=[x for j in parts for x in _at(models["components"],j)]
    else:
        facts,values=_at(models,ref)
        _check(facts==rest,"既有见证指向另一组输入")
        extra=[x for x in values if x not in facts]
    values=sorted(facts+extra,key=None if grouped else abs)
    present=set(values)
    _check(len(values)==len(present) and all(a and -a not in present for a in values),
           "撤项模型出现重复、零或正反项")
    return dict(core=core,position=position,removed=removed,retained=rest,
                reference=ref,input=facts,model=values)


def proof(doc,profile,kind,index,*,position=None):
    """从统一导出按一条编号查询。branch 是逐支 cores，input 是固定表 inputs，
    group 是整组 cores。逐支反证无专用模型，后两类可单取一个撤项。
    引文依项目原有 key_refs 追踪。每步列原律的全部生效依据，另列实际选组。
    """
    from global_decisions import key_refs
    from global_math import CONFIGS
    _check(profile in CONFIGS and kind in ("branch","input","group"),"未知配置或证书类别")
    g=doc["global"]
    p=g["program"]
    table=g["provenance" if kind=="group" else "conflicts"][profile]
    if isinstance(table["cores"],dict):table=open_table(table)
    core=_at(table["inputs"],index)[0] if kind=="input" else index
    keys,steps=_at(table["cores"],core)[:2]
    base=len(p["atoms"])
    mask=1<<CONFIGS.index(profile)
    result=dict(profile=profile,kind=kind,index=index,core=core,keys=keys,steps=steps)
    if position is not None:
        _check(kind!="branch","请按固定输入或语义组索引查撤项")
        result["deletion"]=deletion(table,index,position,base=base)
    ids=list(steps)
    if kind=="group":
        groups={xs[0]:xs for xs in table["grouped"]}
        selected=[]
        for k in keys:
            if k<base:continue
            laws=groups[k][1] if k in groups else [k-base]
            selected.append([k,laws])
            ids.extend(laws)
        result["selected"]=selected
    links={x["id"]:x["sources"] for x in g["correspondences"]}
    cited=set()
    rules=[]
    for j in dict.fromkeys(ids):
        need,head,role,origin=_at(p["laws"],j)
        active=[s for s,bits in origin.items() if bits&mask]
        _check(active,"引用停用规则")
        references=key_refs(p,links,j,mask)
        cited.update(references)
        rules.append(dict(law=j,needs=need,head=head,role=role,sources=active,items=references))
    result["rules"]=rules
    sites={k.split("@")[0] for k in cited}
    quotes={}
    for loc in doc["research"]["locations"]:
        if loc["key"] not in sites:continue
        for item in loc["items"]:
            if item["id"] in cited:
                quotes[item["id"]]=dict(book=loc["book"],chapter=loc["chapter"],clause=loc["clause"],
                    line=loc["line"],start=item["start"],end=item["end"],quote=item["quote"],
                    layer=item["layer"],speaker=item["speaker"])
    _check(set(quotes)==cited,"引文未能回指原文分项")
    result["quotes"]=quotes
    return result


def verify_global_roundtrip(original,packed):
    """只核对归档负责的表。未编码的研究资料以及医学推导由原验收入口核验。"""
    for key in ("conflicts","provenance"):
        _check(list(original[key])==list(packed[key]),"配置名称或次序改变")
        for name,row in original[key].items():
            verify_roundtrip(row,packed[key][name])
    if "modal_trials" in original:
        verify_roundtrip(original["modal_trials"]["cover"],packed["modal_trials"]["cover"])
    return True


def controls():
    """仅检验整数页的往返和错误引用，不作为医学证据。"""
    from copy import deepcopy
    from json import dumps,loads

    def reject(fn):
        try:fn()
        except (ValueError,IndexError):return
        raise ValueError("未检出错误整数页或索引")

    col=[[1,2,3,4,5,6],[1,7,3,4,8,6],[1,7,3,4,8,6],[],[-1,4,6]]
    coded=_encode(col,MODEL,4)
    view=Rows(coded,MODEL)
    _check(view==col and view[1:4]==col[1:4] and view[4]==col[4],"整数页读回")
    view[1].clear()
    _check(view[1]==col[1],"外部修改污染缓存")
    for i in (-1,True,len(col)):reject(lambda:view[i])
    truncated=deepcopy(coded)
    truncated["pages"][1].clear()
    partial=Rows(truncated,MODEL)
    _check(partial[0]==col[0],"索引时不应读取其他页")
    reject(lambda:partial[4])
    for code in (-1,1,True,[3,4],[-1,0,4,0,4],[-1,6,9],[-2,4,2],[-3,0]):
        broken=deepcopy(coded)
        broken["pages"][0][1]=code
        reject(lambda:Rows(broken,MODEL)[1])
    raw=dict(external=[1,2],cores=[[[1,2],[0]]],inputs=[[0,[0,1]]],
             models=dict(format="deletion-delta-v1",components=[[3]],additions=[[0],[]],refs=[0,1]))
    group=dict(grouped=[],cores=[[[1,2,5],[0],[0,1,1]]],models=[[3],[]],upper=[[3,[[1,5]]]])
    for r in (raw,group):
        saved=loads(dumps(pack(r)))
        verify_roundtrip(r,saved)
        _check(deletion(saved,0,0,base=5)["model"]==[2,3],"逐删模型缺失")
        reject(lambda:deletion(saved,0,-1,base=5))
        reject(lambda:deletion(saved,1,0,base=5))
        saved["cores"]["pages"][0][0][1][0]=1
        reject(lambda:verify_roundtrip(r,saved))
    bad=pack(group)
    bad["cores"]["pages"][0][0][2][0]=-1
    reject(lambda:deletion(bad,0,0,base=5))
    bad=pack(raw)
    bad["models"]["refs"][0]=3
    reject(lambda:deletion(bad,0,0))
    reject(lambda:verify_roundtrip(raw,bad))
    g=dict(conflicts={"joint":raw},provenance={"joint":group},modal_trials=dict(cover=group))
    archive=loads(dumps(pack_global(g,page_size=1)))
    verify_global_roundtrip(g,archive)
    _check(open_global(archive,validation=True)==g,"统一归档入口未完整读回")
    return True
