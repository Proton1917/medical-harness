"""只压缩固定输入的逐删模型。反证、输入边界及其编号仍可直接查阅。

inputs 中每个 [i, ids] 指向 cores[i]。删除其中的第 j 项所得输入
恰是 models[ids[j]][0]。模型的其余判断以 refs → additions → components
三层零基下标保存。分量共用只说明在这些见证中同时出现，不表示医学同义。
原始表不变，读写均不调用求解器。
"""
from array import array
from collections import Counter, defaultdict
from collections.abc import Sequence

FORMAT = "deletion-delta-v1"


def _require(ok, reason):
    if not ok:
        raise ValueError("逐删见证存储错误　" + reason)


def _positions(row, size):
    """由原反证恢复每次撤项的有符号输入；同一输入可被多个边界项引用。"""
    cores = row["cores"]
    for i, ids in row["inputs"]:
        _require(type(i) is int and 0 <= i < len(cores), "反证编号越界")
        facts = cores[i][0]
        _require(len(facts) == len(ids), "输入项与删除引用数不符")
        for j, ref in enumerate(ids):
            _require(type(ref) is int and 0 <= ref < size, "模型编号越界")
            yield ref, facts[:j] + facts[j+1:]


class LazyModels(Sequence):
    """只保存撤项坐标、补入列和编号。按需返回新的 [输入,完整模型]，不在内存里缓存各行。"""
    def __init__(self, cores, inputs, data):
        _require(isinstance(data,dict) and data.get("format")==FORMAT and
                 set(data)=={"format","components","additions","refs"},"未知格式")
        components=data["components"]
        used=bytearray(len(components))
        self.extras=[]
        for ids in data["additions"]:
            terms=[]
            for i in ids:
                _require(type(i) is int and 0<=i<len(components),"分量编号越界")
                used[i]=1
                terms.extend(components[i])
            _require(all(type(a) is int and a!=0 for a in terms) and len(set(terms))==len(terms),
                     "补入列的原子无效或重复")
            self.extras.append(tuple(sorted(terms,key=abs)))
        _require(all(used),"存在未使用的分量")
        used=bytearray(len(self.extras))
        for i in data["refs"]:
            _require(type(i) is int and 0<=i<len(self.extras),"补入列编号越界")
            used[i]=1
        _require(all(used),"存在未使用的补入列")
        self.refs=array("Q",data["refs"])
        self.cores=cores
        self.pos=array("q",[-1])*len(self.refs)
        self.step=1+max((len(xs) for xs,_ in cores),default=0)
        for i,ids in inputs:
            _require(type(i) is int and 0<=i<len(cores),"反证编号越界")
            facts=cores[i][0]
            _require(len(facts)==len(ids) and facts==sorted(facts,key=abs),"撤项引用或次序不符")
            for j,ref in enumerate(ids):
                _require(type(ref) is int and 0<=ref<len(self.refs),"模型编号越界")
                if self.pos[ref]!=-1:
                    _require(self.given(ref)==facts[:j]+facts[j+1:],"同一编号出现不同撤项输入")
                else:
                    self.pos[ref]=i*self.step+j
        _require(-1 not in self.pos,"模型缺少原始输入")

    def given(self,i):
        n,j=divmod(self.pos[i],self.step)
        xs=self.cores[n][0]
        return xs[:j]+xs[j+1:]

    def __len__(self):
        return len(self.refs)

    def __getitem__(self,i):
        if isinstance(i,slice):
            return [self[n] for n in range(*i.indices(len(self)))]
        facts=self.given(i)
        return [facts,sorted([*facts,*self.extras[self.refs[i]]],key=abs)]

    def __eq__(self,other):
        return isinstance(other,Sequence) and len(self)==len(other) and all(a==b for a,b in zip(self,other))

    def frequencies(self):
        counts=Counter(x for i in range(len(self)) for x in self.given(i))
        for i,n in Counter(self.refs).items():
            for a in self.extras[i]:counts[a]+=n
        return counts


def _deltas(models):
    unique, refs = {}, []
    for facts, values in models:
        supplied = set(facts)
        extra = tuple(x for x in values if x not in supplied)
        _require(sorted([*facts, *extra], key=abs) == values, "无法无损恢复原赋值")
        refs.append(unique.setdefault(extra, len(unique)))
    return _factor(unique,refs)


def pack_stream(cores, inputs, models):
    """从逐批闭包直接生成可索引的见证表。"""
    return LazyModels(cores,inputs,_deltas(models))


def _pack(row):
    models=row["models"]
    _require(isinstance(models,(list,LazyModels)),"只接收运行时模型表")
    seen=bytearray(len(models))
    for i,facts in _positions(row,len(models)):
        actual=models.given(i) if isinstance(models,LazyModels) else models[i][0]
        _require(actual==facts,"引用的模型与撤项输入不符")
        seen[i]=1
    _require(all(seen),"存在无引用的模型")
    if not isinstance(models,LazyModels):
        return _deltas(models)
    # 重新按首次引用顺序编号。不能仅把输入压缩体原样返回来充作独立重编码。
    unique,remap,refs={},{},[]
    for i in models.refs:
        if i not in remap:
            remap[i]=unique.setdefault(models.extras[i],len(unique))
        refs.append(remap[i])
    return _factor(unique,refs)


def _factor(unique,refs):
    # 转置后合并出现位置完全相同的列，再把每份补入表写成分量号列表。
    incidence = defaultdict(list)
    for extra, number in unique.items():
        for value in extra:
            incidence[value].append(number)
    components = defaultdict(list)
    for value, rows in incidence.items():
        components[tuple(rows)].append(value)
    additions = [[] for _ in unique]
    for i, rows in enumerate(components):
        for number in rows:
            additions[number].append(i)
    return dict(format=FORMAT, components=list(components.values()), additions=additions, refs=refs)


def _expand(row):
    data = row["models"]
    if isinstance(data,list):
        return data
    return LazyModels(row["cores"],row["inputs"],data)


def pack_all(conflicts):
    """只供保存时调用，保留配置次序和所有非模型字段。"""
    return {name: dict(row, models=_pack(row)) for name, row in conflicts.items()}


def unpack_all(stored,lazy=False):
    """还原原有运行接口，也接受旧版未压缩列表。"""
    return {name: dict(row, models=_expand(row) if lazy else list(_expand(row))) for name,row in stored.items()}


def verify_roundtrip(conflicts, stored=None):
    """逐字段、逐见证对照。单次仅展开一条完整赋值，避免同时常驻两份大表。"""
    if stored is None:
        stored = pack_all(conflicts)
    _require(list(stored) == list(conflicts), "配置或顺序改变")
    for name, row in conflicts.items():
        saved = stored[name]
        _require(list(saved) == list(row), name + " 字段或顺序改变")
        for k, value in row.items():
            if k != "models":
                _require(saved[k] == value, name + " " + k)
        count = 0
        for model in _expand(saved):
            if count >= len(row["models"]) or row["models"][count] != model:
                raise ValueError(f"{name} 第 {count} 个逐删见证读回不符")
            count += 1
        _require(count == len(row["models"]), name + " 见证数改变")
    return True
