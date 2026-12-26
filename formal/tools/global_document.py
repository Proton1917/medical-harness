"""标准 JSON 分区读写。换行只在对象成员之间，层次和字段均可直接用 json.load。
命令行单项查询只需解析所用配置及字段。正式验收仍解析全部字节、查重复键并独立重放。
"""
from collections.abc import Mapping
import json
import mmap
from pathlib import Path

MARK=b',\n"global":'
SECTIONS={(),("profiles",),("conflicts",),("provenance",),("disputes",),
          ("disputes","profiles"),("conflict_projection",),("conflict_projection","profiles"),
          ("patient_projection",),("patient_projection","profiles"),("modal_trials",),("clinical",),
          ("clinical","profiles"),("regions",),("robustness",),("option_models",),
          ("naming",),("naming","profiles"),("naming","option_models"),
          ("naming","clinical"),("naming","clinical","profiles"),
          ("label_boundaries",),("label_boundaries","profiles"),("families",),("families","profiles")}


def compact(x):
    return json.dumps(x,ensure_ascii=False,separators=(",",":"),allow_nan=False)


def chunks(section,path=()):
    if path not in SECTIONS or not isinstance(section,dict) or not section:
        yield compact(section)
        return
    yield "{"
    for n,(key,value) in enumerate(section.items()):
        if n:yield ","
        yield "\n"+" "*(len(path)+1)+compact(key)+":"
        yield from chunks(value,(*path,key))
    yield "}"


class Sections(Mapping):
    def __init__(self,data,path,start,stop):
        self.path=path
        self.data=data
        self.positions={}
        self.cache={}
        sep=b'\n'+b' '*(len(path)+1)+b'"'
        if data[start:start+1]!=b'{' or data[stop-1:stop]!=b'}' or data[start+1:start+1+len(sep)]!=sep:
            raise ValueError("分区边界不符，请核对统一数据")
        i=start+1
        while True:
            l=i+len(sep)-1
            pos=data.find(b'":',l+1,stop)
            if pos<0:raise ValueError("字段名缺失")
            name=json.loads(data[l:pos+1])
            if name in self.positions:raise ValueError("分区重名 "+name)
            j=data.find(b','+sep,pos+2,stop)
            self.positions[name]=(pos+2,stop-1 if j<0 else j)
            if j<0:break
            i=j+1

    def __getitem__(self,name):
        if name not in self.cache:
            lo,hi=self.positions[name]
            path=(*self.path,name)
            if path in SECTIONS and self.data[lo:lo+2]==b'{\n':
                self.cache[name]=Sections(self.data,path,lo,hi)
            else:
                self.cache[name]=json.loads(self.data[lo:hi])
        return self.cache[name]

    def __len__(self):return len(self.positions)
    def __iter__(self):return iter(self.positions)


def load(path):
    with Path(path).open("rb") as f:
        data=mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ)
    index=data.find(MARK)
    if index<0 or data[index+len(MARK):index+len(MARK)+4]!=b'{\n "':
        with data:return json.loads(data[:])
    if data[-3:]!=b'}}\n':raise ValueError("统一数据文件尾不完整")
    doc=json.loads(data[:index]+b'}')
    doc["global"]=Sections(data,(),index+len(MARK),len(data)-2)
    return doc
