"""导出小柴胡汤题的释读与原始前件。药位沿原分项，未预先计算补全、冲突或交集。"""
import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from application import modification as m

PATH=m.ROOT/'solver/data/modification.json'


def build():
    m.sources()
    units={"半斤":(1,"斤"),"半升":(1,"升"),"一枚":(2,"枚"),"十二枚":(24,"枚"),
           "二两":(4,"两"),"三两":(6,"两"),"四两":(8,"两"),"四两半":(9,"两")}

    def slot(k, raw):
        word,_,prep=raw.partition("，")
        n,u=units[word]
        return dict(key=k,amount=n,unit=u,prep=prep)

    def term(s):
        k,yes=m.ALIASES.get(s,(s,True))
        return k if yes else "!"+k

    def group(fields):
        return ["all",*map(term,fields)]

    def pool(keys, see=None):
        return dict(keys=keys, see=see)

    body=list(map(group,m.PARTS))
    after=list(map(group,m.AFTER))
    d=dict(ordered=["any","中风","伤寒五六日"],
           context=["all",["any","中风","伤寒"],"有柴胡证"],
           prefix=group(m.CORE[:3]), any_prefix=["any",*m.CORE[:3]],
           four=["any",*m.CORE], all_four=group(m.CORE),
           seven=["any",*body], eleven=["any","@four","@seven"],
           shared=["all","@prefix",["any",m.CORE[3],"@seven"]],
           fixed="@all_four",loose="@eleven",
           exclusive=["all","@prefix",["one",m.CORE[3],*body]],
           first=["all","@ordered",["select","scope"]],
           alternative=group(m.CASE97),
           recognition=["all","@context",["select","roster"]],
           prohibition=group(("本渴","饮水而呕")))
    extra=[s for s in m.CASE97 if s not in m.TERMS]
    context=pool(["伤寒五六日","中风","伤寒","有柴胡证"],["@ordered","@context"])
    restriction=pool(["本渴","饮水而呕"],["@prohibition"])
    groups=[context,pool([*m.CORE[:3],"胸中烦","呕",*extra],["@prefix","@any_prefix",body[0],"@alternative"]),
            pool(["渴","身微热","外微热"],["渴",body[5],after[5]]),
            pool(["心下悸","小便不利"],[body[4]]),restriction,pool([m.CORE[3],"腹痛","胁下痞硬","咳"])]
    checks=[pool([*m.TERMS,"外微热"]),context,pool(extra,[group(extra)]),restriction]
    branches=[]
    for k, test, parts in zip(m.CODES,after,m.AFTER):
        edits=[]
        refs=[]
        for j,r in enumerate(m.ROWS[484],1):
            if r[9]!="&".join(parts):continue
            refs.append(f"SH06C.33@{j}")
            if r[6]=="去药":
                edits.append(dict(op="remove",key=r[7]))
            elif r[6]=="增量":
                edits.append(dict(op="set",**slot(*r[7].split("合前"))))
            elif r[6]=="加药":
                edits.append(dict(op="set",**slot(r[7][:-2],r[7][-2:])))
            else:
                raise ValueError(r)
        branches.append(dict(name=k,when=test,edits=edits,sources=refs))
    tests=[*m.CORE,*body]
    atoms=[s for p in m.PARTS if len(p)>1 for s in p]
    return dict(
        sources={f"SH06C.{key}":dict(line=n,text=m.CORPUS[n-1]) for n,key in m.LINES.items()},
        fields=m.PRE,late=m.LATE,aliases=m.ALIASES,definitions=d,
        options={"scope":["shared","exclusive","fixed","loose"],"mode":["stack","split","strict"],
                 "roster":["seven","four","eleven"],"same_fever":[False,True],
                 "bridge98":[False,True],"attach97":[False,True]},
        option_aliases={"same-fever":"same_fever"}, groups=groups, replay=checks,
        guards=[["any","!伤寒五六日","伤寒"]], unify=[["same_fever","身微热","外微热"]],
        impossible="同次读数不合，核伤寒五六日与伤寒、身微热与外微热",
        readings={"96方证":"@first","97方证":"@alternative","101一证":"@recognition","98不中与":"@prohibition"},
        action_column="方后条件", post={k:group(v) for k,v in m.POST.items()},
        exclusions=[
            [["all",["not","@first"],"@alternative",["not",["flag","attach97"]]],"〔97〕仅到方名，未移用制本"],
            [["not",["any","@first","@alternative"]],"〔96〕〔97〕方证未触发"],
            [["all",["flag","bridge98"],"@prohibition"],"同次同方试读，〔98〕禁用"]],
        method=m.METHOD,units=units,base=[slot(k,v) for k,v in m.BASE.items()],original="原方",branches=branches,
        check=dict(vary="scope",target="@first",fields=[*m.TERMS,"外微热"],fixed=["中风"],label="正文含外微热独立列",
                   single_fields=m.TERMS,signs=dict(zip([*m.SIGNS,*atoms],[*tests,*map(term,atoms)])),
                   targets=["@first","@seven","@all_four"]))


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write",action="store_true")
    args=parser.parse_args()
    spec=json.dumps(build(),ensure_ascii=False,indent=2)+"\n"
    if args.write:
        PATH.write_text(spec,encoding="utf8")
    if PATH.read_text(encoding="utf8")!=spec:
        raise ValueError("条件与方文未对齐")
    print("小柴胡汤原分项、读法、制本与查询字段一致")
