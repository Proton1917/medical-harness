"""同次同一对象的有限投射。分类所指、明确所见、篇内主体承接分开核验。"""
from collections import defaultdict
from global_books import sw_observations,ls_observations,sh_observations,jg_observations,wb_observations
from global_books import sw_episodes
from global_ledger import require
from global_math import freeze
from global_class_keys import OBSERVED_SUBJECT
import global_polarity

MODULES=(sw_observations,ls_observations,sh_observations,jg_observations,wb_observations)
OBSERVATIONS={k:v for mod in MODULES for k,v in mod.BIND.items()}
require(len(OBSERVATIONS)==sum(len(mod.BIND) for mod in MODULES),"观察投射重复")
ADJACENT={a+"~"+b:(a,b) for a,bs in sw_episodes.ENDPOINTS.items() for b in bs}
THIRST=["SH08D.3@1","SH08D.2@1","JG13.30@1","WB02C.35@1"]
LABELS={"observation."+k for k in [*OBSERVATIONS,*ADJACENT,"thirst"]}


def install(t,read,links):
    from global_program import selector,sign
    def put(k,sources,body,head,scope):
        title="observation."+k
        j=t.add(body,head,"link/"+title,15,"bridge")
        links.append(dict(id=title,law=j,sources=sources,configs=15,scope=scope))
    def one(k):
        seen={t.rules[j][1] for j in t.routes[k] if t.rules[j][2] in ("direct","existence","record")
            and t.sources[j][k]==15}
        require(len(seen)==1,("缺少全配置同一后件",k))
        return next(iter(seen))
    for k,(word,pos) in OBSERVATIONS.items():
        term,positive=sign(word,pos)
        require(term in t.names,("无受用位置",k,term))
        put(k,[k],[one(k)],t.code(term,positive),
            "依本书观察转用表。原判断与本次输入同一所指、同一时点。其他病程或另处观察不作替代。")
    # 仅给本段下一判断补入主体。其余条件保留，不扩大为同名主体的普遍定义。
    for k,(src,dest) in ADJACENT.items():
        r,=t.routes[dest]
        need,result,_=t.rules[r]
        s=selector(dest,read(dest))
        require(t.names[s] in need and read(src)["object"][1]==read(dest)["subject"][1],k)
        put(k,[src,dest],[one(src),*[x for x in need if x!=t.names[s]]],result,
            "同一病者本段承接。脉色两处按《类经》所说荣未交是邪未交于荣。其余条件不变。")
    put("thirst",THIRST,[t.code(("observed","渴欲饮水"))],t.code(("observed","thirst")),
        "同一次明见渴欲饮水，取其渴。单渴、只欲饮水都不足以补回合称。")


def review(g):
    """由原分项的实际方向和所在支复算，不接受只挂名称而没有实参的边。"""
    from global_program import norm
    p=g["program"]
    c=g["citations"]
    form=lambda k:g["formulae"][c[k]["formula"]]
    laws=p["laws"]
    ids={freeze(v):i for i,v in enumerate(p["atoms"]) if i}
    links={x["id"][12:]:x for x in g["correspondences"] if x["id"].startswith("observation.")}
    require({"observation."+k for k in links}==LABELS,"观察转用端点不齐")
    def heads(k):
        return {laws[j][1] for j in c[k]["laws"] if laws[j][2] in ("direct","existence","record")
                and laws[j][3].get(k)==15}
    uses=defaultdict(list)
    for j,(body,h,kind,refs) in enumerate(laws):
        if kind in ("direct","existence","record","subclaim"):
            for n in body:uses[n].append(j)
    for k,word in OBSERVED_SUBJECT.items():
        require(form(k)["subject"][1]==word,k)
        if k in global_polarity.SUBJECTS:
            token,positive=global_polarity.subject(k)
            n=ids[token] if positive else -ids[token]
        else:
            n=ids["pulse_feature","examined","floating"] if k=="SH01.15@1" else ids["observed",norm(word)]
        for j in c[k].get("laws",[]):
            if laws[j][2] in ("direct","existence","record"):
                require(n in laws[j][0],("已核的观察主体未实接",k))
    for k,r in links.items():
        body,head,role,names=laws[r["law"]]
        require(role=="bridge" and names["link/observation."+k]==15,k)
        if k=="thirst":
            require(r["sources"]==THIRST and body==[ids["observed","渴欲饮水"]]
                    and head==ids["observed","thirst"] and all("渴欲饮水" in form(x)["when"] for x in THIRST),k)
        elif k in ADJACENT:
            a,b=ADJACENT[k]
            original,=c[b]["laws"]
            inputs,out=laws[original][:2]
            old=ids["scope",norm(form(b)["subject"][1])]
            require(r["sources"]==[a,b] and old in inputs and out==head and
                    set(body)==set(inputs)-{old}|heads(a),k)
        else:
            term,yes=OBSERVATIONS[k]
            require(r["sources"]==[k] and set(body)==heads(k) and len(body)==1 and
                head==ids["observed",norm(term)]*(1 if yes else -1) and uses[head],
                ("观察转用漏了前件、肯否或受用位置",k,head))
    return len(links)
