"""预断、转归与已经施行的前法。只改有原句支持的时间、受事或语气。"""
from global_ledger import require

# “乃”承刚才所举动作。给出宜取的方法，并不等于这一动作已经发生。
_AFTER={
    "LS74.16@5":("泄夺有余","泄奪其有餘，乃益虛"),
    "LS74.16@6":("剽通针邪","剽其通，鍼其邪，肌肉親"),
    "LS74.16@7":("剽通针邪","剽其通，鍼其邪，肌肉親，視之無有反其真"),
    "LS74.17@4":("补不足","補其不足，乃無害"),
    "LS74.17@5":("视所在迎其界","視其所在，迎之界，遠近盡至"),
    "LS74.17@6":("视所在迎其界","視其所在，迎之界，遠近盡至，其不得外，侵而行之，乃自費"),
}
_RISK={"SW71A.23@21","SW71A.31@51","SW71C.14@30"}
_PAIN={"LS19.40@16","LS19.40@17"}
_RETURN={"SW62.44@9","SW62.44@10","SW62.44@11"}


def bind(loc,it,out):
    k=it["id"]
    if k not in (_AFTER.keys()|_RISK|_PAIN|_RETURN):return out
    a=out.setdefault("bind",{})
    if k in _AFTER:
        trigger,phrase=_AFTER[k]
        require(phrase in loc["text"] and it["mode"]=="陈述" and not it["conditions"],k)
        out.update(conditions=[trigger],quantifier="unspecified")
        a.update(prior_context=[trigger],same_course=True,same_episode=True,
                 previous_conditions=[],antecedent_role="performed")
        note="《刺节真邪》承所述前法已行而论其后果，未从大邪、小邪或治法建议推出实际发生。"
        if k in ("LS74.16@6","LS74.16@7"):
            a["alternative_reading"]={"subject":"肌肉","operation":"亲视","qualification":"毋反其真"}
            note+="底本依原分项断读。《类经》另读肌肉亲视之、毋有反其真，不能据此给原读增加已愈的判断。"
    elif k in _RISK:
        require("善暴死" in it["quote"] and it["mode"]=="陈述",k)
        a.update(previous_strength="actual",tendency=True,individual_occurrence=None)
        out.update(strength="typical")
        note="《六元正纪大论》善字论倾向。岁次、气位或甚的限制照存，未给频率与个人实测。"
    elif k in _PAIN:
        require("大痹為惡，日作者，可令少愈，不可已" in loc["text"],k)
        a.update(observation_bearers={"日作":["condition","头痛"]},previous_conditions=it["conditions"])
        out.update(guard=["and","大痹为恶","日作"],strength="possible")
        if k.endswith("@17"):a["previous_strength"]="actual"
        note="《厥病》两句共承大痹为恶、头痛日作。可令少愈与不可痊愈分取可能和对可能的明否。"
    else:
        require("厥則暴死，氣復反則生，不反則死" in loc["text"],k)
        a.update(same_episode=True,assessment_stage="暴死" if k.endswith("@9") else "气反与否")
        if k.endswith("@11"):a.update(explicit_opposite="气复反")
        note="《调经论》暴死承大厥，后两项转归按同一次气复反与否对举。高士宗释为一时暴死，未据此断为不可复生。"
    out["basis"]=" ".join(filter(None,(out.get("basis"),note)))
    return out


def verify(g):
    from global_math import freeze
    p=g["program"]
    def direct(k):
        c=g["citations"][k]
        j,=[n for n in c["laws"] if p["laws"][n][2]=="direct"]
        b,h,_,o=p["laws"][j]
        require(o[k]==15 and h,k)
        return {(freeze(p["atoms"][abs(x)]),x>0) for x in b},h,p["atoms"][abs(h)]
    for k,(act,_) in _AFTER.items():
        premise,_,target=direct(k)
        need=(("history","same_course",act),True)
        require(need in premise and len(premise)==2 and target[0]=="actual",k)
        require(not any(l[1] and freeze(p["atoms"][abs(l[1])])==need[0] for l in p["laws"]),
                ("仅凭建议推出治疗已实施",k))
    for k in _RISK:require(direct(k)[2][0]=="typical",k)
    a,x,h=direct("LS19.40@16")
    b,y,j=direct("LS19.40@17")
    require(a==b==direct("LS19.40@15")[0] and x>0 and y<0 and h[0]==j[0]=="possible"
            and "少愈" in h and "痊愈" in j,"不能混同少愈和痊愈")
    a,b,c=[direct(f"SW62.44@{i}")[0] for i in (9,10,11)]
    same=("observed","气复反")
    require(a|{(same,True)}==b and a|{(same,False)}==c,"调经论气复反明否")
