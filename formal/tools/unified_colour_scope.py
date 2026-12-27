"""按同一候选表比较《五色》的题域、同诊指涉及不分语境的词项直读。"""
from collections import Counter
from itertools import product
from outline import ROOT
from unified_roles import texts
from global_closure import accepted
from global_conflicts import legal, relevant
from global_ledger import require
from global_named import joined
from global_solver_trials import _audit, _solve
from lookup import read_document
from unified_reading import build
from unified_reading_models import _columns

HEART, KIDNEY, TOPIC = 1027, 421, 2503
TEXT, PRIOR, RESPONSE = 27073, 27072, 27074
TARGET = {PRIOR, RESPONSE}
ROLES = {HEART, KIDNEY}


def text_evidence():
    lines = (ROOT/"corpus/黄帝内经.txt").read_text(encoding="utf-8").splitlines()
    require("腎乘心，心先病，腎為應，色皆如是。" in lines[2613] and
            "赤色出兩顴" in lines[2611] and "下極者，心也" in lines[2612], "五色底本")
    for title, n, words in (
        ("黃帝內經靈樞註證發微", 1385, "故心先受病，以腎色來克為之應耳。"),
        ("類經", 377, "腎邪乘心，心先病於中，而腎色則應於外"),
        ("黃帝內經靈樞集註", 1152, "腎即為應。而黑色出於庭。"),
        ("難經集註", 863, "呂曰。從所不勝來者。腎乘心也。腎主濕。水剋火。故為賊邪也。"),
        ("黃帝內經太素", 235, "赤為心色，黑為腎色，是腎乘心也，故赤不澤也。"),
    ):
        require(words in texts()[title,n], (title,n))
        print(title, n, words)


def align(observation, diagnosis):
    """是否已明给两边的同一身份。只用观察法和事件绑定，不用结论、出处或病名。"""
    fields = ("人", "病程", "发作", "诊次", "观察事件")
    return (observation.get("读法") == "色诊乘应" and
            all(observation.get(k) is not None and observation[k] == diagnosis.get(k) for k in fields))


def local_premise(observation, diagnosis):
    """按医家使用原词的语境决定能否在这次问答读出句内角色。"""
    return [TOPIC,TEXT] if align(observation, diagnosis) else []


def control():
    one = dict(人=0, 病程=0, 发作=0, 诊次=0, 观察事件=0)
    colour = dict(one, 读法="色诊乘应")
    require(local_premise(colour, one) == [TOPIC,TEXT], "同诊身份不能复现")
    for key in one:
        require(not local_premise(colour, dict(one, **{key:1})) and
                not local_premise({k:v for k,v in colour.items() if k != key}, one), ("异指或缺证误接",key))
    require(not local_premise(dict(one,读法="心病辨邪"), one) and not local_premise(one, one),
            "词面代替语境")
    return local_premise(colour, one)


def check_support(p, active, reading):
    laws, atoms = p["laws"], p["atoms"]
    require(atoms[TEXT] == ["observed","肾乘心"] and
            atoms[PRIOR] == ["actual","temporal_relation","次序","心","先病",None] and
            atoms[RESPONSE] == ["actual","property","关系","肾","为应",None] and
            atoms[HEART] == ["scope","心"] and atoms[KIDNEY] == ["scope","肾"] and
            TOPIC == reading["topic"], "题域或原子解释变动")
    touched = {j for j in active if any(abs(x) in TARGET | {TEXT}
               for x in (*laws[j][0], laws[j][1]))}
    require(touched == {19009,19010}, ("另有生效联系",touched))
    for j, subject, key, head in ((19009,HEART,"LS47.35@35",PRIOR),
                                  (19010,KIDNEY,"LS47.35@36",RESPONSE)):
        need, h, _, refs = laws[j]
        require(set(need) == {subject,TEXT} and h == head and refs.get(key,0) & 4, (j,key))
    for o in p["options"]:
        if o["mask"] & 4:
            terms = [o["trigger"], *(x for pair in o["members"] for x in pair if x)]
            require(not (TARGET | {TEXT}).intersection(map(abs, terms)), "目标涉及析取")
    require(not (TARGET | {TEXT}).intersection(reading["shared"]), "目标影响共同量")
    require(all(abs(laws[j][1]) not in ROLES for j in active), "题域还有来源")
    external = relevant(laws, active)[0]
    require({TOPIC,HEART,KIDNEY,TEXT} <= external and
            not TARGET.intersection(map(abs, external)), "试验背景或外给域改变")
    return external


def trial(p, active, given, reading):
    plan = _solve(p,active,given)
    _audit(p,active,dict(plan,inputs=given))
    for i, model in enumerate(plan["model"]):
        if model:
            require({x for x in model if abs(x) in reading["shared"]} == reading["fixed"]
                    and legal(p["atoms"],set(model)), ("绑定或共同量改变",i))
    return plan["model"]


def program(p, active, hint):
    # 同诊解释分为未确认（沿用题域）和已确认两片。指涉本身不是新医学观察。
    laws = p["laws"].copy()
    for head in sorted(TARGET):
        laws.append([hint,head,"bridge",{"trial/local-colour":4}])
    combined = [*active,len(laws)-2,len(laws)-1]
    require(list(accepted(laws,"joint")) == combined, "接续律不在同一配置")
    return dict(p,laws=laws),combined


def experiment(g,reading):
    table = reading["table"]
    p = table["program"]
    laws = p["laws"]
    active = table["profiles"]["joint"]["active"]
    outside = check_support(p,active,reading)
    given, original, required, raw, personal, visits, extra, bridges = _columns(g,reading,laws,active)
    groups = {"规定":required, "原输入":original, "按实参分支":raw | personal,
              "临床列":visits, "临床补例":extra, "试接":bridges}
    count = len(given)
    require(all(not TARGET.intersection(map(abs,row)) for row in given), "原证据出现待问后件")
    # 只按医案实际给证划分适用域。全表既有列没有新增的事件绑定，分别求两片边界。
    probes = []
    for flags in product((0,1),repeat=4):
        row = {q for q,v in zip((TOPIC,HEART,KIDNEY,TEXT),flags) if v}
        for signs in product((0,1,-1),repeat=2):
            forced = {q*v for q,v in zip((PRIOR,RESPONSE),signs) if v}
            probes.append((flags,signs))
            given.append(sorted(reading["fixed"] | row | forced))
    # 负对照只问：若为读回一句，直接加全局心肾题域，同诊还能多出什么。
    given.append(sorted(reading["fixed"] | {TOPIC,TEXT,HEART,KIDNEY}))
    initial = trial(p,active,given,reading)
    for label, hint in (("原题域或同诊指涉未确认",[]), ("同诊色诊指涉已确认",control()), ("仅据词项",[TEXT])):
        if hint:
            q, indices = program(p,active,hint)
            require(relevant(q["laws"],indices)[0] == outside, "外给域改变")
            rows = trial(q,indices,given,reading)
        else:
            rows = initial
        differences = {}
        for i in range(count):
            before, after = set(initial[i]), set(rows[i])
            require(bool(before)==bool(after) and before<=after and after-before<=TARGET,
                    ("另有模型损失或越界变化",label,i))
            if before != after:
                differences[i] = tuple(sorted(after-before))
        print(label, "原合并列数",count,"另得",len(differences),"变动项",dict(Counter(differences.values())))
        for name, group in groups.items():
            changed = {key:differences[i] for key,i in group.items() if i in differences}
            print(name,len(group),"有解",sum(bool(rows[i]) for i in group.values()),"增加",changed)
        permitted = 0
        for i,(flags,signs) in enumerate(probes,count):
            patient, heart, kidney, text = flags
            inherit = bool(hint) and (TOPIC not in hint or patient)
            must = [text and (own or inherit) for own in (heart,kidney)]
            fits = all(not need or s == 1 for s,need in zip(signs,must))
            actual = set(rows[i])
            # 未取某项不是明否。没有正反限制时也要逐一检查“两个值均未取”的见证。
            hit = bool(actual) and all((q in actual)-(int(-q in actual)) == s
                                       for q,s in zip((PRIOR,RESPONSE),signs))
            require(fits == hit, ("联合取值",label,flags,signs,must,hit))
            permitted += int(hit)
        print("16种给证下144个完整取值中的可行数",permitted)
        if hint == [TOPIC,TEXT]:
            index = probes.index(((1,0,0,1),(0,0))) + count
            direct = set(rows[index])
            both = set(initial[-1])
            require(TARGET<=direct and -52103 not in direct and -52103 in both,
                    "补全库题域与只读原句的差别改变")
            additional = sorted(both-direct-ROLES)
            print("只加句内两项",sorted(direct-set(initial[index])),
                  "另补心肾题域后这份模型另取",len(additional),"项",additional)


if __name__ == "__main__":
    text_evidence()
    g = joined(read_document()["global"])
    experiment(g,build(g))
