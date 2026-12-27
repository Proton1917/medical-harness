"""核对诊察原句、本草分项的宿主和作用方向，以及同诊检索的边界。"""
import argparse
import csv
import gzip
import json
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path
import re
import unittest

ROOT = Path(__file__).resolve().parents[3]
TARGETS = ROOT / "solver/data/targets.json"


@lru_cache(None)
def material():
    with gzip.open(ROOT / "solver/data/materia.json.gz") as f:
        return json.load(f)


@lru_cache(None)
def corpus(path):
    return (ROOT/path).read_text(encoding="utf-8").splitlines()


def source_map(wanted):
    table = {}
    with (ROOT/"docs/统一理论/学说与文献.tsv").open(encoding="utf-8") as f:
        for row in csv.reader(f, delimiter="\t"):
            if row[0] != "分项" or row[1] not in wanted:
                continue
            path, line, start, end = re.fullmatch(r"(.+)#L(\d+)\[(\d+),(\d+)\)",row[7]).groups()
            raw = corpus(path)[int(line)-1]
            if raw[int(start):int(end)] != row[5]:
                raise ValueError(row[1])
            table[row[1]]=dict(book=row[3],line=int(line),quote=row[5],location=row[7])
    if table.keys()!=wanted:
        raise ValueError(wanted-table.keys())
    return table


# 每行依次为实际所问的表现、诊察分项、可检索的原分项对象、释义范围。
# 本草功效另取动作和对象。药名或诊断名均不参加匹配。
READINGS = [
    ("头痛","SH05B.5@1","头痛","限头部痛感，不由头痛补出头风、病酒或项强。"),
    ("头眩","SH06C.12@1","头眩","头眩与头痛分问，眩本身不足以查头眩痛。"),
    ("恶风","SH05A.3@1","恶风","取本人恶风，不从恶寒、风寒病名或风邪推入。"),
    ("面赤","LS10.11@22","面赤","限面部所见，目赤与面热分别记录。"),
    ("身热","WB03C.21@7","身热","保留身热原称，未加大热、皮肤热或内热。"),
    ("身大热","SH05A.12@1","身大热","身部和大热程度俱给，不从普通身热补足。"),
    ("寒热","WB01D.49@3","寒热 除寒热 去寒热","按寒热原称检索，未补成伤寒、往来寒热或疟。部位和作汤条件各从本条。"),
    ("身重","SH14.2@2","身重","只取身体沉重，不推为湿痹或四肢重弱。"),
    ("身痒","JG05.8@10","身痒","以实见痒为前提，未取预期身痒，未加风瘙或瘾疹。"),
    ("腰痛","SH06A.16@1","腰痛","限腰痛，不等同腰脊痛或女子腰腹痛。"),
    ("膝痛","SW60.10@4","膝痛","只取膝痛，不补寒、湿或屈伸受限。"),
    ("肢节痛","LS66.3@16","肢节痛","保留肢节部位，未凭痛判断历节或湿痹。"),
    ("腹痛","SH11B.22@1","腹痛","限腹痛，不从单项增加腹满、急迫、坚硬或邪气。"),
    ("腹中痛","SH11B.60@1","腹痛","原称腹中痛在此只取腹部痛感，保留中部原词，不补心腹兼痛。"),
    ("腹满","SH06C.3@1","腹满","只查腹满。白马茎条所指为眼，不能换回主药。"),
    ("肠鸣","SH20.25@3","肠鸣","取所闻肠鸣，不补上下无常处、幽幽或雷鸣。"),
    ("下利","SH07B.17@1","下利","原句单取下利。下利脓血或赤白须另据便状。"),
    ("泄利","SH11B.60@1","泄利 止泄利","只取泄利，不默认等于下利或小便通利，丹雄鸡条的附属部位另列。"),
    ("小便不利","SH05B.44@1","小便不利","限明记排尿不利，未将利小便的功效反推为本候主治。"),
    ("小便不通","WB02H.13@1","小便不通","取不通原称，不能由量少或一般不利补足。"),
    ("遗溺","JG11.28@5","遗溺 止遗溺","限遗溺。丹雄鸡条用肠，不把小便多或自利换成遗溺。"),
    ("咽痛","SH11B.25@1","咽痛","只取咽痛。咽肿、喉痹和喉咽肿痛各需自己的条件。"),
    ("咽中痛","SH11B.40@1","咽痛","咽中痛明确指出咽部痛感，此处只投咽痛。"),
    ("咽肿","LS10.10@32","咽肿","须有咽部肿，未要求痛，不把咽痛当肿。"),
    ("咳逆","JG07.5@1","欬逆 除欬逆","按咳逆的完整原称查欬逆，保留逆字，不补上气。"),
    ("咳逆上气","JG07.16@1 SH01.41@1","咳逆上气 欬逆上气 止欬逆上气","本候咳、欬两种写法分项检索，上气不得省。未收仅咳或仅喘。"),
    ("喘","SH06B.15@2","喘","取喘，不把善喘、喘逆、咳逆或不得卧一并补入。"),
    ("短气","SH08D.14@1","短气","取呼吸短促原称，不换成少气或短气不足。"),
    ("少气","SH06B.55@6","补少气","限少气原词，补少气单列功效，不据此断气虚。"),
    ("胸满","SH11B.25@1","胸满","胸中满与胸痛、腹满分查。"),
    ("胸痛","SH06D.42@1","胸痛","限胸中痛，不补胁下或如刀刺的性质。"),
    ("心痛","JG19.14@1","心痛","查原词心痛，不推现代病名，不换胸痛、心下痛。"),
    ("心下坚","JG14B.40@1","心下坚","所问为心下坚硬，未推水饮或积聚。"),
    ("口干","SH08D.2@1","口干","口干与欲饮、舌焦分别问，不补口渴。"),
    ("舌干","LS10.10@31","止舌干","茯苓条依校读，止字兼领舌干。舌干不等于舌焦。"),
    ("口渴","WB01A.10@1","止渴","只查渴。竹叶条限根作汤，不移给叶、汁或实。"),
    ("渴","SH06C.34@11","止渴","原有渴与口渴共用当诊问项，未并入消渴或烦渴。"),
    ("烦渴","SH06B.48@1","止烦渴","须明给烦渴。丹黍米另有性味，不随黍米主条。"),
    ("烦","SH06B.53@2","烦 解烦","只问明确的烦，不由失眠、烦满或卧起不安补入。"),
    ("烦满","SW31.36@2","烦满 止烦满","按烦满原称查，心烦和腹满分别出现不够认定同一烦满。"),
    ("惊悸","WB05C.6@12","惊悸 止惊悸 除惊悸","原句指惊悸，未由单项心悸或恐悸补成。"),
    ("呕吐","SH07B.41@1","呕吐","只取实有呕吐，未把欲呕、干呕、吐法史及吐逆混用。"),
    ("汗出太甚","LS19.37@75","止汗","《灵枢》本段明言止之。只据其所止为汗取功效，不由该段转用药物或推定虚汗。"),
    ("目痛","LS74.3@9","目痛","只问目痛，不补红赤、发热或眦伤。"),
    ("泪出","LS10.9@38","泪出 止泪出","取泪出，不补眦伤、头风或病因。"),
    ("耳聋","WB03D.1@2","耳聋 除耳聋","只问耳聋原词。丹雄鸡条所指为肪，不移给主药。"),
    ("虚羸","SH14.16@1","虚羸","取原称虚羸，未要求病后、伤中或劳伤。"),
    ("如疟状","SH05B.27@1","如疟状","只取如疟状，不能据此判断疟疾或温疟。"),
]

# 受事或用法的范围未清楚落在单独的症候词上，保留原处，另查条件。
HOLD = {
    "BC181.38@7":"卫矛条先举女子崩中下血，腹满是否独立待核。",
    "BC181.38@8":"卫矛条的汗出与女子崩中下血、腹满相邻，未独取汗出。",
    "BC346.24@7":"衣鱼条小便不利另有皆宜摩之的用法。",
    "BC346.24@9":"衣鱼条项强接小儿中风，又有皆宜摩之。",
    "BC121.37@10":"白芷条女人所领的范围未另证。",
    "BC224.26@8":"乌贼鱼骨条前有女子漏下，寒热的适用范围待核。",
    "BC327.22@8":"蚱蝉条寒热前有小儿惊痫、夜啼。",
    "BC327.30@12":"蛇蜕条小儿所领的范围待核。",
    "BC327.36@9":"蜣螂条小儿所领的范围待核。",
    "BC346.8@7":"雀瓮条小儿所领的范围待核。",
    "BC346.26@12":"鼠妇条寒热前列妇人月闭等，暂不宽取。",
}

# 上游原称相同或同一表现的部位、程度已明给。这里只向检索目标投影。
ALTERNATIVES = [
    ("!小便利","小便不利","SH05B.44@1","按既有有号键 -24082 明记小便不利。未问小便利不成立此项。"),
    ("按之心下坚","心下坚","JG17B.18@1","取按诊所得的心下坚，不将按诊位置移至腹中其他处。"),
    ("头痛恶寒","头痛","WB01F.2@1","保留这组兼见，取其中明给的头痛。"),
    ("腹满痛","腹满","SH08E.28@1","取腹满兼痛中的腹满，不由腹满反推有痛。"),
    ("腹满痛","腹痛","SH08E.28@1","取腹部的痛感，不增加急痛或坚痛程度。"),
    ("渴欲饮水","口渴","SH08D.2@1","明给渴并欲饮，可查止渴。单给欲饮水不足。"),
    ("口渴甚","口渴","WB01D.2@1","保留原来的程度，本问只取有渴。"),
    ("午后身热","身热","WB01F.2@1","限原诊承认午后身热这一记录；未推出整日持续发热。"),
    ("咳逆 上气","咳逆上气","JG07.16@1","在同一人同次同一发作中同时明给咳逆和上气，按本条合读。"),
    ("下利 便脓血","下利脓血","SH11B.22@1","两项必须同指本次下利的便状，不能取另一次便血。"),
]
TRIALS = [
    ("呕","呕吐","SH06B.55@7","按既有 2971 键中呕、呕吐同读作试查，若仅欲呕、干呕或吐法史则不适用。"),
    ("心烦","烦","SH06C.3@1","既有 35507 与 7142 分列。只试把心烦中本人所述烦意拿来同查，未承诺两者等同。"),
    ("发热","身热","SH12B.44@1","试设本次发热有同义的身热证据，原有 34120 与 3848 分列。只有发热不能自动取身热。"),
]
GAPS = [
    ("咳","SH11B.60@6","BC011.26@6","未见单列咳的主治。须辨咳逆及上气，不能从咳字补逆。"),
    ("呕","SH06B.55@7","BC121.7@8","未独列呕，呕吐和吐逆分列。"),
    ("干呕","SH09.5@2","BC121.7@8","干呕与确有呕吐分查。"),
    ("欲吐","SH06D.42@1","BC121.7@8","欲吐尚不足以认定已吐。"),
    ("发热","SH12B.44@1","BC090.16@5","身热、寒热、热证没有由发热直接恢复的通则。"),
    ("心烦","SH06C.3@1","BC216.10@8","心烦、烦、烦满、烦渴分列。"),
    ("失眠","WB02C.1@1","BC079.20@13","少卧在苦菜久服后列作功效，不是以失眠为主治。"),
    ("汗出","SH06B.15@2","BC181.38@8","单见汗出未定当止汗，卫矛条还有人群和相邻病候的范围问题。"),
    ("无汗","SH05B.44@1","BC121.17@10","无汗不直接取发表出汗。"),
    ("小便利","SH08E.25@10","BC090.32@7","本次排尿通利不能直接视作赤石脂条的小便利主治。"),
    ("项强","SH07A.6@7","BC346.24@9","原文有皆宜摩之，未直接列入一般组方。"),
]


def catalog():
    d = material()
    index=defaultdict(list)
    for s in d["subjects"]:
        for key in s["refs"]:
            item=d["items"][key]
            p=item["formal"]["predicate"]
            if p in ("indication","effect"):
                index[p,item["object"]].append(key)
    rules, trial, evidence = [], [], {}
    base = {}
    def term(word):
        (predicate, _), = [k for k in index if k[1]==word]
        refs = [k for k in index[predicate,word] if k not in HOLD]
        if not refs:
            raise ValueError(word)
        if predicate=="indication":
            reason=f"按原分项主治“{word}”整项检索，未赋予药物作用方向。"
        else:
            (action,target), = {(d["items"][k]["formal"]["args"]["action"],
                                 d["items"][k]["formal"]["args"]["target"]) for k in refs}
            reason=f"依功效原分项查动作“{action}”及对象“{target}”，未改列为主治。"
        for k in refs:
            row=d["items"][k]
            args=row["formal"]["args"]
            evidence[k]=dict(subject=args["bearer"], scope=args["scope"], conditions=row["conditions"],
                             unless=row["unless"], time=row["time"], line=row["line"], quote=row["quote"])
        return dict(predicate=predicate, object=word, refs=refs, reason=reason)

    for label,src,words,note in READINGS:
        base[label]=dict(needs=[label],goal=label,terms=[term(w) for w in words.split()],
                         sources=src.split(),note=note)
    base["下利脓血"]=dict(needs=["下利脓血"],goal="下利脓血",terms=[term("下利脓血")],
                          sources=["SH11B.22@1"],note="按下利兼便脓血的完整表现检索。")
    base["腹中痛"]["goal"]="腹痛"
    base["咽中痛"]["goal"]="咽痛"
    base["渴"]["goal"]="口渴"
    for label,row in base.items():
        rules.append(dict(id=row["sources"][0]+"/"+label, **row))
    for group, dest in ((ALTERNATIVES,rules),(TRIALS,trial)):
        for given,goal,src,note in group:
            row=base[goal]
            dest.append(dict(id=src+"/"+given.replace(" ","+")+"/"+goal,needs=given.split(),
                goal=row["goal"],terms=row["terms"],sources=list(dict.fromkeys([src]+row["sources"])),note=note))
    gaps = [dict(fact=x,source=src,near=k,reason=why) for x,src,k,why in GAPS]
    wanted = {src for r in rules+trial for src in r["sources"]} | {g["source"] for g in gaps}
    return dict(rules=rules,trials=trial,gaps=gaps,sources=source_map(wanted),
                evidence=evidence,held=HOLD)


def read():
    return json.loads(TARGETS.read_text(encoding="utf-8"))


def opposite(value):
    return value[1:] if value.startswith("!") else "!"+value


def query(req):
    """返回本次允许查哪些分项。作汤等条件仍随各自部位保留。"""
    d=read()
    facts=req.get("facts",[])
    trials=req.get("trials",[])
    if any(not isinstance(xs,list) or not all(isinstance(x,str) and x and x!="!" for x in xs)
           for xs in (facts,trials)):
        raise ValueError("facts 和 trials 须为文字数组")
    facts=set(facts)
    if not set(trials)<={r["id"] for r in d["trials"]}:
        raise ValueError("试读不在表内")
    if facts.intersection(map(opposite,facts)):
        return dict(status="相抵",goals={})
    goals={}
    for rule in d["rules"]+[r for r in d["trials"] if r["id"] in trials]:
        if not facts.issuperset(rule["needs"]):
            continue
        result=goals.setdefault(rule["goal"],dict(rules=[],refs={}))
        result["rules"].append(rule["id"])
        for term in rule["terms"]:
            for ref in term["refs"]:
                result["refs"][ref]=dict(d["evidence"][ref],predicate=term["predicate"],object=term["object"])
    gaps=[g for g in d["gaps"] if g["fact"] in facts and not any(
        r["id"] in trials and g["fact"] in r["needs"] for r in d["trials"])]
    return dict(goals=goals,gaps=gaps)


class TargetTests(unittest.TestCase):
    def test_original(self):
        d=read()
        self.assertEqual(d,catalog())
        self.assertEqual(len(d["rules"]),len({r["id"] for r in d["rules"]}))
        self.assertEqual(len(d["sources"]),58)
        # 逐处核底本、主体、语气和动作对象，不能用所在药条的标题替代部位。
        m=material()
        owner={k:s["key"] for s in m["subjects"] for k in s["refs"]}
        for key,ref in d["evidence"].items():
            row=m["items"][key]
            f=row["formal"]
            n,scope,bearer=owner[key]
            self.assertEqual([scope,bearer],[ref["scope"],ref["subject"]])
            self.assertEqual([scope,bearer],[f["args"]["scope"],f["args"]["bearer"]])
            self.assertEqual(m["entries"][str(n)]["text"],corpus("corpus/神农本草经.txt")[ref["line"]-1])
            self.assertIn(ref["quote"],m["entries"][str(n)]["text"])
            self.assertEqual(f["strength"],"actual")
            self.assertTrue(row["laws"])
            self.assertEqual(f["when"],["and",*ref["conditions"]])
            self.assertEqual(f["unless"],["or",*ref["unless"]])
            self.assertEqual(f["args"]["direction"],"forward")
            self.assertEqual(f["object"][1],row["object"])
            if f["predicate"]=="effect":
                self.assertEqual(f["args"]["action"]+f["args"]["target"],row["object"])
            else:
                self.assertEqual(f["predicate"],"indication")
                self.assertEqual(f["args"]["indication"],row["object"])

    def test_index(self):
        d=read()
        refs=set()
        for rule in d["rules"]+d["trials"]:
            for term in rule["terms"]:
                actual=set(term["refs"])
                expected={k for k,v in material()["items"].items() if
                          v.get("formal",{}).get("predicate")==term["predicate"] and
                          v["object"]==term["object"] and k not in d["held"]}
                self.assertEqual(expected,actual)
                refs.update(actual)
        self.assertEqual(refs,d["evidence"].keys())
        self.assertTrue(refs.isdisjoint(d["held"]))
        self.assertTrue(d["held"].keys()<=material()["items"].keys())
        self.assertTrue(all(g["near"] in material()["items"] for g in d["gaps"]))

    def test_needs(self):
        d=read()
        def active(r,xs):
            return r["id"] in query(dict(facts=xs))["goals"].get(r["goal"],{}).get("rules",[])
        for r in d["rules"]:
            self.assertTrue(active(r,r["needs"]),r)
            for x in r["needs"]:
                sub=[y for y in r["needs"] if y!=x]
                self.assertFalse(active(r,sub))
                self.assertFalse(active(r,sub+[opposite(x)]))
        self.assertEqual(query(dict(facts=["咽痛","!咽痛"]))["status"],"相抵")
        for r in d["trials"]:
            self.assertFalse(query(dict(facts=r["needs"]))["goals"])
            self.assertIn(r["goal"],query(dict(facts=r["needs"],trials=[r["id"]]))["goals"])

    def test_scopes(self):
        def goals(*facts):
            return query(dict(facts=list(facts)))["goals"]
        self.assertFalse(goals("咳","发热","汗出","口苦","干呕","失眠","!口渴","小便利"))
        self.assertEqual(set(goals("腹满痛")),{"腹痛","腹满"})
        self.assertNotIn("烦渴",goals("烦","渴"))
        self.assertEqual(len(goals("渴","口渴")["口渴"]["refs"]),1)
        root=goals("渴")["口渴"]["refs"]["BC181.4@12"]
        self.assertEqual((root["subject"],root["scope"],root["conditions"]),("竹叶的根","part",["作汤"]))
        self.assertEqual(set(goals("咽痛")["咽痛"]["refs"]),{"BC241.27@9"})
        self.assertEqual(set(goals("头痛")["头痛"]["refs"]),
                         {"BC011.26@7","BC121.13@6","BC121.17@8","BC181.16@7"})
        self.assertEqual(len(goals("咳逆上气")["咳逆上气"]["refs"]),19)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write",action="store_true")
    parser.add_argument("--check",action="store_true")
    parser.add_argument("--facts",nargs="*")
    parser.add_argument("--trials",nargs="*",default=[])
    args=parser.parse_args()
    if args.write:
        TARGETS.write_text(json.dumps(catalog(),ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
    if args.check or args.write:
        suite=unittest.defaultTestLoader.loadTestsFromTestCase(TargetTests)
        if not unittest.TextTestRunner().run(suite).wasSuccessful():
            raise SystemExit(1)
        d=read()
        print(len(d["rules"]),"支",len({x["goal"] for x in d["rules"]}),"个目标",
              len(d["evidence"]),"个本草分项",dict(Counter(x["scope"] for x in d["evidence"].values())))
    if args.facts is not None:
        print(json.dumps(query(dict(facts=args.facts,trials=args.trials)),ensure_ascii=False,indent=2))


if __name__=="__main__":
    main()
