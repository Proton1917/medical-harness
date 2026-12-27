"""复核《伤寒论》三处回指和《金匮》两处缺方。段号依项目原有中医笈成摘本。
对读号是人工指定的平行位置，不是同义判定。主程序不联网、不写入。
"""
import argparse
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import re

from global_document import load
from global_ledger import require
from global_named import joined
from global_solver_trials import _solve
from global_witness import expand

ROOT = Path(__file__).resolve().parents[2]
# 负数表示没有现成条号的底本行，零表示本对照未立对应。
# 《脉经》卷七第三、四、八。同一条内的两个独立对应片段见下方郭书及〔76〕。
THIRD = {
 846:[48,75,76,203,211],847:[259,89],848:[20,25,26],849:[29],850:[57],851:[62],852:[63],
 853:[64],854:[65],855:[66,68,70],856:[71],857:[72],858:[73],859:[82],860:[157],
 861:[165],862:[248],863:[353],864:[-1369],
}
FOURTH = {866:[120],867:[121],868:[324],869:[330]}
EIGHTH = {
 904:[-51],905:[16,49,58,59,60],906:[93,98],907:[139],908:[140],909:[150,151,160],
 910:[194],911:[195],912:[244,380,391],913:[153,28],
 914:[45,61,67,69,76,79,77,123,137,147,161,162,164,168,212,219],
 915:[221],916:[228],917:[238],918:[250],919:[354],920:[21,22],921:[78],922:[79],923:[80],
 924:[91],925:[103,104,105,107,118],926:[134,149,156,158,159],927:[163,249,257,258],928:[279,357,359],
}

# 《金匮玉函经》第十九，自第726段起，列主对照号。第797、784段各有两条对照。
# 只取与脉经第八的交集，不藉此表穷尽玉函全篇。
JA = [
 76,75,75,0,48,203,59,122,89,259,211,57,164,0,25,26,20,254,62,82,65,64,66,68,70,71,248,29,157,147,233,
 58,380,67,69,76,79,160,161,250,267,391,60,77,61,354,93,45,146,-1369,153,0,137,219,159,80,149,98,257,49,221,63,-51,249,359,168,212,123,43,134,140,21,34,279,15,139,163,162,0,103,107,104,105,149,228,238,194,195,0,0,91,241,0,118,
]

# 《仲景伤寒补亡论》卷九、十一，自698、859段起，第904段并见〔21〕〔22〕。
NINE = [48,75,75,76,203,211,259,89,20,25,26,29,29,57,62,63,64,65,66,68,70,71,72,73,82,157,165,233,248,353,254,-1369]
ELEVEN = [-51,-55,16,49,58,59,60,90,93,98,139,140,150,151,160,194,195,0,244,273,380,391,153,23,28,45,61,67,69,76,77,123,137,147,161,164,168,212,219,221,238,228,250,354,15,21,34,43,56,78,79,80,91,103,104,105,107,118,134,149,156,158,159,163,162,257,258,279,357,359]

# 《千金翼方》卷十第五，限定于前述三表共有的条号。第4230段同见〔60〕〔77〕。
YI = {4186:59,4215:58,4216:67,4219:69,4222:76,4227:79,4230:60,4231:61,4234:93,4235:80,
      4238:49,4242:168,4243:212}
# 《金匮悬解》《高注金匮要略》《金匮方歌括》《曹氏伤寒金匮发微合刊》。
# 仅比较拟议大类，不从“加干姜”推定剂量。
PAIRS = ((0,2), (1,0), (1,3), (2,1))


def references():
    m = {j: i for i, row in EIGHTH.items() for j in row}
    y = {j: i for i, j in enumerate(JA, 726) if j}
    y.update({22:797, 258:784})
    b = {j: i for i, j in enumerate(ELEVEN, 859) if j}
    b[22] = 904
    q = {j: i for i, j in YI.items()}
    q[77] = 4230
    return m, y, b, q


def witnesses(domain, fixed):
    """逐一省三位。交集和并集同时给出必选与可选，不能只数排列。"""
    forced, possible, seen = set(domain), set(), 0
    for skip in combinations(sorted(domain - fixed), 3):
        chosen = domain.difference(skip)
        require(len(chosen) == 48 and fixed <= chosen, "四十八证")
        forced &= chosen
        possible |= chosen
        seen += 1
    require(forced == fixed and possible == domain, "候选未逐位可变")
    return seen


def scope(g, sh):
    def domain(key):
        return {int(sh[k]["clause"]) for k in g["history"]["headers"][key]["candidate_passages"]}

    all_scope, sun, six = map(domain, ("SH17.4@3", "SH17.6@3", "SH22.3@3"))
    require((all_scope, sun, six) == tuple(set(range(1, n + 1)) for n in [398,178,381]), "回指边界")
    first = NINE[:-1]
    require(len(first) == 31 and set(first) <= all_scope and len(set(first)) == 29 and
            {k for k, v in Counter(first).items() if v == 2} == {29, 75}, "汗后前列")
    require(set(first) - set(sum(THIRD.values(), [])) == {233,254}, "脉经汗后对照")
    m, y, b, q = references()
    triple = set(m) & y.keys() & b.keys() & six
    fixed = set(q)
    require(len(m.keys() & six) == 61 and len(m.keys() & y.keys() & six) == 52 and
            len(triple) == 51 and len(fixed) == 14 and fixed <= triple and
            set(first) & triple == set(first) & fixed == {76}, "四十八证对照域")
    require(set(sum(FOURTH.values(), [])) & sun == {120,121}, "不可吐篇")
    counts = witnesses(triple, set()), witnesses(triple, fixed)
    require(counts == (20825,7770), "省三位")
    print("汗后段数、条数、与四十八证同号", len(first), len(set(first)), sorted(set(first) & triple))
    print("四十八证三书候选、加翼方锚、两域取法", len(triple), len(fixed), counts)
    print("未加锚时不许重号的取法", sum(76 in x for x in combinations(triple, 3)))
    return triple


def check_sources(clauses, triple, show):
    """从项目原有的本地摘本逐段检查上下文。短串只作定位，标点差不影响定位。"""
    cache = ROOT / "formal" / ".lake" / "tmp"

    def read(folder, title):
        return [""] + (cache / folder / (title + ".txt")).read_text(encoding="utf-8").splitlines()

    def locate(lines, index, needle):
        require(needle in lines[index], (index, needle))

    m = read("SH", "脈經")
    y = read("library", "金匱玉函經")
    b = read("mainResume", "仲景傷寒補亡論")
    q = read("SH", "千金翼方")
    for src, idx, phrase in [
        (m,845,"病發汗以後證第三"),(m,865,"病不可吐證第四"),(m,903,"病發汗吐下以後證第八"),
        (b,697,"汗後四十四條"),(b,729,"發汗多。亡陽譫語者。不可下。與柴胡桂枝湯"),
        (b,730,"問曰。古所謂陰陽交者"),(b,718,"仍二證通為一"),(b,858,"發汗吐下後七十三條"),
        (b,904,"本論二證脈經合為一"),(b,890,"此一論當分作二證"),
        (q,4182,"三十證，方一十五首"),(q,4183,"水藥不得入口"),(q,4222,"虛煩不得眠"),
        (m,869,"諸四逆厥者，不可吐之，虛家亦然。"),(m,885,"諸四逆厥者，不可下之，虛家亦然。"),
        (y,466,"諸四逆厥者，不可下之，虛家亦然。"),(y,623,"諸四逆厥者，不可吐之，虛家亦然。"),
        (y,654,"諸四逆厥者，不可下之，虛家亦然。"),(q,3986,"諸四逆厥者，不可下之，虛家亦然。"),
        (m,873,"胸有寒，當吐之"),(y,627,"胸有寒，當吐之"),(b,752,"胸有寒。當吐之"),
        (b,709,"少與調胃承氣湯"),(b,710,"若重發汗。復加燒針者"),
        (b,699,"未持脈時"),(b,700,"飲水多。必喘"),(b,701,"水藥不得入口"),
        (b,888,"虛煩不得眠"),(y,726,"水藥不得入口"),(y,761,"虛煩不得眠")]:
        locate(src, idx, phrase)
    require(b[698].startswith("仲景曰") and all(s.startswith("又曰") for s in b[699:730]), "郭书分段")

    def anchor(k, src, i):
        # 同一处的局部文字见证。删去标点只供检索，不替换原句。
        a, t = (re.sub("[^一-龥]", "", row) for row in (clauses[k], src[i]))
        label = next((a[z:z+n] for n in range(10, 2, -1) for z in range(len(a)-n+1)
                      if a[z:z+n] in t), None)
        require(label, (k, i))
        return f"{i} {label}"

    for i,k in enumerate(NINE[:-1],698):
        label = anchor(k,b,i)
        if show:
            print("汗后", k, label)
    for g in (THIRD, FOURTH, EIGHTH):
        for i, ks in g.items():
            for k in ks:
                if k > 0:
                    anchor(k,m,i)
    sources = list(zip((m,y,b,q), references()))
    for k in sorted(triple):
        parts = [anchor(k, src, ref[k]) if k in ref else "—" for src,ref in sources]
        if show:
            print("汗吐下后", k, *parts)
    for folder, title, quotes in [
        ("library", "金匱懸解", [(800,"原方缺載，取《傷寒》麻杏石甘湯補"), (1912,"阿膠　乾薑"), (1913,"原方闕載")]),
        ("library", "高註金匱要略", [(727,"麻黃（四兩）　杏仁（五十個）　甘草（二兩炙）"),
                            (728,"或後賢之所綴補者乎"), (1136,"或姜字為艾字之訛耶。今從之。")]),
        ("mainResume", "金匱方歌括", [(781,"而余以為其即麻黃、杏仁、甘草三味。"),
                              (1239,"大約膠薑湯。即生薑、阿膠二味也。"), (1239,"大棗四枚")]),
        ("mainResume", "曹氏傷寒金匱發微合刊", [(2013,"竊意可用風濕證之麻杏甘薏湯"),
                       (2512,"即膠艾湯加乾薑，見《千金方》。"), (2397,"乾地黃（六兩）")]),
        ("mainResume","備急千金要方", [(698,"乾地黃（四兩）"), (12366,"乾薑（各二兩）"),
                                 (12368,"大膠艾湯"), (12370,"乾薑（一兩）")]),
        ("SH","千金翼方", [(7513,"乾薑　芎藭　甘草（炙，各二兩）"),(7514,"《千金》一方只四味")]),
        ("mainResume","外臺秘要", [(13246,"千金翼膠艾湯"),(13247,"乾薑　當歸　甘草（炙）　芎藭（各二兩）")])]:
        lines = read(folder, title)
        for i, phrase in quotes:
            locate(lines, i, phrase)
    print("平行段、方注和剂量对照通过")


def author_pairs(g):
    family = g["open_models"]["product"]
    require(family["coordinates"][2:4] == ["JG.2428.reading","JG.2947.reading"], "缺方坐标")
    counts = Counter(r[2:4] for r in product(*family["allowed"]))
    require(set(counts) == set(product(range(3), range(4))) and set(counts.values()) == {10080} and
            len(set(PAIRS)) == 4 and set(x for x,_ in PAIRS) == {0,1,2} and
            set(y for _,y in PAIRS) == {0,1,2,3}, "书内配对")
    print("四书同源拟方大类保留行", sum(counts[p] for p in PAIRS))


def guards(g):
    p = g["program"]
    active = g["profiles"]["joint"]["active"]
    fixed = set(g["joint_witness"]["profiles"]["joint"]["common_model"]["common"]) | {2503}
    rows = [(26533,), (26553,), (26554,), (26533,26553), (26533,26554), (27770,), (27771,),
            (27770,27771), (27789,), (27770,27789)]
    inputs = [sorted(fixed.union(*(set(p["laws"][j][0]) for j in js))) for js in rows]
    result = _solve(p,active,inputs)
    require([e["input"] for e in result["bad"]] == [7] and
            set(result["bad"][0]["derivation"]) == {27770,27771} and
            result["bad"][0]["reason"] == [["denial",53704]], "原表冲突范围")
    require(p["atoms"][37739] == ["advised","prescribe","瓜蒂散"] and
            p["atoms"][37763] == ["forbidden","act","给与"] and
            p["atoms"][38702] == ["forbidden","act","吐"] and
            p["atoms"][37765] == ["scope","虚家"], "试验作用域")
    # 两条额外试设只试这组输入，非正式读法。虚家另采平行篇的禁吐。
    extra = [ [[37739,37763,37741],0,"integrity",{}], [[37765],38702,"direct",{}] ]
    # 复核规定列可接入。只有虚家一列要增补禁吐，禁吐只进入两条禁配。
    ids, _, original = expand(g, "joint")
    require(len(ids) == 10134 and [j for j in active if 38702 in p["laws"][j][0]] == [53704,53705]
            and 38702 not in g["instantiation"]["shared_atoms"], "虚家试验影响范围")
    require(not any(38702 in pair for opt in p["options"] for pair in opt["members"])
            and all(opt["trigger"] != 38702 for opt in p["options"]), "禁吐涉及析取")
    touched = []
    for col, model in zip(ids, original["model"]):
        truth = set(model)
        require(not set(extra[0][0]) <= truth, "原规定列已违方禁")
        if 37765 in truth:
            touched.append(col)
            require(not truth & {-38702,37738,12777}, ("虚家原列受阻",col))
    require(touched == [11947], "虚家列")
    for picks, expected in [([], [7]), ([0], [3,4,7]), ([1], [4,7,9]), ([0,1], [3,4,7,9])]:
        p2 = dict(p, laws=p["laws"]+[extra[i] for i in picks])
        tested = active + list(range(len(p["laws"]),len(p2["laws"])))
        # 虚家另禁吐时，〔166〕即使撤去制本67仍受阻。先剔除冗余条件再逐撤。
        cores = [set(inputs[i]) - ({37741} if i == 4 and 1 in picks else set()) for i in expected]
        release = [sorted(core - {x}) for core in cores for x in core - fixed]
        trial = _solve(p2, tested, inputs + [sorted(c) for c in cores] + release)
        blocked = expected + list(range(len(inputs),len(inputs)+len(cores)))
        require([e["input"] for e in trial["bad"]] == blocked, ("新增试设或逐撤失败",trial["bad"]))
        print("开关、十列受阻号及逐撤通过数",picks,expected,len(release))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--sources", action="store_true", help="另核本地留存的中医笈成摘本")
    parser.add_argument("--show", action="store_true", help="核摘本并列出平行位置及检索片段")
    args = parser.parse_args()
    doc = load(ROOT / "data" / "medical-harness.json")
    g = joined(doc["global"])
    sh = {r["key"]:r for r in doc["research"]["locations"] if r["batch"].startswith("SH")}
    lines = (ROOT / "corpus" / "伤寒杂病论.txt").read_text(encoding="utf-8").splitlines()
    clauses = {int(m[1]):line for line in lines if (m:=re.match(r"〔([0-9]+)〕",line))}
    require(len(clauses) == 398 and all(r["text"] == lines[r["line"]-1] for r in sh.values()), "宋本")
    triple = scope(g,sh)
    if args.sources or args.show:
        check_sources(clauses, triple, args.show)
    author_pairs(g)
    guards(g)


if __name__ == "__main__":
    main()
