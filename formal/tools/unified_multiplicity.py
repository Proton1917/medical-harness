"""按底本重建脉诊交集，用有据联合原表和另加对应的试表逐项比较。"""
from argparse import ArgumentParser
from collections import Counter
from itertools import product
from pathlib import Path
import re

from global_document import load
from global_ledger import require
from global_named import joined
from unified_classification import DATA, TOPIC, Tests, bridge, mapping, run
from unified_exams import replay, subsets


def texts():
    books = Path(__file__).resolve().parents[2] / "corpus"
    huang, nan, shang = [(books / (n + ".txt")).read_text(encoding="utf8").splitlines()
                         for n in ("黄帝内经", "难经", "伤寒杂病论")]
    keys = {}
    paragraphs = re.split(r"([心肺肝脾腎])脈急甚", huang[2178])[1:]
    require(paragraphs[::2] == list("心肺肝脾腎"), "灵枢脏次")
    for organ, s in zip(paragraphs[::2], paragraphs[1::2]):
        terms = re.split(r"(微[急緩大小滑濇]|[急緩大小滑濇]甚)(?:者)?為", "急甚" + s)
        require(len(terms) == 25 and not terms[0], (organ, terms))
        for word, value in zip(terms[1::2], terms[2::2]):
            keys[organ, word] = value.rstrip("。，")
    origins = {("心", m): y for m, y in
               re.findall(r"心脈([急緩大濇沉微甚]{2})者，([^；。]+)", nan[48])}
    require(len(origins) == 10 and len(keys) == 60, "脉数")
    both = keys.keys() & origins.keys()
    require(both == {("心", w) for m in "急緩大濇" for w in ("微"+m, m+"甚")}, both)
    whole = [(keys.get(k), origins.get(k)) for k in keys.keys() | origins.keys()]
    repeats = {v: c for v, c in Counter(keys.values()).items() if c > 1}
    require(repeats == {"消癉": 5, "瘛瘲": 2} and len(set(whole)) == 58, repeats)
    print("整条病形", len(keys), "十变", len(origins), "共同", len(both),
          "合计条件", len(whole), "整答", len(set(whole)), "重见", repeats)

    groups = ("足厥陰足少陽手太陽手少陰", "手心主手少陽足太陰足陽明", "手太陰手陽明足少陰足太陽")
    band = {v[i:i+3]: j for j, v in enumerate(groups) for i in range(0, 12, 3)}
    require(all(fragment in nan[117] for fragment in
                ("手太陰、陽明金也，足少陰、太陽水也", "足厥陰、少陽木也，生手太陽、少陰火",
                 "手心主、少陽火，生足太陰、陽明土")), "十八难经部")
    ending = re.findall(r"在([手足]..)", huang[2220].split("人迎與")[0])
    scales = [re.findall(r"在([手足]..)", s.split("盛則")[0]) for s in huang[2602:2604]]
    require(ending == scales[0] + scales[1] and set(ending) == set(band), "终始、禁服")
    marked = []
    tested = []
    for i, s in enumerate(huang[2235:2247], 2236):
        name = re.search(r"[手足]..", s)[0]
        if name == "手厥陰":
            require(s.startswith("心主手厥陰心包絡之脈"), i)
            name = "手心主"
        sample = re.search(r"盛者(人迎|寸口)大([一再三])倍於(人迎|寸口)", s)
        require(sample and sample[1] != sample[3], i)
        point, level, hand = int(sample[1] == "寸口"), "一再三".index(sample[2]), int(name[0] == "手")
        require(scales[point][level*2+hand] == name and band[name] == (hand-level) % 3, i)
        tested.append((point, level, hand, band[name]))
        moving, generated = re.split("是主.{1,2}所生病者，", s.split("是動則病")[1])
        for label, phrase in (("是动", moving), ("所生", generated.split("。")[0])):
            if "心痛" in re.split("[，。]", phrase):
                marked.append((i, name, label))
    require(marked == [(2240,"手少陰","是动"), (2243,"足少陰","所生"), (2244,"手心主","所生")], marked)
    good = [c for c in subsets(range(4)) if len({tuple(t[j] for j in c) for t in tested}) == 12]
    minimal = [c for c in good if not any(s < c for s in good)]
    require(len(good) == 4 and len(minimal) == 3 and all(0 in c for c in minimal), minimal)
    print("十二经与经脉篇", len(tested), "心痛", marked, "充分列组", len(good), "极小组", minimal)
    require("左得之，病則在左" in nan[131] and "左盛則右病，右盛則左病" in huang[1279] and
            "左為左，右為右" in huang[2613] and "其入深，內搏於骨" in huang[2814] and
            "寸口、關上、尺中三處，大小、浮沈、遲數同等" in shang[43] and
            "人迎與寸口氣小大等者，病難已" in huang[2609] and
            "其寸口之脈與人迎之脈小大等，及其浮沉等者，病難已也" in huang[2794] and
            "按之至骨，脈氣少者" in huang[349], "诊法对照")


def trial(g):
    program = g["program"]
    atoms, laws = list(program["atoms"]), list(program["laws"])
    active = set(g["profiles"]["joint"]["active"])
    tests, expected = Tests(), {}

    def read(j, key):
        body, head, _, refs = laws[j]
        require(j in active and refs.get(key, 0) & 4, (j, key))
        return set(body), head

    def extra(term):
        atoms.append(["trial","Multiplicity",term])
        return len(atoms)-1

    def ask(label, facts, targets, base, mapped=None):
        tests.ask(label, facts | {TOPIC}, targets)
        expected[label] = (base, base if mapped is None else mapped)

    flags = {extra(k) for k in ("同一人同病", "同时段", "同取法", "一至三等级相应")}
    wrist, into = extra("就此配脉寸口同脉口"), extra("病位按同名经查十八难分部")
    sections = [extra(k+"部所属") for k in "上中下"]
    seen = [extra("独立所记"+k+"部") for k in "上中下"]
    unique = extra("已对齐且只许所记一部")
    for b in range(3):
        for other in range(3):
            if b != other:
                laws.append(bridge({unique,seen[b],sections[other]},0,f"unique/{b}/{other}"))
    # 按十八难本句次序从有据联合旧表取经名，分组另依旧题 NJ16.sections。
    bands = {}
    for b, indices in enumerate(((8,9,11,12),(15,16,18,19),(1,2,3,4))):
        for idx in indices:
            _, out = read(22576+idx, f"NJ16.19@{idx}")
            bands[atoms[out][2]] = b
    require(len(bands)==12, bands)
    for site, level in product(range(2), range(3)):
        act = flags | ({wrist} if site else set())
        sn = 1+site*4+level
        sw, coarse = read(1454+sn, f"SW08.41@{sn}")
        both = []
        for hand in range(2):
            rank = 2*level+hand+1
            i = rank + site*8
            ls, fine = read(14510+i, f"LS08.9@{i}")
            jf, local = read((18795,18821)[site]+rank, f"LS47.{26+site}@{rank}")
            loc = atoms[fine][4]
            b = bands[loc]
            require(loc == atoms[local][4] and b == (hand-level) % 3 and
                    (loc[1:] if loc != "手心主" else "厥阴") == atoms[coarse][4], loc)
            scale, = [i for i in jf if atoms[abs(i)][0]=="observed"]
            event, = [i for i in ls if atoms[abs(i)][0]=="scope"]
            agitation, = [i for i in jf if atoms[abs(i)][0]=="observed_on"]
            calibrated, = ls-{event}
            require((agitation>0)==(calibrated>0)==bool(hand) and
                    (agitation==calibrated)==(site==0), loc)
            if hand == 0:
                for atom in sorted(sw | {event}):
                    laws.append(bridge(act | {scale,2132}, atom, f"level/{site}/{level}/{atom}"))
            if site:
                laws.append(bridge(act | {agitation,scale,2132}, calibrated, f"wrist/{rank}"))
            laws.append(bridge({into,fine},sections[b],"band/"+loc))
            both.append((jf,agitation,local,fine,sections[b]))
        for h, (jf,a,local,fine,b) in enumerate(both):
            targets = (local,coarse,fine,b,both[1-h][4])
            for guard in [None,*sorted(act | {into})]:
                facts = (jf | act | {into}) - {guard}
                ans = "是是是是?" if guard is None else ("是是是??" if guard==into else "是????")
                ask(("等级",site,level,h,guard),facts,targets,"是????",ans)
        ask(("未记躁",site,level), (both[0][0]-{both[0][1]}) | act | {into},
            (coarse,both[0][3],both[1][3],both[0][4],both[1][4]),"?????","是????")

        # 两种躁值分支逐一检验。没有正负断言的开放记录另查，不能以未记补不躁。
        missing = (both[0][0]-{both[0][1]}) | act | {into,unique}
        for b in range(3):
            e = missing | {seen[b]}
            direct = [i for i in range(2) if both[i][4] == sections[b]]
            if direct:
                ask(("部别补证",site,level,b),e,(both[1][1],),"?","是" if direct==[1] else "非")
            else:
                ask(("部别未补全",site,level,b),e,(),"")
            for h in range(2):
                ask(("部别分支",site,level,b,h),e|{both[h][1]},(),"","" if h in direct else "冲突")
    marks = Counter()
    for j in range(13779,13841):
        key, = laws[j][3]
        need, head = read(j,key)
        o = next(i for i in need if atoms[i][0]=="observed_on")
        organ = atoms[o][1][1]
        marks[organ,atoms[o][2]] += 1
        require(key.startswith("LS04.7@") and atoms[head][2] == organ, key)
        ask(("病形",j),need,(head,),"是")
        for v in need:
            ask(("病形撤",j,v),need-{v},(head,),"?")
    require(len(marks)==60 and marks["脾脉","微急"]==3 and
            not any(f"NJ08.9@{i}" in laws[j][3] for j in active for i in range(2,12)),
            "全表六十键、十变设例地位")
    # 同一病例可以补足两处比较，规则语气不同，只查实际生效的三项判断。
    rows = [read(23711,"SH01.22@2"),read(18905,"LS47.31@14"),read(20915,"LS74.5@1")]
    for cols in subsets(range(3)):
        given = set().union(*(rows[i][0] for i in cols))
        ask(("同等",tuple(sorted(cols))),given,[x[1] for x in rows],
            "".join("是" if needs <= given | {TOPIC} else "?" for needs,_ in rows))

    first, frm = read(22612,"NJ16.23@1")
    second, snd = read(22615,"NJ16.25@1")
    ask(("右胁明给",),{32319},(frm,snd),"??")
    ask(("右胁题域",),first,(frm,snd),"是?")
    ask(("不得肺脉",),second,(frm,snd),"?是")
    ask(("两语域",),first|second,(frm,snd),"是是")
    same_exam = extra("肺脉结确为同诊实得肺脉")
    require(second == {-32238,32319,32325} and atoms[32238]==["observed","得肺脉"],second)
    laws.append(bridge({same_exam,frm},32238,"lung"))
    for remove in [None,*sorted(first|{-32238,same_exam})]:
        ask(("同诊肺脉",remove),(first|second|{same_exam})-{remove},(),"","冲突" if remove is None else "")
    # 以有据同病、同时、病位唯一作为额外解释，检验每一项撤去。
    single = {extra(k) for k in ("同次", "同处之病", "病侧至多一个")}
    for sex,side in product(range(2),repeat=2):
        slot = 3+4*sex+side
        nr, nr_out = read(22634+slot, f"NJ19.5@{slot}")
        sr, sr_out = read(6128+side, f"SW63.6@{1+side}")
        other, _ = read(6129-side, f"SW63.6@{2-side}")
        require(atoms[nr_out][4]=="左右"[side] and atoms[sr_out][3]=="右左"[side]+"病",slot)
        laws.append(bridge(single|{nr_out,sr_out},0,f"side/{sex}/{side}"))
        for remove in [None,*sorted(single|nr|sr)]:
            ask(("左右",sex,side,remove),(single|nr|sr)-{remove},(),"","冲突" if remove is None else "")
        ask(("异侧",sex,side),single|nr|other,(),"")
    return dict(program,atoms=atoms),dict(program,atoms=atoms,laws=laws),tests,expected


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true")
    parser.add_argument("--detail", action="store_true")
    args=parser.parse_args()
    texts()
    g=joined(load(DATA)["global"])
    fixed,shared=mapping(g,False)
    base,changed,tests,expected=trial(g)
    blocks=[]
    for i,p in enumerate((base,changed)):
        b=run(p,fixed,shared,list(tests.index),("有据联合","另加对应")[i])
        blocks.append(b)
        results=tests.read(b,args.detail)
        for label,values in expected.items():
            require(results[label]==values[i],(label,results[label],values[i]))
        print("分组",Counter(k[0] for k in results),"基础矛盾",sum(x=="冲突" for x in results.values()))
    if args.replay:
        replay(blocks)


if __name__ == "__main__":
    main()
