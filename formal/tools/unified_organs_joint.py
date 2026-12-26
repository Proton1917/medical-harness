"""从项目底本独立取脏名、官职、经名、标本、日干、味与五行，核对联合模型。"""
from collections import Counter, defaultdict
from itertools import product
import os
import re
import subprocess

from unified_courses import CORPUS, FORMAL, NORMAL, nanjing, quoted, require, sequence

ORGANS = "肝心脾肺腎"
TASTES = "酸苦甘辛鹹"
PHASES = "木火土金水"
YIN = ["足厥陰", "手少陰", "足太陰", "手太陰", "足少陰", "手心主"]
SLOTS = range(5)


def check_decoders(rows):
    """每个问题按味索引。若某个函数能多保留一格，将严格包含原范围。"""
    all_masks, bijective = set(), set()
    for f in product(SLOTS, repeat=5):
        mask = frozenset((r, t) for r, col in enumerate(rows) for t, v in col.items() if f[t] == v)
        all_masks.add(mask)
        if len(set(f)) == 5:
            bijective.add(mask)
    for masks, expected in [(all_masks, {8: 16, 9: 8, 10: 16, 11: 8}),
                             (bijective, {6: 3, 7: 6, 8: 4, 9: 5, 10: 1, 11: 1})]:
        result = Counter(len(s) for s in masks if not any(s < t for t in masks))
        require(result == expected, result)
        print("五味单值" if masks is all_masks else "五味双射", "极大范围", sum(result.values()),
              "按格数", sorted(result.items()))


def main():
    nj, sw = [(CORPUS / (n + ".txt")).read_text(encoding="utf8").splitlines()
              for n in ("难经", "黄帝内经")]
    source = (FORMAL / "MedicalHarness/Unified/OrganModel.lean").read_text(encoding="utf8")
    proofs = [source,
              "open MedicalHarness.Unified.OrganModel", "set_option maxRecDepth 4096"]

    def equal(expr, rhs):
        proofs.append(f"example : {expr} = {rhs} := by decide")

    # 三十四难、四十二难按各自条内的次序取词。肾由两枚合述，肝保留两种斤数。
    stores = dict(re.findall(r"([肝心脾肺腎])藏([^，。]+)", nj[207]))
    body = re.findall(r"([肝心脾肺腎])(?:有兩枚，)?重([^，]+).*?主藏(.)。", nj[248])
    duties = dict(re.findall(r"([肝心肺腎]|脾胃)者，[^，]+，(..)出焉", "".join(sw[167:169])))
    partners = {o: j for j, o in re.findall(r"([膽胃大小腸膀胱]+)者，([肝心脾肺腎])之府", nj[213])}
    require([x[1] for x in body] == ["四斤（或作「二斤」。）四兩", "十二兩", "二斤三兩",
                                 "三斤三兩", "一斤一兩"], body)
    require("".join(x[0] for x in body) == ORGANS, body)
    for i, (organ, _, kept) in enumerate(body):
        require(kept in stores[organ] and f"假令得{organ}脈" in nj[101+i], organ)
        equal(f"kept {i}", quoted(kept))
        equal(f"stores {i}", sequence(map(quoted, stores[organ].removesuffix("也").split("與"))))
        equal(f"partner {i}", quoted(partners[organ].translate(NORMAL).replace("膽", "胆")))
        duty = duties["脾胃" if organ == "脾" else organ].translate(
            str.maketrans("謀慮節強", "谋虑节强"))
        equal(f"MedicalHarness.Unified.BodyFunction.swDuties (office {i})", f'["{duty}出"]')

    over, child = nanjing(nj[309])
    names = ORGANS.translate(NORMAL)
    gen = [names.index(child[o]) for o in names]
    con = [names.index(over[o]) for o in names]
    require(all(con[con[con[i]]] == gen[i] for i in SLOTS), "所胜三步")
    first = {TASTES.index(t): ORGANS.index(o) for t, o in
             re.findall(r"穀味(.)，先走(.)", sw[2651])}
    banned = {ORGANS.index(o): TASTES.index(t)
              for o, t in re.findall(r"(.)病禁(.)", sw[2654])}
    edges = re.findall(r"(.)受氣於(.)，傳之於(.)，氣舍於(.)，至(.)而死", sw[412])
    require(len(first) == len(banned) == len(edges) == 5, "原表长度")
    tags = re.findall(r"([肝心脾肺腎])主(?:長夏|[春夏秋冬]).{0,14}其日(..)", "".join(sw[482:485]))
    require("".join(o for o, _ in tags) == ORGANS, tags)
    severe = dict(re.findall(r"([手足]..)氣絕，.*?(.日篤，.日死)", "".join(nj[156:161])))
    root = {s: (a, b) for s, a, b in
            re.findall(r"([手足]..)之本，在(.+?)，標在([^。，]+)", sw[2628])}
    require(len(root) == 12 and len(severe) == 5, (root, severe))
    for text in sw[2235:2247]:
        name = re.search(r"[手足]..", text)[0]
        if name == "手厥陰":
            name = "手心主"
        yang = str(name not in YIN).lower()
        g = "一再三".index(re.search(r"盛者(?:人迎|寸口)大([一再三])倍", text)[1])
        slot = f"({g},{str(name.startswith('手')).lower()})"
        equal(f"original {yang} {slot}", quoted(name))
        equal(f"ends {yang} {slot}", f"({quoted(root[name][0])},{quoted(root[name][1])})")
        equal(f"(entry {yang} {slot}).raw", quoted(text.split("，")[0]))
        equal(f"(entry {yang} {slot}).source", quoted(re.search(r"是主(..?)所生病者", text)[1]))
    groups = re.findall(r"([手足]..)、(..)([木火土金水])", nj[117])
    require(len(groups) == 6, groups)
    ordered = [(a if a in YIN else a[0]+b, PHASES.index(p)) for a,b,p in groups]
    require([x[1] for x in ordered] == [3,4,0,1,1,2], ordered)
    points = dict(re.findall(r"陰([井滎俞經合])([木火土金水])", nj[362]))
    require(len(points) == 5 and "虛者補其母，實者瀉其子" in nj[385], points)
    require("瀉手心主俞" in nj[429] and "補手心主井" in nj[429] and
            (points["俞"],points["井"]) == (PHASES[gen[1]],PHASES[gen.index(1)]), "心病母子")

    masks = [first, {}, {}, {}]
    questions = defaultdict(list)
    positions, tips = set(), set()
    for n, (name, phase) in enumerate(ordered):
        band = (2+n//2) % 3
        slot = f"(seat (some {phase}))" if name != "手心主" else "(seat none)"
        equal(f"original false {slot}", quoted(name))
        equal(f"strip ({slot},true)", str(band))
        equal(f"phase {slot}", str(phase))
        if name != "手心主":
            j = con.index(phase)
            require(first[banned[phase]] == j and
                    severe[name] == tags[j][1][0]+"日篤，"+tags[j][1][1]+"日死", name)
            require(edges[phase] == tuple(ORGANS[i] for i in
                    (phase,gen[phase],con[phase],gen.index(phase),j)), edges[phase])
            masks[1][banned[phase]] = j
        for direction in (True, False):
            word = "補" if direction else "寫"
            flavor = TASTES.index(re.search(r"(.)"+word+"之", sw[485+phase])[1])
            aim = gen.index(phase) if direction else gen[phase]
            d = str(direction).lower()
            equal(f"flavor ({phase},{d})", str(flavor))
            equal(f"recover {band} {aim}", f"some ({slot},{d})")
            masks[2 if direction else 3][flavor] = aim
            positions.add((band,aim))
            tips.add((root[name][0],flavor))
            if name != "手心主":
                questions[flavor,aim].append((phase,direction))
    missing = set(product(range(3), SLOTS)) - positions
    require(missing == {(b, first[banned[i]]) for b,i in enumerate([0,1,3])}, missing)
    require(len(positions) == len(tips) == 12 and len(questions) == 7, questions)
    require(all(len(row) == 5 for row in masks), masks)
    for r, row in enumerate(masks):
        equal(f"MedicalHarness.Unified.Mechanism.ring.map (Decoder.desired {r})",
              str([row[i] for i in SLOTS]))
    print("十二经与标本",len(root),"部与目标",len(positions),"缺位",sorted(missing),
          "经本与味",len(tips),"五脏两问合答",len(questions))
    check_decoders(masks)
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=".lake/build/lib/lean",
               TMPDIR=str(FORMAL/".lake"))
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"], cwd=FORMAL,
                   input="\n".join(proofs)+"\n", text=True, env=env, check=True)
    print("逐项回读通过", len(proofs)-3)


if __name__ == "__main__":
    main()
