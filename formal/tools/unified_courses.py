"""从逐字原典重建病传数据，交给 Lean 与实际定义逐项比较。只读工程。"""

from itertools import product
from pathlib import Path
import json
import os
import re
import subprocess

FORMAL = Path(__file__).resolve().parents[1]
CORPUS = FORMAL.parent / "corpus"
DAYS = {v: i for i, v in enumerate("零一二三四五六七八九十")}
NORMAL = str.maketrans({"腎": "肾", "腸": "肠", "雞": "鸡", "鳴": "鸣", "後": "后"})


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def quoted(s):
    return json.dumps(s, ensure_ascii=False)


def sequence(items):
    return "[" + ",".join(items) + "]"


def suwen(lines):
    records, phrases = [], {}
    for n in range(1320, 1327):
        text = lines[n - 1].removeprefix("夫病傳者，")
        origin = text.split("病", 1)[0].translate(NORMAL)
        head, wait, winter, summer = re.fullmatch(
            r"(.+)。([二三六十])日不已，死。冬(.+)，夏(.+)。", text
        ).groups()
        fields = re.split(r"[。，]([一二三五])日(?:而)?", head)
        require(len(fields) == 7 and origin not in phrases, (n, fields))
        phrases[origin] = fields[2::2]
        intervals = [DAYS[d] for d in fields[1::2] + [wait]]
        records.append(
            f"⟨{quoted(origin)},{intervals},{quoted(winter.translate(NORMAL))},{quoted(summer)}⟩"
        )
    return records, phrases


def lingshu(line):
    records, positions = [], {}
    for text in line.split("病先發於")[1:]:
        start, body, wait, winter, summer = re.fullmatch(
            r"([^，]+)，(.+)，([二三十])日不已，死，冬([^，]+)，夏([^。]+)。",
            text.partition("諸病以次")[0],
        ).groups()
        transitions = [
            re.fullmatch(r"([一二三五])日而(?:上)?之(.+)", s).groups()
            for s in body.split("，")
        ]
        origin = start.translate(NORMAL)
        require(len(transitions) == 3 and origin not in positions, text)
        positions[origin] = [(DAYS[d], s.translate(NORMAL)) for d, s in transitions]
        detail = sequence(f"({DAYS[d]},{quoted(s)})" for d, s in transitions)
        records.append(
            f"⟨{quoted(start)},{detail},{DAYS[wait]},{quoted(winter)},{quoted(summer)}⟩"
        )
    return records, positions


def nanjing(line):
    laws = []
    for example in line.split("假令")[1:]:
        chain = example.split("，一藏", 1)[0].split("，是子母", 1)[0]
        edges = [tuple(s.replace("病", "").translate(NORMAL).split("傳"))
                 for s in chain.split("，")]
        require(len(edges) == 5 and all(len(e) == 2 for e in edges), example)
        laws.append(dict(edges))
    return laws


def count_maps(positions, law):
    edges = []
    for origin, visits in positions.items():
        p = origin
        for _, q in visits:
            edges.append((p, q))
            p = q
    other = sorted(set(x for pair in edges for x in pair) - set(law))
    require(other == sorted(["胃", "膀胱", "小肠", "膂膀胱"]), other)
    viable = []
    for images in product(law, repeat=len(other)):
        assignment = {x: x for x in law} | dict(zip(other, images))
        if all(assignment[x] == assignment[y] or law[assignment[x]] == assignment[y]
               for x, y in edges):
            viable.append(assignment)
    return viable


def possible_readings(signs, law, related):
    """不读《灵枢》目的地。从每一站只试原脏和所胜，不同路径使用同一病候释义。"""
    def paths(prior, rest):
        if not rest:
            yield []
            return
        for following in (prior, law[prior]):
            for suffix in paths(following, rest[1:]):
                yield [(rest[0], following)] + suffix

    choices = [{}]
    for origin, words in signs.items():
        new = []
        for path in paths(related.get(origin, origin), words):
            if len(dict(path)) != len(set(path)):
                continue
            for previous in choices:
                if all(previous.get(k, v) == v for k, v in path):
                    new.append(previous | dict(path))
        choices = new
    return choices


def main():
    lines = (CORPUS / "黄帝内经.txt").read_text(encoding="utf-8").splitlines()
    nj = (CORPUS / "难经.txt").read_text(encoding="utf-8").splitlines()
    sw, signs = suwen(lines)
    ls, locations = lingshu(lines[2545])
    require(len(sw) == len(ls) == 7 and signs.keys() == locations.keys(), "起病处未对齐")
    over, child = nanjing(nj[309])
    require("在伏衝之時，體重身痛" in lines[2737], "异篇同句缺失")
    require("入循膂，絡腎，屬膀胱" in lines[2241], "经脉引文缺失")
    require("屬於膀胱，散之腎，循膂，當心入散" in lines[2279], "经别引文缺失")
    related = {k.translate(NORMAL): v.translate(NORMAL)
               for k, v in re.findall(r"([胃膀胱小腸]+)者，([心脾腎])之府", nj[213])}
    require(related == {"胃": "脾", "膀胱": "肾", "小肠": "心"}, related)
    choices = count_maps(locations, over)
    narrower = [m for m in choices if related.items() <= m.items()]
    require(len(choices) == 8 and len(narrower) == 2 and not count_maps(locations, child),
            "映射数异常")
    models = possible_readings(signs, over, related)
    require(len(models) == len({tuple(sorted(m.items())) for m in models}) == 13056,
            "候位赋值总数有变")
    require(all(len({m[k] for m in models}) > 1 for k in models[0]), "存在无条件唯一项")
    for assignment in narrower:
        target = {k: assignment[y] for origin, fields in signs.items()
                  for k, (_, y) in zip(fields, locations[origin])}
        require(target in models and len(target) == 16, "候位表未被覆盖")
        changes = [[k for k in target if m[k] != target[k]] for m in models if m != target]
        forced = {d[0] for d in changes if len(d) == 1}
        require(all(forced.intersection(d) for d in changes), "单项撤除未覆盖全部替代赋值")
        require(len(forced) == (13 if assignment["膂膀胱"] == "肾" else 10), "最小集大小异常")
    entries = sequence(f"({quoted(k)},{quoted(v)})" for k, v in signs.items())
    proofs = ["open MedicalHarness.Studies MedicalHarness.Unified.CourseMatching",
              f"example : SW65.transfers = {sequence(sw)} := by decide",
              f"example : signs = {entries} := by decide"]
    for i, rec in enumerate(ls):
        proofs.append(f"example : LS42.routes[{i}] = {rec} := by rfl")
    for name, law in (("overcomes", over), ("nourishes", child)):
        data = sequence(f"({quoted(k)},{quoted(v)})" for k, v in law.items())
        proofs.append(f"example : NJ53.{name} = {data} := by decide")
    source = (FORMAL / "MedicalHarness/Unified/CourseMatching.lean").read_text(encoding="utf-8")
    env = dict(os.environ, LEAN_PATH=".lake/build/lib/lean", LEAN_NUM_THREADS="1",
               TMPDIR=str(FORMAL / ".lake"))
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                   cwd=FORMAL, env=env, text=True, input=source + "\n" + "\n".join(proofs),
                   check=True)
    print("两篇各七条、二十一处病候、两条五脏传路与 Lean 一致。")
    print("五脏固定后，625 种投影有 8 种符合所胜或不变，加入三项腑属后剩 2 种。")
    print("撤去逐站目的地后共有 13,056 种赋值。恢复两张目标表各需 13 项或 10 项。")


if __name__ == "__main__":
    main()
