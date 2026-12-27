"""从本次可见的病历词回到可采有号项。歧义、异议和未接号的原词逐项保留。"""

import argparse
from collections import Counter, defaultdict
from functools import lru_cache
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[3]
if __package__ in (None, ""):
    sys.path.insert(0, str(ROOT / "formal/tools"))
from application import records
from application.library import Library


def require(ok, message):
    if not ok:
        raise ValueError(message)


@lru_cache(maxsize=1)
def _table(lib):
    c = json.loads((ROOT / "solver/data/chart.json").read_text(encoding="utf8"))
    names = defaultdict(list)
    menu = []
    for n, item in lib.assessment.items():
        sig = lib.d.atoms[abs(n)]
        require(sig[0] in c["operators"] and n in lib.d.external, n)
        words = c["labels"].get(str(n))
        if words is None:
            require(len(sig) == 2 and sig[0] == c["plain"] and not sig[1].isascii(), sig)
            words = [("!" if n < 0 else "") + sig[1]]
        for word in words:
            names[word].append(n)
        if item["分层"] in c["levels"]:
            menu.append(n)
    require(set(map(int, c["labels"])) <= lib.assessment.keys(), "名称表有未判读编号")
    return c, {k: sorted(v) for k, v in names.items()}, sorted(menu)


def _origin(c, n, sig, layer, r):
    if r["kind"] not in c["levels"][layer]:
        return "当诊与病史来源不合"
    if r["kind"] not in c["kinds"].get(str(n), [r["kind"]]):
        return "诊法不合"
    if r.get("site") is not None and r["site"] not in c["sites"].get(str(n), [r["site"]]):
        return "部位不合"
    pulse = c["pulse"]
    feature = sig[0] == pulse["featureOperator"]
    if layer == "当诊" and (feature or pulse["marker"] in sig[1] or n in pulse["others"]):
        p = r.get("pulse")
        if not p or r["kind"] not in pulse["kinds"]:
            return "缺切脉报告"
        need = {"mode": [pulse["feature" if feature else "name"]], **pulse["constraints"].get(str(n), {})}
        if any(p.get(k) not in choices for k, choices in need.items()):
            return "脉位、手法或读法不合"


def read(lib, case):
    c, names, menu = _table(lib)
    require(isinstance(case, dict) and set(case) in ({"facts"}, {"decision", "records"}),
            "须给规范词列表或本次决定与原记录")
    full = "records" in case
    if full:
        row = records.collect(case)
        visible = [r for r in row["records"] if row["by_record"][r["id"]]]
    else:
        fs = case["facts"]
        require(isinstance(fs, list) and all(isinstance(t, str) and t.strip() == t
                and t.removeprefix("!").strip() and "!" not in t.removeprefix("!") for t in fs),
                "每项须为一个非空规范词或有号项")
        visible = [dict(id=f"e{i}", fact=f) for i, f in enumerate(fs, 1)]
        row = {"excluded": [], "disputes": []}
    allowed = set().union(*map(set, c["levels"].values()))
    usable, external, unresolved, proposed = set(), [], [], []
    for r in visible:
        i, f = r["id"], r["fact"]
        if not full:
            usable.add(i)
        elif r["kind"] in records.EXTERNAL and "atom" not in r and not f.lstrip("!").startswith("#"):
            external.append(dict(id=i, kind=r["kind"], fact=f))
            usable.add(i)
            continue
        elif r["kind"] not in allowed:
            row["excluded"].append(dict(id=i, reason="不属可采当诊或病史"))
            continue
        hits = names.get(f, [])
        if re.fullmatch(r"#-?[1-9][0-9]*|!#[1-9][0-9]*", f):
            x = int(f.replace("!", "-").replace("#", ""))
            hits = [x] if x in lib.assessment else []
        reason = None
        if not hits:
            reason = "未接到判读表"
            if "atom" not in r and not f.lstrip("!").startswith("#"):
                usable.add(i)
        elif "atom" in r and (type(r["atom"]) is not int or r["atom"] not in hits):
            reason = "原词与所标有号项不合"
        elif len(hits) > 1 and "atom" not in r:
            reason = "同词多号，须指明原义"
        else:
            n = r.get("atom", hits[0])
            item = lib.assessment[n]
            layer = item["分层"]
            if layer not in c["levels"]:
                reason = "不属可采当诊或病史"
            elif full:
                reason = _origin(c, n, lib.d.atoms[abs(n)], layer, r)
        if reason:
            unresolved.append(dict(id=i, fact=f, candidates=hits, reason=reason))
        else:
            proposed.append((n, r))
    matches, ids = [], set()
    for n, r in proposed:
        if full and any(m == -n and records._coordinate(r) != records._coordinate(other)
                        for m, other in proposed):
            unresolved.append(dict(id=r["id"], fact=r["fact"], candidates=[n], reason="同号异议未对齐"))
            continue
        usable.add(r["id"])
        ids.add(n)
        item = lib.assessment[n]
        matches.append(dict(id=r["id"], fact=r["fact"], atom=n, signature=lib.d.atoms[abs(n)],
                            level=item["分层"], ref=item["原分项"], basis=item["依据与限制"], source=item["原文"]))
    by_fact = {}
    for r in visible:
        if r["id"] in usable:
            by_fact.setdefault(r["fact"], []).append(r["id"])
    return dict(facts=list(by_fact), external=external, observations=sorted(ids), menu=menu, by_fact=by_fact, matches=matches,
                unresolved=unresolved, excluded=row["excluded"], disputes=row["disputes"])


def check(lib):
    _, names, menu = _table(lib)
    checked = Counter()
    for n, item in lib.assessment.items():
        got = read(lib, {"facts": [f"#{n}"]})
        expected = item["分层"] in {"当诊", "病史"}
        require(got["observations"] == ([n] if expected else []), n)
        checked[item["分层"]] += 1
    require(len(menu) == 404 and sum(checked.values()) == 473, checked)
    for word, tags in names.items():
        obs = read(lib, {"facts": [word]})["observations"]
        require(obs == (tags if len(tags) == 1 and tags[0] in menu else []), word)
    for fs, expected in [
        (["自利", "不渴", "脉浮"], [-6434, 3289, 38743]),
        (["自利不渴"], [57338]), (["汗出", "无汗"], [-721,721]),
        (["脉浮数"], [33816]), (["身热", "发热"], [3848,34120]),
        (["!口渴", "!#721"], [-6434,-721]), (["呕吐", "脉迟滑", "三部脉皆平"], []),
        (["湿蕴", "须下", "大汗出", "汗出多", "#34927", "脉浮洪"], []),
    ]:
        require(read(lib, {"facts": fs})["observations"] == expected, fs)
    r = records.example_numbered()
    require(read(lib, r)["observations"] == [-6434,3289,38743], "原号")
    r["records"][1]["known"] = 3
    require(read(lib, r)["observations"] == [3289,38743], "后知")
    return {"levels":dict(checked), "menu":len(menu), "terms":len(names),
            "ambiguous": {k:v for k,v in names.items() if len(v)>1}}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--case")
    mode.add_argument("--check", action="store_true")
    a = p.parse_args()
    lib = Library()
    result = check(lib) if a.check else read(lib, json.loads(sys.stdin.read() if a.case == "-" else a.case))
    print(json.dumps(result,ensure_ascii=False,indent=2))
