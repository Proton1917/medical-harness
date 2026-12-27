"""把一个明确的作者解释接到同一句的条件位，保留七书原表及各层反事实。"""
import argparse
from copy import copy
from itertools import product
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from application.support import Supports, symbolic
from application.versions import get_version, review_version
from global_conflicts import legal
from global_ledger import require
from global_solver_trials import _audit

DRINK = {56591, 56864, 56865}
JOINTS = {55882, 55883, 55884, 55885}
UPPER = {35020, 51454, 51738, 51739, 51740, 51741, 51742}
EXAMPLES = {"湿疟": DRINK, "仅病名": {56349}, "仅湿蕴": {56868},
            "湿痹": {49494} | JOINTS, "未明湿温": JOINTS, "两条同诊": UPPER | JOINTS}
READINGS = ("同句湿蕴", "舌目与湿热", "寒战与经络")
SOURCES = {
    "同句湿蕴": ["WB02K.1@5", "WB02K.1@6", "WB02K.1@7"],
    "舌目与湿热": ["WB02I.2@15", "WB02I.1@1", "WB02I.1@2"],
    "寒战与经络": ["WB02I.2@16", "WB02I.1@1", "WB02I.1@2"],
}


def linked(d, choices):
    """仅对既有三个末端另给一条充分路径。记录存放在本次求解的副本中。"""
    require(set(choices) <= set(READINGS), "未登记的对应")
    view = copy(d)
    view.laws = list(d.laws)
    view.active = list(d.active)
    view.fan = {k: list(ids) for k, ids in d.fan.items()}
    targets = {}
    for j, extra in ((41084, READINGS[:1]), (40352, READINGS[1:]), (40353, READINGS[1:])):
        xs, head, kind, refs = d.laws[j]
        require(head not in d.shared and head not in d.external and -head not in d.external
                and not d.fan.get(head) and not d.fan.get(-head), "新结论不能作为原律的前件")
        terms = set(xs)
        if j == 41084 and "同句湿蕴" in choices:
            terms.remove(56868)
            terms.add(56863)
        elif j in (40352, 40353):
            if "舌目与湿热" in choices:
                require({55884, 55885} <= terms, "须有舌和目两处")
                terms.remove(55880)
            if "寒战与经络" in choices:
                require(55882 in terms, "须有寒战热炽")
                terms.remove(55881)
        if terms == set(xs):
            continue
        i = len(view.laws)
        targets[j] = i
        # 继承本条后件的语气，另给对应的分项。试验号不写回原律表。
        evidence = {s: d.mask for choice in extra if choice in choices for s in SOURCES[choice]}
        view.laws.append([sorted(terms), head, kind, {**refs, **evidence}])
        view.active.append(i)
        for a in terms:
            view.fan.setdefault(a, []).append(i)
    view.indices = set(view.active)
    view.p = dict(d.p, laws=view.laws)
    return view, targets


def safety(d):
    for j, body, head in (
        (41082, DRINK | {2503}, 56863), (41083, DRINK | {2503}, 56866),
        (53759, {56866}, 56349), (41084, DRINK | {56349, 56868}, 56867),
        (40352, JOINTS | {49494, 55880, 55881}, 55879),
        (40353, JOINTS | {49494, 55880, 55881}, 51885),
        (37396, UPPER | {2503}, 51737)):
        require(j in d.indices and set(d.laws[j][0]) == body and d.laws[j][1] == head, j)
    old = {d.laws[j][1] for j in d.active}
    choices = {x for o in d.options.values() for p in o["members"] for x in p}
    for x in (56867, 55879, 51885):
        require(-x not in old and {x, -x}.isdisjoint(choices | d.background)
                and d.atoms[x][0] in {"actual", "advised"}, "不能把相关判断当作独立末端")


def screen(line, pain=None, bean=None):
    v = get_version("WB", line)
    exact = review_version("WB", line, v["candidate"])
    require(exact["matches"], line)
    report = dict(制本=v["id"], 名称=v["name"], 选择号=v["selector"], 药位=[s["raw"] for s in v["slots"]],
                  方后=[(p["id"], p["quote"]) for p in v["post"]], 缺项=v["gaps"],
                  同名另本=v["same_name"], 未核=exact["unchecked"])
    if line == 781:
        require(bean in (None, "五谷取皮", "药肆野豆", "整豆") and type(pain) in (bool, type(None)), "审查字段")
        report["赤小豆位"] = {None: "材料和取皮未核", "药肆野豆": "明禁之物，受阻",
                            "整豆": "与取皮不合，受阻", "五谷取皮": "给定已核五谷赤小豆、凉水浸取皮"}[bean]
        report["痛甚"] = (["原列", "并加片子姜黄二钱、海桐皮三钱"] if pain is None else
                        ["并加片子姜黄二钱、海桐皮三钱"] if pain else ["原列"])
        report["另本药列"] = [s["raw"] for s in get_version("WB", 314)["slots"]]
    return report


class Transfer:
    def __init__(self):
        self.s = Supports(pool="当诊")
        self.d = self.s.d
        safety(self.d)
        self.views = {}
        for selected in product((False, True), repeat=3):
            keys = tuple(k for k, on in zip(READINGS, selected) if on)
            self.views[keys] = linked(self.d, keys)

    def case(self, given, pain=None, bean=None):
        require(given <= self.s.menus["原域"] and legal(self.d.atoms, given), "输入域或绑定不合")
        base = self.d.solve(given)
        if base["status"] != "model":
            self.d.replay_conflict(base, None)
            return dict(状态="原表给证已相抵", 原表=base)
        answers, examples = {}, {}
        for reading, (v, targets) in self.views.items():
            row = v.solve(given)
            require(row["status"] == "model" and set(row["model"]) - set(base["model"]) <=
                    {56867, 51885, 55879} and set(row["model"]) >= set(base["model"]), "改变其他答复")
            hits = set(row["fired"])
            seen = {j: j in hits or targets.get(j) in hits for j in (41084, 40352, 40353)}
            rows = [row]
            accepted = []
            for j, line in ((41084,884), (40353,781)):
                if not seen[j]:
                    continue
                report = screen(line, pain, bean)
                examples[line] = report
                trial = v.solve(given | {report["选择号"]})
                if trial["status"] == "model":
                    rows.append(trial)
                    accepted.append(dict(条文=j, 制本=report["制本"], 方文同史可接=True,
                                      所查材料受阻=line == 781 and bean in ("药肆野豆", "整豆"),
                                      见证=trial["model"]))
                else:
                    v.replay_conflict(trial, None)
                    accepted.append(dict(条文=j, 制本=report["制本"], 方文同史可接=False, 原因=trial["reasons"]))
            _audit(v.p, v.active, dict(inputs=[sorted(set(z["input"]) | v.background) for z in rows],
                    model=[z["model"] for z in rows], bad=[]))
            answers["、".join(reading) or "原表"] = dict(本条依据=seen, 试接制本=accepted,
                补充前件={j:v.laws[t][0] for j,t in targets.items()},
                新增=[(x,v.atoms[x]) for x in sorted(set(row["model"])-set(base["model"]))])
        return dict(状态="有模型", 原表=base, 解释={x:self.d.atoms[abs(x)] for x in base["model"]},
                    各读法=answers, 所查制本=examples,
                    引文={s:self.s.lib.item(s, "joint") for group in SOURCES.values() for s in group},
                    范围="原条和本次对应的有据可达性。另给选择号才问制本是否可接，不推实施或临床效果。")

    def complete(self):
        # 末端不再作他律前件，原见证只须增列新末端，没有连锁变化。
        available = self.s.menus["当诊"]
        totals = []
        for reading, (v, targets) in self.views.items():
            raw, _ = symbolic(v, available, set(targets.values()))
            for j, trial in targets.items():
                expected = ({frozenset(DRINK)} if j == 41084 else
                            {frozenset(UPPER | JOINTS)} if set(READINGS[1:]) <= set(reading) else set())
                require(raw[trial] == expected, ("支持不合", reading, j, raw[trial]))
                for e in raw[trial]:
                    row = v.solve(e)
                    require(row["status"] == "model" and trial in row["fired"], "未实得")
                    for x in e:
                        require(trial not in v.solve(e-{x})["fired"], "非极小")
            totals.append(dict(对应=reading, 局部新增=[j for j, trial in targets.items() if raw[trial]]))
        return totals

    def check(self):
        baseline = set(self.s.scope("当诊")["方名"])
        require({"宣痹汤", "厚朴草果汤"}.isdisjoint(baseline) and len(baseline) == 28, "原方名范围")
        totals = self.complete()
        for case, facts in EXAMPLES.items():
            out = self.case(facts)
            require(out["状态"] == "有模型", case)
            for keys, record in zip(self.views, out["各读法"].values()):
                p = record["本条依据"]
                require(p[41084] == (case == "湿疟" and READINGS[0] in keys), "第八十五条")
                require(p[40353] == p[40352] == (case in ("湿痹", "两条同诊") and
                    set(READINGS[1:]) <= set(keys)), "第六十五条")
        require(not self.case(DRINK)["各读法"]["原表"]["本条依据"][41084], "重复当作外给")
        require(not {56868,55880,55881}.intersection(self.case(DRINK)["原表"]["model"]), "误写为观察")
        v = get_version("WB", 781)
        require(len(v["slots"]) == 9 and set(s["material"] for s in v["slots"]).isdisjoint(
                s["material"] for s in get_version("WB", 314)["slots"]), "同名药位")
        require(any(p["id"] == "WB02I.4@5" and p["mode"] == "禁" for p in v["post"]), "禁例")
        require(len(screen(781)["痛甚"]) == 2 and "受阻" in screen(781, True, "药肆野豆")["赤小豆位"], "方后")
        print("八套读法，六组同诊输入，极小支持和逐删通过")
        print(totals)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--case", choices=EXAMPLES)
    mode.add_argument("--given", nargs="*", type=int)
    parser.add_argument("--pain", choices=("是", "否"))
    parser.add_argument("--bean", choices=("五谷取皮", "整豆", "药肆野豆"))
    a = parser.parse_args()
    study = Transfer()
    if a.check:
        study.check()
    else:
        answer = study.case(EXAMPLES[a.case] if a.case else set(a.given),
                            {None:None, "是":True, "否":False}[a.pain], a.bean)
        print(json.dumps(answer, ensure_ascii=False))
