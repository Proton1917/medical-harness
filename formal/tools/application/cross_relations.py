"""对照病机、病程、方证分支、药列和同证检索的两套求解结果。"""
from collections import Counter
import json

from verify_solver import Pipe, check, equal
from application import (
    adjust, analogy, blend, combination, concurrent, course, dose_angle, modification,
    paired, questions, recover, schools, textbook, transition, variants,
)


def _cases():
    for given in (["痉", "项强", "暴强直"], ["痉", "暴强直"]):
        q = dict(topic="病机", given=given, ask=["属风", "属湿"], bridges=[], case="同诊")
        yield "schools", q, schools.report(**q)
    for bridges in ([], ["两本同一剂"]):
        q = dict(topic="饮病", given=["选金匮十二之二十七本", "选吴四十九本"],
                 ask=["顿服"], bridges=bridges, case="两本剂次")
        yield "schools", q, schools.report(**q)

    base = dict(伤寒适用=True, 金匮适用=True, 伤寒已服=True, 金匮已服=True, 病未除=True)
    for facts in (base, dict(base, 已下=True), dict(base, 已下=False, 下少=True)):
        q = dict(case="152", facts=facts, aligned=False)
        result = course.solve(**q)
        if result["groups"]:
            result["policies"] = dict(原报告=course.date_policy(result, False),
                                      加问下否=course.date_policy(result, True))
        yield "course", q, result

    for labels in (["一", "二"], ["一"]):
        reports = {k: [dict(zip(labels, pair)) for pair in pairs]
                   for k, pairs in (("甲", [(0, 0), (1, 1)]), ("乙", [(0, 1), (1, 0)]))}
        q = dict(rows=["甲", "乙"], actions={"甲": ["A"], "乙": ["B"]}, reports=reports)
        yield "questions", q, questions.solve_reports(**q)

    for facts in (["痛甚"], [], ["!痛甚"], ["痛甚", "!痛甚"]):
        q = dict(book="WB", line=781, facts=facts)
        yield "adjust", q, adjust.query(q)
    yes = "中风 往来寒热 胸胁苦满 默默不欲饮食 有柴胡证 胸中烦 渴".split()
    no = "呕 咳 腹痛 胁下痞硬 心下悸".split()
    for mode, given in (("stack", yes), ("split", yes), ("stack", yes[:-1])):
        q = dict(yes=given, no=no, mode=mode)
        facts = {**dict.fromkeys(given, True), **dict.fromkeys(no, False)}
        yield "modification", q, modification.solve(facts, mode=mode)

    for name, module, table in (("variants", variants, variants.data()),
                                ("paired", paired, paired.read()),
                                ("concurrent", concurrent, concurrent.table())):
        for row in table["routes"]:
            needs = row["needs"]
            for facts in (needs, needs[:-1], needs[:-1] + [variants.opposite(needs[-1])]):
                q = dict(facts=facts)
                yield name, q, module.query(q)
        first = table["routes"][0]
        for extra in (first["blocks"][0], [variants.opposite(first["needs"][0])]):
            q = dict(facts=list(dict.fromkeys(first["needs"] + extra)))
            yield name, q, module.query(q)
    # Python 用 Fraction 保存精确分数，批处理接口用分数字符串。
    calculations = json.loads(json.dumps(paired.calculate(), default=str))
    yield "paired", dict(calculate=True), dict(calculations=calculations)

    for sample in (blend.classical, blend.triangle):
        q = sample()
        yield "blend", q, blend.solve(q)
        q = sample()
        q["parts"][0]["slots"].pop()
        yield "blend", q, blend.solve(q)
    for q in (dict(left=2, right=0), dict(left=2, right=0, items=["桂枝", "芍药"]),
              dict(left=2, right=0, items=["桂枝", "芍药", "生姜"]),
              dict(left={"case": "D14"}, right=2, alignment="wide", units="h2",
                   items=["桂枝", "芍药", "甘草"])):
        yield "dose-angle", q, dose_angle.query(q)

    for q in transition.examples():
        if q.get("op") or "compose" in q:
            yield "transition", q, transition.query(q)
    for q in (dict(goals=["宣肺气"]), dict(goals=["宣肺气"], exclude=["杏仁"], transfer=True),
              dict(goals=["宣肺气", "救阴血"]), dict(goals=["宣肺气", "救阴血"], cumulative=True),
              dict(review=True)):
        yield "combination", q, combination.solve(**q)

    data = analogy.build()
    for names in ("头痛 发热 汗出 恶风 鼻鸣 干呕", "头痛 发热 !汗出 恶寒", "脉沉"):
        facts = names.split()
        yield "analogy", dict(facts=facts), analogy.query(data, facts)
    row = textbook.load()[1]["rows"][0]
    signs = row["signs"]
    for facts in (signs, signs[:-1], signs + ["!" + signs[0]]):
        q = dict(facts=facts)
        yield "textbook", q, textbook.query(q)
        yield "recover", q, recover.query(q)
    q = dict(op="holdout", id=row["id"])
    yield "textbook", q, textbook.query(q)
    q = dict(facts=signs, omit=[row["id"]])
    yield "recover", q, recover.query(q)


def _compare(pipe, topic, q, expected):
    if topic in ("variants", "paired", "concurrent") and "side" in expected:
        out = pipe.call(topic, q)
        for group in ("routes", "side"):
            fields = ("id", "missing", "opposed", "blocked", "uncertain_blocks")
            rows = [{k: r[k] for k in fields} for r in expected[group]]
            for r in rows:
                r["matched"] = not r["missing"] and not r["opposed"]
            actual = [{k: r[k] for k in (*fields, "matched")} for r in out[group]]
            equal(actual, rows, topic + "/" + group)
    elif topic == "adjust" and "steps" in expected:
        out = pipe.call(topic, q)
        actual = {k: out[k] for k in expected}
        actual["steps"] = [s["after"] for s in out["steps"]]
        equal(actual, expected, topic)
    else:
        out = pipe.compare(topic, q, expected)
        if topic == "schools":
            schools.report(**q, replay=out)
        elif topic == "questions":
            questions.verify_reports(**q, answer=out)
        return
    check(pipe.call(topic, q, verify=out) == {"verified": True}, topic, q)


def check_relations():
    counts = Counter()
    with Pipe() as pipe:
        for topic, q, expected in _cases():
            try:
                _compare(pipe, topic, q, expected)
            except Exception as exc:
                raise ValueError((topic, q)) from exc
            counts[topic] += 1
    print("方证与病程等", dict(counts), "共", sum(counts.values()), "例", flush=True)


if __name__ == "__main__":
    check_relations()
