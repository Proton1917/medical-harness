"""原文条件设例。序号只记先后，不代表临床时距。"""
from . import records
from .paths import EXCEPT, SEVEN, domain_kind
from .diagram import require

OPENING = ["头痛", "身热", "汗出"]
ZHANG = OPENING + ["发热", "恶风", "太阳病"]
CLEARED = ["!酒客病", "!三日", "!下后", "!已发汗"]
WU = ["风温", "初起", "恶风寒"] + ["!" + t for t in EXCEPT]
W3 = ["太阴病", "两寸独大", "尺肤热", "头痛", "微恶风寒", "身热", "自汗", "咳", "午后热甚"]
W7 = ["太阴温病"] + SEVEN
W22 = ["形似伤寒", "右脉洪大而数", "左脉小于右", "口渴甚", "面赤", "汗大出"]
REASONS = ["!脉沉", "!脉浮弦而细"]


def history(key, later):
    """同一发作两次决定。首诊不含实服，复察另有一笔明确实施。"""
    at, after = records.example()["decision"], records.example_review()["decision"]
    at["reveal"] = ["病类"]
    facts, given = {"zhang": (ZHANG + CLEARED, "已服仲景桂枝汤"),
                    "wu": (OPENING + WU, "已服吴氏桂枝汤"),
                    "baihu": (W7 + REASONS, "已服吴氏白虎汤")}[key]
    items = []
    for i, t in enumerate(facts):
        k = domain_kind(t.removeprefix("!"))
        extra = {}
        if k == "四诊":
            k = "望" if t in {"汗出", "舌黄", "面赤", "大汗"} else "问"
        if k == "切":
            extra["pulse"] = dict(report="M", site="未详", pressure="未详", side="未详", mode="原称")
        items.append(records.entry(at, f"E{i}", k, t, **extra))
    items.append(records.entry(at, "D1", "实服", given, phase="服药", occurred=3, known=3))
    for i, term in enumerate(later):
        items.append(records.entry(after, f"R{i}", "复察", term, dose="D1"))
    return dict(prior=at, decision=after, records=items)


def cases():
    observation = records.example_sides()
    for i, t in enumerate(["头痛", "身痛", "发热", "恶寒", "口渴甚", "面赤", "汗大出"]):
        observation["records"].append(records.entry(observation["decision"], f"Q{i}",
                                                     "望" if i >= 5 else "问", t))
    batch = records.example_review()
    a = next(r for r in batch["records"] if r["id"] == "D1")
    a.update(batch="B1", ordinal=1, amount={"unit": "升", "value": 1})
    batch["records"].extend([dict(a, id="D1copy", source="同一次服药的第二份记录"),
                             dict(a, id="D2", event="D2", ordinal=2, occurred=5, known=5)])
    return {
        "first": {**records.example(), "supplement": ["Z13", "W4G"],
                  "menu": ["发热", "恶风", "太阳病", "手太阴", *WU[:3], *EXCEPT]},
        "pulse": {"facts": OPENING + ["脉浮", "头项强痛", "恶寒", "恶风", "脉缓"],
                  "compare": {"反读": ["反读第一条"], "近义试接": ["身热作发热"],
                              "两项同用": ["反读第一条", "身热作发热"]}},
        "zhang": {"facts": ZHANG, "trace": True, "supplement": ["SH195"],
                  "menu": ["酒客病", "三日", "下后", "已发汗"]},
        "zhang12": {"facts": ZHANG + ["脉缓", "阳浮", "阴弱", "啬啬恶寒", "淅淅恶风",
                                        "翕翕发热", "鼻鸣", "干呕"]},
        "barred": {"facts": ZHANG + ["酒客病"]},
        "wu3": {"facts": W3 + ["脉缓"], "compare": {"或只分末项": ["独大亦须不缓不紧"]}},
        "wu": {"facts": OPENING + WU,
               "compare": {"通禁": ["辛温通禁"], "不接始病位置": ["始病不接本诊"]}},
        "wu-open": {"facts": OPENING + WU[:3], "supplement": ["W4G"], "menu": EXCEPT},
        "wu-excluded": {"facts": OPENING + WU[:3] + ["暑温"]},
        "both": {"facts": ZHANG + CLEARED + WU, "together": [["SH195", "WB100"], ["Z2", "W3"]]},
        "sweat": {"facts": OPENING + ["脉浮", "温病"], "compare": {"许可同指": ["可汗作本次许可"]}},
        "cool": {"facts": ["手太阴", "风温", "但热", "!恶寒", "!初起", "口渴", "咳", "衄", *WU[3:]],
                 "compare": {"时限同用": ["初起兼限银翘"]}},
        "six": {"facts": SEVEN, "compare": {"放宽注文": ["第七注脱离太阴"]}},
        "white": {"facts": W7, "trace": True, "compare": {"撤注文对应": ["第七注不承本条"]},
                  "supplement": ["WB117"], "menu": ["脉沉", "脉浮弦而细"]},
        "white-other": {"facts": [x for x in W7 if x != "舌黄"] +
                                 ["手太阴暑温", "汗不止", "烦渴", "喘", "脉洪大有力"]},
        "white-conflict": {"facts": W7 + ["!口渴"], "compare": {"撤程度对应": ["渴甚不接渴"]}},
        "white22": {"facts": W22, "trace": True},
        "nine": {**observation, "compare": {"撤自注": ["形似只取明给"]}},
        "summer": {"facts": ["头痛", "身痛", "发热", "恶寒", *W22[1:], "!纯热不兼湿",
                               "!脉芤甚", *REASONS]},
        "first-stop": history("zhang", ["初服", "服后汗出", "病差"]),
        "first-missing": history("zhang", ["初服", "服后汗出"]),
        "switch": history("wu", ["初服", "恶寒解", "余病不解", "!余证悉减"]),
        "switch-unsure": history("wu", ["初服", "恶寒解", "余病不解"]),
        "reduce": history("wu", ["初服", "恶寒解", "余证悉减"]),
        "borrow": {**history("wu", ["初服", "!服后汗出", "恶寒解", "余病不解"]),
                   "compare": {"转停续": ["回指含停续"]}},
        "white-end": history("baihu", ["病退", "!不知"]),
        "batch": batch,
    }


def example(key):
    table = cases()
    require(key in table, "未知设例 " + key)
    return table[key]
