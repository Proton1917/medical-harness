"""按保存的原段核对每案首录诊。症候取人工摘句，药列由段号和药位独立回读。"""

import argparse
import html
import json
import re
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
if __package__ in (None, ""):
    sys.path.insert(0, str(ROOT / "formal/tools"))
from unified_cases import load_cases

from application import holdout

DATA = ROOT / "formal/application"
DOORS = {
    "Z": ("992", "張聿青醫案", "卷一·風溫", "卷二", 157, "Zhang"),
    "W": ("998", "王旭高臨證醫案", "卷之一·溫邪門", "暑邪門", 206, "Wang"),
    "F": ("988", "吳鞠通醫案", "卷一·風溫", "溫疫", 62, "Wu"),
    "C": ("988", "吳鞠通醫案", "卷五·傷寒", "中燥", 123, "Wu"),
}

# 逐名指定比较时略去的制法或制品字样。其他名称包括缩称保留本字。
PROCESSES = [
    "生甘草",
    "炙甘草",
    "生石膏",
    "煨石膏",
    "製半夏",
    "法半夏",
    "生大黃",
    "炒枳殼",
    "炒蘇子",
    "炙桑白皮",
    "炒當歸身",
    "炒白芍",
    "焦白芍",
    "炒丹皮",
    "炒銀花",
    "炒知母",
    "炒川連",
    "炒條芩",
    "炒續斷",
    "炒茜根",
    "炒穀芽",
    "炒殭蠶",
    "炒地榆",
    "炒貫眾",
    "炒遠志",
    "炒麥冬",
    "炙紫菀",
    "炙款冬",
    "炙桑皮",
    "炙兜鈴",
    "制乳香",
    "制沒藥",
    "制玉竹",
    "煅龍齒",
    "煅龍骨",
    "煅牡蠣",
    "煨葛根",
    "熟附子",
    "蒸百部",
    "泡射干",
    "鮮蘆根",
    "鮮石斛",
    "鮮佛手",
    "鮮竹茹",
    "鮮薄荷",
    "生蛤殼",
    "生苡仁",
    "生薏仁",
    "生山梔",
    "磨犀尖",
    "磨蘇梗",
    "磨鬱金",
    "磨犀角",
]
COMPARABLE = {name: name[1:] for name in PROCESSES}
COMPARABLE.update(
    {
        "水炒竹茹": "竹茹",
        "杏仁泥": "杏仁",
        "光杏仁": "杏仁",
        "砂仁末": "砂仁",
        "石菖蒲末": "石菖蒲",
        "鬱金末": "鬱金",
        "濂珠末": "濂珠",
        "丹皮炭": "丹皮",
        "黃芩炭": "黃芩",
        "廣皮炭": "廣皮",
        "牛膝炭": "牛膝",
    }
)
UNCERTAIN = {
    "大連喬": "疑与大连翘相关，未改字",
    "橘梗": "不校作桔梗",
    "廣玉金": "不校作广郁金",
    "光杏": "缩称，未展开为杏仁",
    "銀杏肉": "与杏仁分列",
    "銀杏": "与杏仁分列",
    "赤茯苓神": "有各字，未拆成两种",
    "赤白苓": "合称，未拆为赤苓和白苓",
    "枳殼實": "未拆为枳壳、枳实",
    "茅蘆根": "未拆为茅根、芦根",
    "白紅雞冠花": "有各字，未分药位",
    "紅白雞冠花": "有各字，未分药位",
    "茯苓神": "合称，未拆为茯苓、茯神",
    "海蟄": "保留蛰字",
    "陳關蟄": "保留蛰字",
    "淡乾薑": "干姜不作生姜",
    "麻黃根": "不作麻黄地上部分",
    "連翹殼": "不代连翘心",
    "連翹心": "不代连翘壳",
    "薄荷梗": "不代薄荷叶",
    "白杏仁": "留下白字限制",
}
# 文字显示只换字形。原词和各段中的括注保留原字。
DISPLAY = dict(
    zip(
        "並乾來側儼兩別則劇動勞勢卻參吳啞喬嗆嘔噁噦嚀嚥囈堅塊墜壯夢夥實寧寶屢屬帶廣張強後從復悶惡應懶懷懸戀揚撐數斷於時暈暢梔條棗極樞樸機檳歸殭殼氣決沒淚減渾湧湯準溫滯滾滿漸潤澀澤瀉瀝為烏無煩熱熾燈燭獨獲現產異當痠癢發盡眾穀窩竄竅節範糧約紅紋納細絡絲絳經綠綿緊緩續纏纖翹聰聲聽聾脅脈脫脹腦腫腸膚膠膩膽臥臨與舉艱苧荊莖莢萊萬葉葦蓮蓯蔔蔞蔥薑薔藝藥藶蘆蘇蘭蘿虛蟄蟬蟲蠍蠣蠶術補製複見視覺討語調證識譫變豬貝貞貫賊質軍軟輪轉連運過達遠適遲邇邊醫鈍鈴鉤銀鐵長門閃閉間關闢陰陳陽隱雖雙雜雞難雲靈項頓頗頭頰頸頻額顴風飛飢飯飲餘馬驚體鬚鬱鮮鳴鵝鶴鹽麥麯黃黨黴齒齦龍",
        "并干来侧俨两别则剧动劳势却参吴哑乔呛呕𫫇哕咛咽呓坚块坠壮梦伙实宁宝屡属带广张强后从复闷恶应懒怀悬恋扬撑数断于时晕畅栀条枣极枢朴机槟归僵壳气决没泪减浑涌汤准温滞滚满渐润涩泽泻沥为乌无烦热炽灯烛独获现产异当酸痒发尽众谷窝窜窍节范粮约红纹纳细络丝绛经绿绵紧缓续缠纤翘聪声听聋胁脉脱胀脑肿肠肤胶腻胆卧临与举艰苎荆茎荚莱万叶苇莲苁卜蒌葱姜蔷艺药苈芦苏兰萝虚蛰蝉虫蝎蛎蚕术补制复见视觉讨语调证识谵变猪贝贞贯贼质军软轮转连运过达远适迟迩边医钝铃钩银铁长门闪闭间关辟阴陈阳隐虽双杂鸡难云灵项顿颇头颊颈频额颧风飞饥饭饮余马惊体须郁鲜鸣鹅鹤盐麦曲黄党霉齿龈龙",
    )
)


def simple(text):
    return "".join(DISPLAY.get(c, c) for c in text)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def raw_pages():
    pages = {}
    for key, (no, title, chapter, end, count, filename) in DOORS.items():
        page = ROOT / "formal/.lake/unified" / (filename + ".html")
        if not page.exists():
            continue
        book = page.read_text(encoding="utf-8")
        start = chapter.split("·")[-1]
        fragment = book.split(f">{start}</h2>", 1)[1].split(f">{end}</h", 1)[0]
        paragraphs = [
            html.unescape(re.sub("<[^>]+>", "", p))
            for p in re.findall(r'<div data-sec="p">(.*?)</div>', fragment, re.DOTALL)
        ]
        require(title in book and len(paragraphs) == count, (title, chapter))
        pages[key] = dict(enumerate(paragraphs, 1))
    return pages


def cases():
    pages = raw_pages()
    for k, (name, visits) in load_cases().items():
        no, title, section = DOORS[k[0]][:3]
        ps = pages.get(k[0])
        if ps:
            require(ps[visits[0].paragraph].startswith(name), k)
            for v in visits:
                require(all(t in ps[v.paragraph] for t in v.quotes), v.ref)
        yield (
            k,
            no,
            title,
            section,
            ps,
            [v.paragraph for v in visits],
            dict(zip(("heat", "sweat"), visits[0].signs)),
        )
    for k, g in holdout.load().items():
        no = g.visits[0][0]
        title, section = holdout.BOOKS[no][:2]
        signs = dict(zip(("cough", "heat", "sweat"), (v[0] for v in g.visits[0][4:7])))
        yield k, no, title, section, g.source, [int(v[3]) for v in g.visits], signs


# 以首录诊正文为零。只再收入同诊的另煎、另服、外用等分段。
EXTRA = {
    "Z18": [2],
    "W03": [2],
    "W04": [2],
    "W15": [2],
    "W21": [2],
    "W24": [2, 3, 4],
    "F01": [2],
    "F02": [2],
    "1047:3": [2],
    "1053:10": [2],
    "1053:15": [2],
    "1053:16": [2],
}
MANUAL = {
    ("W03", 2): ("外用", [("蔥頭", "十四個"), ("鹽", "一杯")]),
    ("W04", 2): ("另服", [("濂珠粉", "三分"), ("上血珀末", "三分")]),
    ("W15", 2): ("另服", [("滾痰丸", "三錢")]),
    ("W21", 2): ("另服", [("珠子", "三分"), ("血珀", "四分")]),
    ("F01", 2): ("另服", [("牛黃清心丸", "一丸")]),
    ("F02", 2): ("另服", [("牛黃清心丸", "三次服六丸")]),
    ("1053:6", 1): (
        "主列",
        [(w, "") for w in ("別直參", "明雄精", "陳膽星", "豬牙皂", "當門麝香")],
    ),
}
NOTES = {
    "Z12": "末两位同诊代茶，后段改方不并入。",
    "Z15": "另记去加，首列照录。",
    "Z17": "本段据他方参入，未推他方全列。",
    "Z18": "药列跨两段。",
    "Z25": "前案已佚。方后原注中的旧药不补入。",
    "Z26": "益元散括内明加辰砂七厘，另记一位。",
    "W03": "葱盐热熨与内服分列。",
    "W05": "薄荷同打存入制法。",
    "W11": "按本段所列，未由前方另补。",
    "W13": "送服的人参汤另存原注。",
    "W21": "另服两味，芦根汤送下。再改方不并入。",
    "W24": "两组分别煎煮后冲和，保留原位。",
    "F03": "次日加味不并入。",
    "F06": "后段合述三人不列为本案首方。",
    "C04": "后日倍减另加不并入。",
    "C05": "无名残段，归属有疑，仅取本段与紧邻药列。",
    "1047:3": "末三味外用楔鼻，独立于内服列。",
    "1047:12": "炙兜铃量首字作破折号，疑而未改。",
    "1053:6": "别直参先煎调四味药末，五项依原书同存。",
}


def reference(k, paragraphs, visits):
    i = visits[0]
    slots = []

    def add(word, note, no, role):
        require(
            word and word in paragraphs[no] and note in paragraphs[no], (k, word, note)
        )
        candidate = COMPARABLE.get(word, word)
        slot = {
            "paragraph": no,
            "position": len(slots) + 1,
            "role": role,
            "raw": word,
            "name": simple(word),
            "note": note,
            "comparable": simple(candidate),
        }
        if word in UNCERTAIN:
            slot["issue"] = UNCERTAIN[word]
        if candidate != word:
            slot["qualifier"] = simple(word.replace(candidate, "", 1))
        slots.append(slot)

    for no, text in paragraphs.items():
        step = no - i
        if (k, step) in MANUAL:
            role, items = MANUAL[k, step]
            for word, note in items:
                add(word, note, no, role)
            continue
        if (k, step) in {("W24", 2), ("W24", 4), ("1047:3", 2)}:
            continue
        role = "主列"
        if k == "W24" and step == 3:
            role = "另煎冲和"
        if k.startswith("1053:") and step == 2:
            role = "另服"
            text = text.removeprefix("另：").rsplit("　", 1)[0]
        text = text.split("共為粗末，", 1)[0]
        for match in re.finditer(
            r"([^　（）]+)(?:（([^（）]*)）)?", text.replace("（加）", "")
        ):
            word, note = match[1], match[2] or ""
            if word in ("二末先服。", "蘆根湯煎"):
                continue
            if k == "1047:3" and len(slots) >= 14:
                role = "外用"
            if k == "Z12" and len(slots) >= 11:
                role = "代茶"
            add(word, note, no, role)
            if k == "Z26" and word == "益元散":
                add("辰砂", "七釐", no, "另加")
    inner = [s for s in slots if s["role"] != "外用"]
    return {
        "id": k,
        "visits": visits,
        "paragraphs": [{"paragraph": j, "raw": t} for j, t in paragraphs.items()],
        "slots": slots,
        "members": [s["name"] for s in inner],
        "comparable": [s["comparable"] for s in inner],
        "note": NOTES.get(k, ""),
    }


# 仅在逐案选出的短句上读取。未列者逐字显示，不对整段扫词。
SIGNS = {
    "咳": "咳嗽 頻咳 咳戀 咳痰帶血 咳亦不止 咳劇 咳嗽不揚 微咳 間有咳嗽 稍有咳嗽 咳嗆 久咳 咳嗽延綿兩月 咳嗽年餘 咳嗆突甚 咳嗽至今 咳嗆甚於天明 每痰必嗽",
    "汗出": "有汗 寐覺汗泄 汗少 汗出不快 每醒必汗 獲汗 汗亦不多",
    "!汗出": "無汗 纖毫無汗 汗不能出 汗雖未出",
    "身无汗": "遍體無汗",
    "口渴": "頻渴 渴不多飲",
    "!口渴": "不渴 今不渴 今反不渴",
    "渴欲饮": "頻渴欲飲",
    "头痛": "頭疼",
    "喘": "氣喘",
    "衄": "鼻衄",
    "咽中痛": "咽中作痛",
    "往来寒热": "寒熱往來",
    "脉浮数": "脈浮而數",
}
PROJECTION = {q: fact for fact, quotes in SIGNS.items() for q in quotes.split()}


def verify_input(row, source):
    k, no, title, section, ps, visits, signs = source
    metadata = {"book": no, "title": title, "section": section, "paragraph": visits[0]}
    require(
        row.keys()
        == {
            "id",
            "group",
            "book",
            "source",
            "visit",
            "cohort",
            "facts",
            "evidence",
            "previous",
        },
        (k, "输入字段"),
    )
    require(
        row["id"] == row["group"] == k
        and row["visit"] == 1
        and row["book"] == simple(title)
        and row["source"] == metadata
        and row["previous"] == signs
        and row["cohort"] == ("H1" if ":" in k else "四门"),
        (k, "身份或旧判读"),
    )
    given = []
    for e in row["evidence"]:
        q, pos = e["quote"], e["start"]
        require(
            e.keys() == {"fact", "quote", "start"}
            and q
            and type(pos) is int
            and pos >= 0,
            (k, e),
        )
        if ps:
            require(ps[visits[0]][pos : pos + len(q)] == q, (k, pos, q))
        fact = PROJECTION.get(q, simple(q))
        require(fact == e["fact"], (k, e, fact))
        given.append(fact)
    require(row["facts"] == list(dict.fromkeys(given)), (k, "给证次序"))
    if "cough" in signs:
        require(("咳" in given) == (signs["cough"] == "+"), (k, "H1 咳"))
    require(("!汗出" in given) == (signs["sweat"] == "-"), (k, "明否"))
    if "汗出" in given or "自汗" in given:
        require(signs["sweat"] == "+", (k, "汗出"))
    if "发热" in given or "身热" in given:
        require(signs["heat"] == "+", (k, "发热"))


def check(archives=False):
    inputs = json.loads((DATA / "history_input.json").read_text(encoding="utf-8"))
    sources = list(cases())
    require(len(inputs) == len(sources) == 120, "案数")
    missing, seen = set(), {}
    for row, source in zip(inputs, sources):
        verify_input(row, source)
        k, _, title, _, ps, visits, _ = source
        if ps is None:
            missing.add(title)
            continue
        for word in holdout.windows(ps[visits[0]]):
            require(seen.setdefault(word, k) == k, (k, seen[word], "首段重文"))
    require(not (missing and archives), sorted(missing))
    refs = json.loads((DATA / "history_reference.json").read_text(encoding="utf-8"))
    require(len(refs) == len(inputs), "药列数")
    summary, roles = {}, Counter()
    for row, rx, source in zip(inputs, refs, sources):
        k, no, _, _, ps, visits, _ = source
        ids = [visits[0] + t for t in [1] + EXTRA.get(k, [])]
        require(len(visits) < 2 or max(ids) < visits[1], (k, "混入续诊"))
        saved = {p["paragraph"]: p["raw"] for p in rx["paragraphs"]}
        require(list(saved) == ids, (k, "方段"))
        if ps:
            require(saved == {j: ps[j] for j in ids}, (k, "原药列"))
        require(rx == reference(k, saved, visits), (k, "药位或比较名"))
        require(
            rx["members"]
            and all(re.fullmatch(r"[\u3400-\u9fff]+", x) for x in rx["members"]),
            (k, "药名"),
        )
        roles.update(s["role"] for s in rx["slots"])
        count = summary.setdefault(k[:1] if k[:1] in DOORS else no, Counter())
        count.update(
            案组=1,
            诊次=len(visits),
            有给证=int(bool(row["facts"])),
            给证数=len(row["facts"]),
            药位=len(rx["members"]),
            比较名有别=int(rx["members"] != rx["comparable"]),
        )
    require(sum(row["诊次"] for row in summary.values()) == 216 + 58, "诊次")
    require(
        sum(len(r["facts"]) for r in inputs) == 744
        and sum(len(r["evidence"]) for r in inputs) == 747,
        "观察词与原句",
    )
    require(
        sum(len(rx["members"]) for rx in refs) == 1304 and roles["外用"] == 5,
        "原列药位",
    )
    require(
        sum(any("杏仁" in x for x in rx["members"]) for rx in refs if ":" in rx["id"])
        == 21,
        "H1 原有药名口径",
    )
    return {
        "分组": summary,
        "原段缺档": sorted(missing),
        "原方段数": sum(len(r["paragraphs"]) for r in refs),
        "药位归属": roles,
        "原名数": len({v for r in refs for v in r["members"]}),
        "比较名数": len({v for r in refs for v in r["comparable"]}),
        "名实疑点": sum("issue" in s for r in refs for s in r["slots"]),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", required=True)
    parser.add_argument(
        "--archives", action="store_true", help="要求四门的三份本地网页均可回读"
    )
    args = parser.parse_args()
    print(json.dumps(check(args.archives), ensure_ascii=False, indent=2))
