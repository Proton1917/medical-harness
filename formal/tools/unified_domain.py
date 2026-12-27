"""按完整路径回查目录、查漏前的两表与当前两表。默认离线，只读。"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
import csv
from html import unescape
from itertools import combinations, product
from pathlib import Path
import re
from urllib.parse import unquote

ROOT = Path(__file__).resolve().parents[2]
DOC = ROOT / "docs" / "统一理论"
SHEET = DOC / "书目范围.tsv"
CHAPTER = DOC / "书目边界与未覆盖学说.md"
BASE = "https://jicheng.tw/tcm/book/"
TOPICS = ("經脈|經絡", "運氣|六氣", "舌", "諸病源候論|三因", "病傳|傳變|預後|生死|死生",
          "推拿|按摩", "太平惠民和劑局方", "眼科|目科")
LOCAL = set("重廣補注黃帝內經素問 靈樞 八十一難經 傷寒論（宋本） 金匱要略方論 溫病條辨 神農本草經_1".split())
SAMPLES = {
    "經絡彙編": ("經絡統序", "其脈之直行大隧者為經，其脈之分派交經者為絡"),
    "素問六氣玄珠密語": ("天元定化紀篇", "假令厥陰司天左少陰右太陽也", "凡木火金水運皆北正司天只土運南正司天也"),
    "臨症驗舌法": ("驗舌分臟腑配主方法", "青而滑潤者，非膽腑氣怯，即肝臟氣虛也。", "驗舌決生死法", "一、舌如鏡面者，危。"),
    "諸病源候論": ("七、風痙候", "由風邪傷於太陽經，復遇寒濕，則發痙也。"),
    "推拿抉微": ("節錄夏英白先生推拿凡例", "若治兒熱症，醫者可用大指尖，勿將指頭箕斗紋處推拿。"),
    "太平惠民和劑局方": ("靈寶丹", "入芒硝者名破棺丹"),
    "秘傳眼科龍木論": ("二·眼敘論", "骨之精為瞳子。屬腎。筋之精為黑眼。屬肝。", "四·五輪歌", "黑睛屬腎水輪深"),
}
HEAD = ["页题", "作者栏", "朝代栏", "年份栏", "底本栏", "页首所见"]
FIELDS = ["列次", "原站栏目", "原站题名", "电子本", "首列", "同题候核首列", "底本入库", "查漏前总目",
          "查漏前外证", "检索题域", "本次处理", *HEAD, "地址"]


def require(ok, label):
    if not ok:
        raise ValueError(f"书目复查未过　{label}")


def text_only(raw):
    return " ".join(unescape(re.sub(r"<[^>]*>", "", raw)).split())


def directory(path):
    """保留原始次序。丛书内既是链接又是上层的条目，计自身一次。"""
    body = path.read_text(encoding="utf8").split('data-type="booklist">', 1)[1].split("</main>", 1)[0]
    rows, stack = [], []
    for raw in body.splitlines():
        line = raw.strip()
        if line.startswith("<li>"):
            m = re.fullmatch(r'<li><a(?: href="([^"]+)/index.html")?>([^<]+)</a>(?: [*]+)?(</li>)?', line)
            require(m, line)
            key, label, closed = m.groups()
            if key:
                rows.append(("/".join(stack), label, key))
            if not closed:
                stack.append(label)
        elif line == "</li>":
            stack.pop()
        else:
            require(line in ("", "<ol>", "</ol>", "<ol></ol>"), line)
    require(not stack and len(rows) == body.count("href="), "目录层级或链接")
    return rows


def header(path):
    raw = path.read_bytes()
    text = raw.decode("utf8", errors="ignore").split("<main ", 1)[1]
    head, tail = text.split("</header>", 1)
    name = text_only(re.search(r"<h1[^>]*>(.+?)</h1>", head)[1])
    fields = {k: text_only(v) for k, v in re.findall(r"<dt>(.+?)</dt><dd>(.+?)</dd>", head)}
    state = "仅元数据" if tail.lstrip().startswith("</main>") else "见篇段"
    require(state == "仅元数据" or "data-sec=" in tail, name)
    return [name, *(fields.get(k, "未列") for k in ("作者", "朝代", "年份", "底本")), state], text_only(tail)


def read_tsv(path):
    with path.open(encoding="utf8", newline="") as src:
        yield from csv.DictReader(src, delimiter="\t")


def references(folder):
    """各表分别按整页键复查。题名重叠和子目录前缀均不触发。"""
    first, second = {}, defaultdict(set)
    kinds, pages = {}, []
    for row in read_tsv(folder / "学说与文献.tsv"):
        kinds[row["标识"]] = row["类别"]
        if row["类别"] == "电子本":
            pages.append(row)
    for row in pages:
        key = row["标识"].removeprefix("本/")
        require(row["出处"] == BASE + key + "/index.html" and key not in first, key)
        first[key] = {kinds[k] for k in row["关联"].split(",")}
    for row in read_tsv(folder / "外部书证.tsv"):
        url = unquote(row["地址或文献号"]).split("#", 1)[0]
        if url.startswith(BASE) and url != BASE and url != BASE + "index.html":
            key = row["文献或电子页"]
            require(url == BASE + key + "/index.html", key)
            second[key].add(row["类别"])
    return first, second


def group(items):
    return "、".join(sorted(items))


def stem(key):
    # 此步只产生需要再辨的相邻记录，不改变来源身份。
    return re.sub(r"_(?:\d+|條列版)(?=/|$)", "", key)


def derive(rows, first, second, heads):
    num, similar = {}, defaultdict(list)
    for n, (_, _, key) in enumerate(rows, 1):
        if key not in num:
            num[key] = n
            similar[stem(key)].append(n)
    selected, hits = {}, defaultdict(set)
    for i, words in enumerate(TOPICS, 1):
        for _, title, key in rows:
            if re.search(words, title):
                hits[key].add(str(i))
                if i not in selected and key not in first and key not in second and key not in selected.values():
                    selected[i] = key
    require(selected == dict(zip([1, 2, 3, 4, 6, 7, 8], SAMPLES)), selected)
    for n, (category, label, key) in enumerate(rows, 1):
        others = ",".join(str(v) for v in similar[stem(key)] if v != num[key])
        head = heads.get(key, [""] * len(HEAD))
        if key in selected.values():
            status = "抽查篇段"
        elif head[-1] == "仅元数据":
            status = "题头后无正文"
        elif hits[key]:
            status = "题录候查"
        elif key in heads:
            status = "辨认版本"
        elif key in first or key in second:
            status = "沿原记录"
        else:
            status = "未逐书核"
        row = [str(n), category, label, key, str(num[key]), others, "是" if key in LOCAL else "",
               group(first.get(key, set())), group(second.get(key, set())), group(hits[key]), status,
               *head, BASE + key + "/index.html"]
        require(len(FIELDS) == len(row), key)
        yield dict(zip(FIELDS, row))


def check_math():
    # 从本地原句独立读取六组，不用定理中的枚举表生成答案。
    line = (ROOT / "corpus" / "黄帝内经.txt").read_text(encoding="utf8").splitlines()[1361]
    names = ["少陰", "太陰", "少陽", "陽明", "太陽", "厥陰"]
    sides = {q: (l, r) for q, l, r in re.findall(r"見(..)，左(..)，?右(..)。", line)}
    require(len(sides) == 6 and all(sides[q] == (names[(i+1)%6], names[i-1])
                                   for i, q in enumerate(names)), sides)
    misses = Counter(names[n % 6] for n in range(60) if sides[names[n % 6]][n % 5 == 0] != sides[names[n % 6]][0])
    require(misses == Counter({k: 2 for k in names}), misses)
    # 用同一个两项表全枚举两种读法。分别重算最小交闭包和不同单选向量不能同支的下界。
    counts = defaultdict(list)
    for both in (False, True):
        for n in range(1, 5):
            xs = range(1 << n)
            masks = set(product(xs, repeat=2))
            either = {(a, b) for a, b in masks if (a | b) == xs[-1] and (both or not a & b)}
            relaxed = {(a, b) for a, b in masks if both or not a & b}
            meets = {(a & c, b & d) for (a, b), (c, d) in product(either, repeat=2)}
            singles = {(a, a ^ xs[-1]) for a in xs}
            require(meets == relaxed and len(meets) == (4 if both else 3)**n, "包络")
            require(all((a & c, b & d) not in either for (a, b), (c, d) in combinations(singles, 2)), "下界")
            cover = set()
            for l, r in singles:
                part = {(a, b) for a, b in relaxed if l & a == l and r & b == r}
                require(all((a & c, b & d) in part for (a, b), (c, d) in combinations(part, 2)), "逐支取交")
                cover |= part
            require(cover == either and len(cover) == (3 if both else 2)**n, "逐支覆盖")
            reading = "至少一项" if both else "恰一项"
            counts[n].append(f"{reading} {len(either)}→{len(meets)}")
    for n, totals in counts.items():
        print(f"青而滑润 {n} 次，单后件放宽前后联合答案数", "，".join(totals))
    return "".join(q + "司天左" + sides[q][0] + "右" + sides[q][1] + "也" for q in names[-1:] + names[:-1])


def verify(index=None, sample_dir=None):
    rows = list(read_tsv(SHEET))
    raw = [(r["原站栏目"], r["原站题名"], r["电子本"]) for r in rows]
    if index:
        require(directory(index) == raw, "原站全部列次")
    one = {r["电子本"]: r for r in rows if r["列次"] == r["首列"]}
    first, second = ({k: set(r[f].split("、")) for k, r in one.items() if r[f]}
                     for f in ("查漏前总目", "查漏前外证"))
    heads = {k: [r[f] for f in HEAD] for k, r in one.items() if r["页题"]}
    require(rows == list(derive(raw, first, second, heads)), "逐列、版本互见、抽样")
    require((len(rows), len(one), len(first), len(second), len(first.keys() & second.keys()))
            == (1480, 1362, 129, 95, 91), "目录及查漏前两表")
    require(LOCAL <= first.keys(), "底本")
    rest = (first.keys() | second.keys()) - LOCAL
    questions = {k for k in rest if "新题" in first.get(k, ()) or "逐题书证" in second.get(k, ())}
    notes = {k for k in rest - questions if first.get(k, set()) & {"校读书证", "补证"}}
    require((len(questions), len(notes), len(rest - questions - notes)) == (77, 35, 14), "原有接触程度")
    require(len(heads) == 49 and Counter(r["本次处理"] for r in one.values()) ==
            {"抽查篇段": 7, "题录候查": 31, "题头后无正文": 6, "辨认版本": 5,
             "沿原记录": 133, "未逐书核": 1180}, "题头与查用程度")
    groups = Counter(stem(k) for k in one)
    require(Counter(n for n in groups.values() if n > 1) == {2: 79, 3: 3}, "候核分组")
    current = references(DOC)
    for old, now in zip((first, second), current):
        require(all(v <= now.get(k, set()) for k, v in old.items()), "原有来源位置或用途改变")
    text = CHAPTER.read_text(encoding="utf8")
    quote = check_math()
    for key, parts in SAMPLES.items():
        require(all(x in text for x in parts), key)
    require(quote in text, "六组左右")
    if sample_dir:
        for key, expected in heads.items():
            actual, body = header(sample_dir / (key.replace("/", "·") + ".html"))
            require(actual == expected and all(x in body for x in SAMPLES.get(key, ())), key)
            if key == "素問六氣玄珠密語":
                require(quote in body, "外书六组左右")
    screened = [r for r in one.values() if r["检索题域"]]
    require(len(screened) == 39 and all(r["页题"] and not (r["查漏前总目"] or r["查漏前外证"])
                                         for r in screened), "查漏书目")
    require(len({r["页题"] for r in screened}) == 37 and
            len({(r["页题"], r["作者栏"]) for r in screened}) == 38, "题名与作者")
    require([sum(str(i) in r["检索题域"] for r in screened) for i in range(1,9)] ==
            [5,8,6,3,0,6,2,9], "各检索题域")
    for label, n in [("傷科",19),("喉科",22),("口齒科",3),("養生類",49)]:
        keys = {k for category, _, k in raw if label in category.split("/")}
        require(len(keys) == n and keys.isdisjoint(first) and keys.isdisjoint(second), label)
    print("目录列次", len(rows), "电子本路径", len(one), "原总目", len(first), "原外证", len(second),
          "原并集", len(first.keys() | second.keys()), "题录筛得", len(screened), "抽查", len(SAMPLES))
    print("当前两表在目录中涉及", len((current[0].keys() | current[1].keys()) & one.keys()),
          "六组左右及六十岁、验舌两读各一至四诊核对通过")
    return one, current


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--index", type=Path, help="原站典籍目录的本地网页")
    p.add_argument("--sample-dir", type=Path, help="本地题头摘本目录，文件名为电子本键，斜线改中点")
    p.add_argument("--edition", help="完整电子本键")
    p.add_argument("--topic", choices=list("12345678"), help="按事先规定的题名字串检索")
    p.add_argument("--check", action="store_true", help="复核全表与有限算例，默认执行")
    a = p.parse_args()
    one, (first, second) = verify(a.index, a.sample_dir)
    if a.edition or a.topic:
        count = 0
        for k, row in one.items():
            if a.edition and k != a.edition or a.topic and a.topic not in row["检索题域"]:
                continue
            print(row["首列"], k, row["作者栏"], row["本次处理"],
                  "当前总目", group(first.get(k, set())) or "未见", "当前外证", group(second.get(k, set())) or "未见")
            count += 1
        print("命中电子本", count)


if __name__ == "__main__":
    main()
