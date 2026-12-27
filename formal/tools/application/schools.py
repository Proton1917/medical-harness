"""分家条文的有据推导、开放投影和对应撤项。所有映射只在当前题内使用。"""

import argparse
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, product
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "formal/tools"))
from global_solver import implies, opposite, solve, verify

FILES = dict(素="corpus/黄帝内经.txt", 难="corpus/难经.txt", 仲="corpus/伤寒杂病论.txt",
             金="corpus/伤寒杂病论.txt", 吴="corpus/温病条辨.txt",
             叶="docs/统一理论/卫气营血与三焦.md", 杂="docs/统一理论/内伤外感与八纲.md")
RULES = defaultdict(list)


def require(ok, message):
    if not ok:
        raise ValueError(str(message))


@lru_cache(None)
def lines(path):
    return (ROOT / path).read_text(encoding="utf-8").splitlines()


def source(ref):
    path, n = FILES[ref[0]], int(ref[1:])
    quote = lines(path)[n - 1]
    require(quote, ref)
    return {"location": f"{path}#L{n}", "text": quote}


def add(topic, school, refs, needs, gives, bridge=""):
    rows = RULES[topic]
    rows.append(dict(id=topic + str(len(rows) + 1), school=school, refs=refs.split(),
                     needs=needs.split(), gives=gives.split(), bridge=bridge))


# 原有 Lean 条件表。不同规则中的“属火”“属热”各自共用一个后件。
def mechanisms():
    text = "\n".join(lines("formal/MedicalHarness/Studies/SW74D.lean"))
    rows = re.findall(r'⟨(1959|1960|1961), \[(.+?)\], ⟨\.relation, "(属.+?)"⟩⟩', text)
    require(len(rows) == 19, "SW74D.classify")
    for n, signs, target in rows:
        needs = re.findall(r'⟨\.sign, "(.+?)"⟩', signs)
        require(needs, signs)
        add("病机", "素问", "素"+n, " ".join(needs), target)


mechanisms()
J = "不更衣 内实 大便难"
W = "温病 -暑温 -湿温 -温疟 面目俱赤 语声重浊 呼吸俱粗 大便闭 小便涩 舌苔老黄 但恶热 -恶寒 日晡益甚"
H = "面赤 口干 喜笑 脐上动气 脐上按之牢若痛 烦心 心痛 掌中热而啘"
add("归属", "仲景", "仲769", J, "仲阳明")
add("归属", "仲景", "仲912", "服前食谷欲呕", "仲阳明")
add("归属", "仲景", "仲1289", "历经后本次复核 不愈", "-仲阳明")
add("归属", "吴氏", "吴444", W, "吴阳明 当前中焦")
for label in ("暑温", "湿温", "温疟"):
    add("归属", "吴氏", "吴88 吴92", label, "温病")
add("归属", "吴氏", "吴92", "温病", "起病上焦")
add("归属", "吴氏", "吴444", "-温病", "-吴阳明")
add("归属", "难经", "难103", "假令 得心脉 "+H, "归心")
add("归属", "难经", "难103", "假令 得心脉 "+" ".join(map(opposite, H.split())), "-归心")
add("归属", "合读", "吴444 难103", "面目俱赤", "面赤", "同次面诊")
add("归属", "试设", "吴444 仲769", "仲阳明", "吴阳明", "仲推吴")
add("归属", "试设", "吴444 仲769", "吴阳明", "仲阳明", "吴推仲")

add("传变", "仲景", "仲282", "太阳阳明合病", "预期自下利 葛根汤")
add("传变", "试设", "仲282 仲284", "预期自下利", "下利", "同刻兑现")
add("传变", "仲景", "仲284", "太阳阳明合病 -下利 但呕", "葛根加半夏汤")
add("传变", "仲景", "仲299", "太阳阳明合病 喘 胸满", "不可下 宜麻黄汤")
add("传变", "仲景", "仲333", "二阳并病 太阳证不罢", "不可下 可小发汗")
add("传变", "仲景", "仲333", "二阳并病 太阳初得 发汗不彻 同次发作 前诊早于本诊",
    "转属阳明 续微汗 不恶寒")
for action in ("发汗", "下", "利小便"):
    add("传变", "仲景", "仲769", "前诊太阳病 同次发作 前诊早于本诊 "+action,
        "亡津液 胃中干燥 转属阳明")
add("传变", "吴氏", "吴446", "前诊上焦病 未治 同次发作 前诊早于本诊 顺传至本诊", "中焦胃脾")
add("传变", "吴氏", "吴446", "前诊中焦病 未治 同次发作 前诊早于本诊 顺传至本诊", "下焦肝肾")
add("传变", "金匮", "金1534", "痼疾 复加卒病", "先卒后痼")
add("传变", "金匮", "金2929", "妇人 吐涎沫 医反下之 心下即痞", "先治吐涎沫 小青龙汤")
add("传变", "金匮", "金2929", "妇人 吐涎沫 医反下之 心下即痞 同次发作 前诊早于本诊 涎沫已止",
    "乃治痞 泻心汤")

Y = "太阴温病 寸脉大 舌绛而干 反不渴"
E = "叶文适用 烦渴 烦热 舌心干 四边红 中心黄或白"
add("分层", "吴氏", "吴153 吴154", Y, "热入营 清营汤去黄连")
add("分层", "吴氏", "吴272 吴273", "头痛 微恶寒 面赤 烦渴 舌白 脉濡而数", "太阴伏暑 -吴注伤寒")
for n, extra, answer in [
    (274, "舌白 -有汗", "吴气分 表实 银翘散三十八支"),
    (276, "舌赤 -有汗", "吴血分 表实 银翘散三十九支"),
    (278, "舌白 有汗", "吴气分 表虚 银翘散四十首支"),
    (280, "舌赤 汗多", "吴血分 表虚 加减生脉散")]:
    add("分层", "吴氏", f"吴{n} 吴{n+1}", "太阴伏暑 口渴 "+extra, answer)
add("分层", "吴氏", "吴612", "暑温蔓延三焦 舌滑微黄 邪在气分", "三石汤")
add("分层", "吴氏", "吴612", "暑温蔓延三焦 邪气久留 舌绛苔少 热搏血分", "加味清宫汤")
add("分层", "吴氏", "吴612", "暑温蔓延三焦 神识不清 热闭内窍", "先紫雪丹再清宫汤")
add("分层", "章注", "叶18", "章注适用 温病初感发热 微恶寒", "在卫")
add("分层", "叶氏", "叶37", "叶文适用 叶热传营 初传 绛中兼黄白", "气分余邪")
add("分层", "叶氏", "叶45", E, "-叶血分")
add("分层", "合读", "吴154 叶37", "热入营", "叶热传营", "同诊入营")
add("分层", "合读", "叶45 吴277", "-叶血分", "-吴血分", "同诊血分")
add("分层", "试设", "叶45 吴276", "四边红", "舌赤", "边红作舌赤")

# 两个时点恰覆盖所问时段，齐作与分作均可不成立。
add("内外", "李氏", "杂13", "甲寒 甲热 乙寒 乙热", "齐作")
for t, u in (("甲", "乙"), ("乙", "甲")):
    add("内外", "李氏", "杂13", f"{t}寒 -{t}热 -{u}寒 {u}热", "分作")
    add("内外", "李氏", "杂13", f"{t}寒 {t}热", "-分作")
    for x in ("寒", "热"):
        add("内外", "李氏", "杂13", f"-{t}{x}", "-齐作")
for x in ("寒", "热"):
    add("内外", "李氏", "杂13", f"-甲{x} -乙{x}", "-分作")
add("内外", "李氏", "杂13", "外伤寒邪所述表段", "甲寒 甲热 乙寒 乙热")
add("内外", "李氏", "杂13", "内伤不足躁作型", "分作")
add("内外", "程氏", "杂16", "伤寒初客太阳 头痛 发热 恶寒", "程表寒 外感")
add("内外", "张氏", "杂15", "寒邪在表", "身热 -汗出")
add("内外", "张氏", "杂15", "饮食内伤 气滞而积", "脾实")
add("内外", "张氏", "杂15", "饮食内伤 不能运化", "脾虚")
add("内外", "合读", "杂13 杂16", "甲热", "发热", "甲热作发热")
add("内外", "合读", "杂13 杂16", "甲寒", "恶寒", "甲寒作恶寒")
add("内外", "试设", "杂16 杂15", "程表寒", "寒邪在表", "表寒同指")
add("内外", "试设", "仲597", "微盗汗", "汗出", "同段计汗")
add("内外", "仲景", "仲866", "脉浮而迟 表热里寒 下利清谷", "四逆汤")

B = "咳逆倚息 短气 不得卧 形如肿"
C = "秋湿内伏 冬寒外加 脉紧无汗 恶寒身病 喘咳稀痰 胸满舌白滑 恶水不欲饮"
R = "喘咳息促 吐稀涎 脉洪数 右大于左 喉哑"
for needs, answer in [("素盛今瘦 水走肠间 沥沥有声", "痰饮"),
                      ("饮后 水流胁下 咳唾引痛", "悬饮"),
                      ("饮水流行归于四肢 当汗出而不汗出 身体疼重", "溢饮"), (B, "支饮")]:
    add("饮病", "金匮", "金2170", needs, answer)
add("饮病", "金匮", "金2195", "支饮", "喘 不能卧 短气 脉平")
add("饮病", "金匮", "金2197", "痰饮", "温药和之")
add("饮病", "金匮", "金2199", "心下有痰饮 胸胁支满 目眩", "苓桂术甘汤")
add("饮病", "金匮", "金2204", "短气 微饮", "当从小便去之 苓桂术甘汤 肾气丸")
add("饮病", "金匮", "金2222", "溢饮", "当发其汗 大青龙汤 金匮小青龙汤")
add("饮病", "金匮", "金2243", "支饮 胸满", "厚朴大黄汤")
add("饮病", "金匮", "金2248 金1904", "支饮 不得息", "金匮葶苈大枣泻肺汤")
add("饮病", "金匮", "金1905 金1906", "选金匮十二之二十七本", "金匮枣十二枚 顿服")
add("饮病", "吴氏", "吴1197 吴1198", "选吴四十九本", "吴枣五枚 分二次服")
add("饮病", "试设", "金1905 吴1197", "吴枣五枚", "-金匮枣十二枚", "两本同一剂")
add("饮病", "吴氏", "吴1206", "吴释胸中微饮 外饮治脾", "吴释苓桂术甘")
add("饮病", "吴氏", "吴1206", "吴释胸中微饮 内饮治肾", "吴释肾气丸")
add("饮病", "吴氏", "吴1184", "本条喘咳痰稀 不欲饮水 胸满腹胀 舌白", "伏湿痰饮")
add("饮病", "吴氏", "吴1185", "脉紧无汗", "遇寒而发")
add("饮病", "吴氏", "吴1185", "自汗脉数", "遇风而发 -作火数")
add("饮病", "吴氏", "吴1195", "支饮上壅胸膈 阻肺下降", "呼息难通")
add("饮病", "合读", "金2170 金2248 吴1194 吴1206", "支饮", "吴支饮", "同诊支饮")
add("饮病", "吴氏", "吴1194 吴1195", "吴支饮 不得息", "急泻肺中壅塞 吴葶苈大枣泻肺汤")
add("饮病", "吴氏", "吴1198", "本次已服吴四十九 四十九得效", "减其制")
add("饮病", "吴氏", "吴1198", "本次已服吴四十九 -四十九得效", "再作服")
add("饮病", "吴氏", "吴1198", "本次已服吴四十九 衰其大半", "止")
add("饮病", "吴氏", "吴1183 吴1185", C, "吴小青龙汤 外发寒 内蠲饮")
add("饮病", "吴氏", "吴1183 吴1185", "本条秋湿冬寒 脉数有汗", "小青龙去麻辛")
add("饮病", "吴氏", "吴1183 吴1185", "本条秋湿冬寒 大汗出", "倍桂枝 减干姜 加麻黄根")
add("饮病", "吴氏", "吴1188", "本次已服吴四十七原方 四十七得效", "缓后服")
add("饮病", "吴氏", "吴1188", "本次已服吴四十七原方 服后不知", "再服")
add("饮病", "吴氏", "吴1189 吴1190 吴1191", R, "热饮 麻杏石甘汤 辛凉甘淡法")
add("饮病", "吴氏", "吴1193", "本次已服吴四十八 喉亮", "达到喉亮之度")

# 只取同一制本的方题、药位及方后原句。回指歧义的肾气丸另列。
FORMULAS = {
    "吴小青龙汤": ("吴1186", "吴1187", "吴1188"),
    "麻杏石甘汤": ("吴1191", "吴1192", "吴1193"),
    "金匮葶苈大枣泻肺汤": ("金1904", "金1905", "金1906"),
    "厚朴大黄汤": ("金2244", "金2245", "金2246"),
    "吴葶苈大枣泻肺汤": ("吴1196", "吴1197", "吴1198"),
    "苓桂术甘汤": ("金2200", "金2201", "金2202"),
    "葛根汤": ("仲278", "仲279", "仲280"),
    "葛根加半夏汤": ("仲285", "仲286", "仲287"),
}


def subsets(items):
    for n in range(len(items)+1):
        yield from combinations(items, n)


def active(topic, bridges, school=None):
    return [row for row in RULES[topic] if (not row["bridge"] or row["bridge"] in bridges)
            and (school is None or row["school"] == school)]


def clauses(rows):
    return [dict(id=r["id"], sources=r["refs"],
                 clauses=[implies(r["needs"], out) for out in r["gives"]]) for r in rows]


def forward(rows, given):
    """仅按规则明示方向传递。保留所有触发路径，不将反证当作原文明言。"""
    facts, trace = set(given), {}
    while True:
        n = len(facts)
        for r in rows:
            if facts.issuperset(r["needs"]):
                trace[r["id"]] = r["gives"]
                facts.update(r["gives"])
        if len(facts) == n:
            return dict(known=sorted(facts), fired=trace,
                        formula_lines={f: list(refs) for f, refs in FORMULAS.items() if f in facts})


def literals(names, bits):
    return [k if v else opposite(k) for k, v in zip(names, bits)]


def report(topic, given, ask, bridges, case, replay=None):
    rows = RULES[topic]
    names = {x.removeprefix("-") for row in rows for x in row["needs"] + row["gives"]}
    opts = {row["bridge"] for row in rows if row["bridge"]}
    require(set(bridges) <= opts and len(set(bridges)) == len(bridges), "对应条件不在本题或有重复")
    require(0 < len(ask) <= 6 and set(ask) <= names and len(set(ask)) == len(ask),
            "所问须为一至六个不同的本题坐标")
    require(all(x.removeprefix("-") in names for x in given), "输入不在本题")
    require(case.strip(), "记录标识为空")
    tests = {}

    def test(label, theory, assumptions):
        if replay is None:
            cert = solve(theory, assumptions=assumptions)
        else:
            cert = replay["certificates"][label]
            require(verify(theory, cert, [], assumptions), label)
        tests[label] = cert
        return cert["status"] == "sat"

    def panel(label, part):
        theory = clauses(part)
        vectors = []
        for bits in product((False, True), repeat=len(ask)):
            v = literals(ask, bits)
            if test(label + "/" + ",".join(v), theory, given + v):
                vectors.append(v)
        if not vectors:
            return dict(answers=[], conflict=True)
        return dict(answers=vectors, conflict=False, forced=sorted(set.intersection(*map(set, vectors))),
                    derived=forward(part, given))

    local = {s: panel(s, active(topic, (), s)) for s in sorted({r["school"] for r in rows if not r["bridge"]})}
    panels = {",".join(bs): panel("合读/" + ",".join(bs), active(topic, bs)) for bs in subsets(bridges)}
    base, joint = panels[""], panels[",".join(bridges)]
    lost = []
    for v in base["answers"]:
        if v not in joint["answers"]:
            blocked = [bs for bs in subsets(bridges) if v not in panels[",".join(bs)]["answers"]]
            lost.append(dict(answer=v, minimal=[list(x) for x in blocked
                                                 if not any(set(y) < set(x) for y in blocked)]))
    # 固定已选读法，给一个按包含关系极小的矛盾输入及每次撤项的完整见证。
    core = None
    if joint["conflict"]:
        theory = clauses(active(topic, bridges))
        core = list(dict.fromkeys(given))
        for i, x in enumerate(core[:]):
            reduced = [y for y in core if y != x]
            if not test(f"试撤/{i}", theory, reduced):
                core = reduced
        require(not test("冲突核", theory, core), "冲突核")
        for x in core:
            require(test("撤去/"+x, theory, [y for y in core if y != x]), x)
    refs = {ref for row in rows for ref in row["refs"]}
    for row in rows:
        for target in row["gives"]:
            refs.update(FORMULAS.get(target, ()))
    result = dict(case=case, topic=topic, given=given, ask=ask, bridges=bridges, rules=rows,
                  sources={ref: source(ref) for ref in sorted(refs)}, local=local,
                  panels=panels, joint=joint, lost=lost, input_core=core, certificates=tests)
    if replay is not None:
        require(result == replay, "证书与原题或推导不一致")
    return result


def single(topic, given, target, expected, options=""):
    data = report(topic, given.split(), [target], options.split(), "条文检验")
    require([v[0] for v in data["joint"]["answers"]] == expected.split(), (topic, given, target))
    return data


def check():
    # 十九条按原文顺序逐句核对。“胘”沿用原字，不产生泛化替换。
    parts = []
    for n in (1959, 1960, 1961):
        parts.extend(re.findall(r'諸([^。]+?)，皆屬於(.)。', source("素"+str(n))["text"]))
    require(len(parts) == 19 and len({r["gives"][0] for r in RULES["病机"]}) == 12, "病机范围")
    tests = 0
    for row, (raw, word) in zip(RULES["病机"], parts):
        needs, (label,) = row["needs"], row["gives"]
        require(label == "属"+word.translate(str.maketrans("腎濕熱風","肾湿热风")), raw)
        require(raw.replace("，", "").replace("病水液", "水液").replace("病胕", "胕")
                .translate(str.maketrans("風氣鬱濕腫滿熱癢瘡洩嘔慄喪痙項強衝脹聲驚駭轉渾濁暴註",
                                        "风气郁湿肿满热痒疮泄呕栗丧痉项强冲胀声惊骇转浑浊暴注"))
                == "".join(needs), raw)
        single("病机", " ".join(needs), label, label)
        for x in needs:
            single("病机", label, x, "-"+x+" "+x)
            single("病机", " ".join(y for y in needs if y != x), label, "-"+label+" "+label)
            tests += 1
    single("病机", "痉 项强 暴强直", "属湿", "属湿")
    single("病机", "痉 项强 暴强直", "属风", "属风")
    seeds = {r["gives"][0]: r["needs"] for r in RULES["病机"]}
    for labels in subsets(list(seeds)):
        signs = [x for label in labels for x in seeds[label]]
        known = set(forward(RULES["病机"], signs)["known"])
        require(known.intersection(seeds) == set(labels), labels)
    single("归属", J, "吴阳明", "-吴阳明 吴阳明")
    single("归属", W, "仲阳明", "-仲阳明 仲阳明")
    single("归属", W.replace("-湿温", "湿温"), "吴阳明", "-吴阳明 吴阳明")
    single("归属", J+" 历经后本次复核 不愈", "仲阳明", "")
    single("归属", "假令 得心脉 "+" ".join(map(opposite, H.split())), "归心", "-归心")
    h = "假令 得心脉 "+H.replace("面赤", "面目俱赤")
    single("归属", h, "归心", "-归心 归心")
    single("归属", h, "归心", "归心", "同次面诊")
    single("传变", "太阳阳明合病 -下利 但呕", "葛根加半夏汤", "葛根加半夏汤")
    single("传变", "太阳阳明合病 -下利 但呕", "葛根加半夏汤", "", "同刻兑现")
    single("传变", "二阳并病 太阳证不罢", "不可下", "不可下")
    single("传变", "前诊太阳病 同次发作 前诊早于本诊 下", "转属阳明", "转属阳明")
    single("传变", "前诊太阳病 -同次发作 前诊早于本诊 下", "转属阳明", "-转属阳明 转属阳明")
    single("传变", "痼疾 复加卒病", "先卒后痼", "先卒后痼")
    single("分层", "章注适用 温病初感发热 微恶寒", "在卫", "在卫")
    single("分层", "头痛 微恶寒 面赤 烦渴 舌白 脉濡而数 口渴 -有汗", "吴气分", "吴气分")
    single("分层", Y+" 叶文适用 初传 绛中兼黄白", "气分余邪", "气分余邪", "同诊入营")
    single("分层", "暑温蔓延三焦 舌滑微黄", "三石汤", "-三石汤 三石汤")
    single("分层", "暑温蔓延三焦 舌滑微黄 邪在气分", "三石汤", "三石汤")
    single("分层", E+" 太阴伏暑 口渴 -有汗", "吴血分", "", "同诊血分 边红作舌赤")
    single("内外", "伤寒初客太阳 头痛 发热 恶寒 微盗汗", "身热", "", "表寒同指 同段计汗")
    single("内外", "饮食内伤 气滞而积", "脾实", "脾实")
    single("内外", "饮食内伤", "脾虚", "-脾虚 脾虚")
    phases = defaultdict(int)
    for a, b, c, d in product((False, True), repeat=4):
        given = literals(["甲寒", "甲热", "乙寒", "乙热"], [a, b, c, d])
        v = report("内外", given, ["齐作", "分作"], [], "两时点")["joint"]["answers"]
        expected = [a and b and c and d, (a or c) and (b or d) and not (a and b or c and d)]
        require(v == [literals(["齐作", "分作"], expected)], given)
        phases[tuple(expected)] += 1
    pairs = defaultdict(list)
    for a, b in product(("", "寒", "热"), repeat=2):
        if a or b:
            text = ("表"+a if a else "") + ("里"+b if b else "")
            pairs["".join(sorted(set(text)))].append(text)
    require([p for p in pairs.values() if len(p)>1] == [["表寒里热", "表热里寒"]], "程氏八言")
    single("饮病", B, "脉平", "脉平")
    single("饮病", B+" 不得息", "金匮葶苈大枣泻肺汤", "金匮葶苈大枣泻肺汤")
    single("饮病", "选金匮十二之二十七本 选吴四十九本", "顿服", "", "两本同一剂")
    single("饮病", "吴释胸中微饮 内饮治肾", "吴释肾气丸", "吴释肾气丸")
    single("饮病", "本条喘咳痰稀 不欲饮水 胸满腹胀 舌白", "吴小青龙汤", "-吴小青龙汤 吴小青龙汤")
    require("十二枚" in source("金1905")["text"] and "頓服" in source("金1906")["text"]
            and "五枚" in source("吴1197")["text"] and "分二次服" in source("吴1198")["text"], "制本")
    # 病机消元。只问五项给证时的有据路径，以〔12.14〕脉平和〔12.27〕主方作联合输出。
    expanded = active("饮病", ["同诊支饮"])
    for sub in subsets((B+" 不得息").split()):
        got = forward(expanded, sub)["known"]
        present = set(B.split()) <= set(sub)
        direct = (present, present and "不得息" in sub, present and "不得息" in sub)
        require(tuple(x in got for x in ("脉平", "金匮葶苈大枣泻肺汤", "吴葶苈大枣泻肺汤")) == direct, sub)
    # 排除病机后仍保留五项的直连可行，但明给病名时失去这条通路。
    given = ["支饮", "不得息"]
    require("吴葶苈大枣泻肺汤" in forward(expanded, given)["known"]
            and not set(B.split()) <= set(given), "明给支饮")
    single("饮病", B+" 不得息", "吴葶苈大枣泻肺汤", "-吴葶苈大枣泻肺汤 吴葶苈大枣泻肺汤")
    q = report("饮病", (B+" 不得息").split(),
               ["支饮", "吴支饮", "金匮葶苈大枣泻肺汤", "吴葶苈大枣泻肺汤"], ["同诊支饮"], "同诊试设")
    require(len(q["lost"]) == 2 and len(q["joint"]["answers"]) == 1, "投影")
    require(all(x["minimal"] == [["同诊支饮"]] for x in q["lost"]), "极小对应")
    report(q["topic"], q["given"], q["ask"], q["bridges"], q["case"], q)
    for status in ("sat", "unsat"):
        cert = next(c for c in q["certificates"].values() if c["status"] == status)
        if status == "sat":
            cert["model"]["短气"] = False
        else:
            cert["proof"] = [-1]
        try:
            report(q["topic"], q["given"], q["ask"], q["bridges"], q["case"], q)
        except ValueError:
            pass
        else:
            raise ValueError("未拒绝改动的证书")
        if status == "sat":
            cert["model"]["短气"] = True
    for part, target, options in [(B+" 不得息", "吴葶苈大枣泻肺汤", "同诊支饮"),
                                  (C, "吴小青龙汤", ""), (R, "麻杏石甘汤", "")]:
        for sub in subsets(part.split()):
            got = forward(active("饮病", options.split()), sub)["known"]
            require((target in got) == (len(sub) == len(part.split())), sub)
        single("饮病", part, target, target, options)
        for item in part.split():
            single("饮病", " ".join(x for x in part.split() if x != item), target,
                   "-"+target+" "+target, options)
    single("饮病", "短气 微饮", "肾气丸", "肾气丸")
    single("饮病", "本次已服吴四十九", "再作服", "-再作服 再作服")
    single("饮病", "本次已服吴四十九 -四十九得效", "再作服", "再作服")
    single("饮病", "本次已服吴四十七原方 服后不知", "再服", "再服")
    single("饮病", "本条秋湿冬寒 脉数有汗 大汗出", "加麻黄根", "加麻黄根")
    require("得效，緩後服，不知，再服。" in source("吴1188")["text"] and
            "得效，減其制，不效，再作服，衰其大半而止。" in source("吴1198")["text"], "复察")
    print(f"已核病机十九条、{tests} 项逆推与逐撤，六题共 {sum(map(len,RULES.values()))} 条分支，"
          f"两时点齐作、分作、余型 {phases[True,False]}/{phases[False,True]}/{phases[False,False]}，"
          "三组饮病前件子集 192 组，分家与合读证书通过。")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true")
    ap.add_argument("--topic", choices=list(RULES))
    ap.add_argument("--case", default="同人本诊设例")
    ap.add_argument("--given", default="", help="空格分隔，明否前加 -")
    ap.add_argument("--ask", default="", help="空格分隔，一至六项")
    ap.add_argument("--bridge", default="", help="空格分隔，默认无对应")
    mode.add_argument("--verify", action="store_true", help="从标准输入核对相同命令产生的证书")
    args = ap.parse_args()
    if args.check:
        check()
    elif not args.ask:
        require(not args.verify, "核对须明给原题")
        print(json.dumps(RULES[args.topic] if args.topic else RULES, ensure_ascii=False, indent=2))
    else:
        require(args.topic, "须指定题目")
        replay = json.load(sys.stdin) if args.verify else None
        require(not args.verify or isinstance(replay, dict), "证书须为对象")
        data = report(args.topic, args.given.split(), args.ask.split(), args.bridge.split(),
                      args.case, replay)
        print("核对通过" if args.verify else json.dumps(data, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, TypeError, IndexError) as e:
        sys.exit("输入或核对失败 " + str(e))
