"""用同一套合读参数复算方后续服、吴氏本诊、三篇厥阴和受阻输入。只读原表。"""
from argparse import ArgumentParser

from global_conflicts import legal
from global_ledger import require
from global_named import joined
from global_program import ordered_codes
from global_witness import branches
from lookup import read_document
from outline import BOOKS, ROOT
from unified_channels import candidate
from unified_classification import BOTH, J, LATER_MID, MID, Tests, W, WARM, WU
from unified_herb_action import check_run
from unified_reading import build
from unified_reading_models import _original_inputs
from unified_trees import replay


# 同一病程的咽痛、已服甘草汤、服后时点和仍未恢复。初方日限不移到复诊。
HISTORY = {38995, 39013, 39011, 37242}
SONG_NEXT = HISTORY | {38808, 39012}
WU_NEXT = HISTORY | {58488}


def sources(g, research, reading):
    """从分项检查实参。黄土汤只对齐二服的文字，瓜蒂汤不由顿服补出禁止。"""
    table = reading["table"]
    p = table["program"]
    locs = {r["key"]: r for r in research["locations"]}
    corpus = {k: (ROOT / "corpus" / (BOOKS[k]+".txt")).read_text(encoding="utf-8").splitlines()
              for k in ("SH", "JG", "WB", "LS")}
    active = set(table["profiles"]["joint"]["active"])
    for key, body, head, quote in (
        ("JG16.28@2", {45734}, 45752, "以水八升"),
        ("JG16.28@3", {45734}, 45753, "煮取三升"),
        ("JG16.28@4", {45734}, 45754, "分溫二服"),
        ("WB03F.24@1", {59513}, 59529, "水八升"),
        ("WB03F.24@2", {59513}, 59530, "煮取二升"),
        ("WB03F.24@3", {59513}, 59531, "分溫二服"),
        ("JG02B.38@5", {41229}, 41236, "頓服"),
        ("WB01F.31@2", {50285, 51945}, 51948, "先服一杯"),
        ("WB01F.31@3", {49832, 51945, -51950}, 51949, "不吐再服"),
        ("WB01F.31@4", {49832, 51945, 51950}, 51951, "吐停後服"),
        ("SH11B.29@1", {35047, 38808, 38995}, 39009, "少陰病，二三日，咽痛者，可與甘草湯"),
        ("SH11B.29@2", SONG_NEXT, 39010, "不差者，與桔梗湯"),
        ("WB03C.32@2", {38995, 58488}, 39009, "可與甘草湯"),
        ("WB03C.32@3", WU_NEXT, 39010, "不瘥者，與桔梗湯"),
        ("WB02A.3@1", WU, 53129, "傳至中焦"),
        ("WB02A.3@2", WU, 53138, "陽明溫病也"),
        ("WB02A.17@1", {53337}, 53336, "後凡言陽明溫病者仿此"),
        ("WB02A.27@1", {W, 53401}, 37037, "實熱壅塞為噦者下之"),
        ("WB02A.27@2", {23768, 53403}, 53402, "連聲噦者，中焦"),
        ("WB02A.27@3", {23768, 53405, 53406}, 53404, "聲斷續，時微時甚者，屬下焦"),
        ("WB02B.14@1", {W, 53592}, 53591, "下後汗出，當復其陰"),
        ("WB02B.15@2", {53592, 53596}, 53595, "下後邪解汗出"),
        ("WB02D.12@4", {W, 54293, 54294}, 54292, "日深舌微乾者，屬下焦復脈法也"),
        ("SH08D.3@1", ({3289, -24082, 34120, -35787, 37778, J},
                       {3289, -6434, -24082, 34120, 37778, J}), 38356, "渴欲飲水，小便不利者，豬苓湯主之"),
        ("SH08D.7@1", {6434, 35787, J}, 38379, "汗出多而渴者，不可與豬苓湯"),
        ("SH07A.45@9", {3985, 5533, 33836, 34279, 34861, 35508, 37387, 37388, 37389, 37399},
         -37398, "脈雖沈緊，不得為少陰病"),
        ("SH11A.4@2", {2503, 34088, 35179}, 38822, "脈陰陽俱緊，反汗出者，亡陽也，此屬少陰"),
        ("SH02.7@1", {2503, 24393, 34186}, 34185, "師持脈，病人欠者，無病也"),
        ("SH02.7@2", {2503, 34186, 34188}, 34187, "脈之呻者，病也"),
        ("LS10.5@40", {21019, 21064}, 21065, "善呻數欠"),
        ("JG12A.3@4", {44038, 44051, 44052, 44053}, 44050, "當汗出而不汗出，身體疼重，謂之溢飲"),
        ("JG12B.6@1", {3191}, 33854, "病溢飲者，當發其汗"),
        ("WB01A.20@1", {WARM}, 33957, "溫病忌汗"),
    ):
        loc = locs[key.split("@")[0]]
        item, = (x for x in loc["items"] if x["id"] == key)
        line = corpus[key[:2]][loc["line"]-1]
        require(line == loc["text"] and line[item["start"]:item["end"]] == item["quote"]
                and quote in item["quote"], ("引文变化", key))
        bodies = body if isinstance(body, tuple) else (body,)
        indices = branches(g, "joint", key)
        require(len(indices) == len(bodies), ("分支数变化", key))
        for j, expected in zip(indices, bodies):
            b, h, kind, refs = p["laws"][j]
            require(j in active and kind == "direct" and refs[key] & 4 and set(b) == expected
                    and h == head and p["laws"][j] == g["program"]["laws"][j], ("生效律变化", key, j))
    atoms = p["atoms"]
    require(atoms[39009] == ["permitted", "prescribe", "甘草汤"]
            and atoms[39010] == ["advised", "prescribe", "桔梗汤"]
            and atoms[39012] == ["treatment_window", "甘草汤", [2, 3]]
            and atoms[39011] == ["time", [["event", "服甘草汤"], ["op", "after"], ["scope", "course"]]]
            and atoms[39013] == ["observed", "已服甘草汤"] and atoms[37242] == ["observed", "服后不差"],
            "甘草汤的许可、实服、日限与后续反应")
    for a, i, name in ((45734, 263, "黄土汤"), (59513, 492, "黄土汤"),
                       (41229, 134, "一物瓜蒂汤"), (51945, 366, "一物瓜蒂汤")):
        require(atoms[a] == ["formulation", i] and g["recipes"][i]["name"] == name, ("制本", i))
    require(g["recipes"][134]["members"] == g["recipes"][366]["members"] == ["瓜蒂（二十個）"]
            and atoms[50285] == ["time", [["index", 1], ["op", "ordinal"], ["scope", "recipe"]]]
            and atoms[49832] == ["time", [["event", "本方前服"], ["op", "after"], ["scope", "recipe"]]]
            and atoms[51950] == ["observed_on", ["prescription", "一物瓜蒂汤"], "吐"]
            and atoms[51951][0] == "advised", "初服、前服与吐否")
    require(atoms[53404] == ["actual", "located", "位于", "哕", "下焦", None]
            and atoms[54292] == ["advised", "act", "下焦复脉法"]
            and not reading["shared"].intersection({W, MID, WARM}), "病位、症候所指与所宜治法")


def prescriptions():
    # 每组各问两个目标。对方所记的量或服法未被推出时，另验肯、否各有模型。
    yield "黄土汤·金匮", {45734, 50285}, (45753, 59530), {45753}
    yield "黄土汤·温病", {59513, 50285}, (45753, 59530), {59530}
    for name, recipe, first in (("金匮", 41229, 41236), ("温病", 51945, 51948)):
        yield name+"初服", {recipe, 50285}, (41236, 51948), {first}
        for sign, reply, consequence in (("未记", set(), set()), ("吐", {51950}, {51951}),
                                          ("不吐", {-51950}, {51949})):
            yield name+"前服后"+sign, {recipe, 49832} | reply, (51949, 51951), (
                consequence if recipe == 51945 else set())
    yield "未记制本", {49832, 51950}, (51949, 51951), set()
    yield "未记前服时点", {51945, 51950}, (51949, 51951), set()


def followups():
    """各自给足再逐撤，另给两套前件，检查一方缺项时另一方能否独立支持续方。"""
    yield "伤寒初诊", {35047, 38808, 38995}, (39009, 39010), {39009}
    yield "吴氏初诊", {58488, 38995}, (39009, 39010), {39009}
    yield "只给四项共同病史", HISTORY, (39010,), set()
    for name, facts in (("伤寒", SONG_NEXT), ("吴氏", WU_NEXT), ("两支齐备", SONG_NEXT | WU_NEXT)):
        yield name, facts, (39010,), {39010}
        for drop in sorted(facts):
            rest = facts - {drop}
            supported = SONG_NEXT <= rest or WU_NEXT <= rest
            yield f"{name}撤{drop}", rest, (39010,), {39010} if supported else set()


def visits(linked):
    # 每列只给当诊明载，另给本次病名才启动相应主张。前诊的病名不跨列复制。
    outputs = (W, MID, WARM, BOTH, LATER_MID, J, 53591, 53595, 54292)
    here = {MID, WARM} if linked else set()
    sweat, tongue = {53592, 53596}, {54293, 54294}
    yield "只给阳明温病", {W}, outputs, here
    yield "只给本诊中焦", {MID}, outputs, set()
    yield "首条证齐", WU, outputs, {W, MID}
    yield "十二条下后邪解汗出", sweat, outputs, {53595}
    yield "十二条另给本诊病名", sweat | {W}, outputs, here | {53591, 53595}
    yield "三十三条下后日深舌微干", tongue, outputs, set()
    yield "三十三条另给本诊病名", tongue | {W}, outputs, here | {54292}
    hiccup = (W, MID, 53402, 53404, 37037)
    intermittent = {23768, 53405, 53406}
    yield "连声哕", {23768, 53403}, hiccup, {53402}
    yield "哕声断续时微时甚", intermittent, hiccup, {53404}
    yield "断续哕另给本诊病名", intermittent | {W}, hiccup, {53404} | (here & {MID})
    yield "断续哕与首条", intermittent | WU, hiccup, {W, MID, 53404}
    yield "再给实热壅塞哕", intermittent | WU | {53401}, hiccup, {W, MID, 53404, 37037}


def compare(table, reading, cases, name, omit=None):
    tests = Tests()
    targets = {}
    for label, given, queries, expected in cases:
        # 已直接给定的项不再试加反面，避免把输入自相抵触算作推论。
        ask = [a for a in queries if a not in given and -a not in given]
        tests.ask(label, given | {reading["topic"]}, ask)
        targets[label] = ask, expected
    p = table["program"]
    active = [j for j in table["profiles"]["joint"]["active"] if j != omit]
    inputs = [list(ordered_codes(s | reading["fixed"])) for s in tests.index]
    shared = reading["shared"]
    block = check_run(p, active, inputs, reading["fixed"], shared | {-x for x in shared})
    require(all(legal(p["atoms"], set(row)) for rows in (inputs, block[1]["model"]) for row in rows),
            ("跨制本或相反观察", name))
    answers = tests.read(block, False)
    print(name, "生效律", len(active), "输入", len(inputs), "反证列", len(block[1]["bad"]))
    for label, (ask, expected) in targets.items():
        answer = answers[label]
        require(expected <= set(ask) and answer == "".join("是" if a in expected else "?" for a in ask),
                (name, label, ask, answer))
        print(" ", label, "必然", [a for a, v in zip(ask, answer) if v == "是"],
              "两可", [a for a, v in zip(ask, answer) if v == "?"])
    return block


def obstacles(g, reading):
    """两个原输入和一个补例。先重放整列，再对造成同一反证的极小输入及用到的律逐撤。"""
    table, fixed, person = reading["table"], reading["fixed"], reading["topic"]
    shared = reading["shared"] | {-x for x in reading["shared"]}
    p, active = table["program"], table["profiles"]["joint"]["active"]
    laws = p["laws"]
    old = _original_inputs(g, reading, laws)
    clinical = g["clinical"]["profiles"]["joint"]
    i = clinical["named"]["同次兼欠呻"] - len(clinical["columns"])
    yawn = set(clinical["extra"][i]) - fixed
    require(old[11676] == laws[27001][0] and laws[53384][:2] == [[37778], 6434]
            and set(old[19444]) == set(laws[26281][0] + laws[27396][0])
            and yawn == set(laws[23911][0] + laws[23912][0]), "受阻输入与原分支错位")

    def check(facts, rules=active):
        inputs = [list(ordered_codes(fixed | xs)) for xs in facts]
        require(all(legal(p["atoms"], set(row)) for row in inputs), "对照已在输入处相抵")
        return check_run(p, rules, inputs, fixed, shared)

    for name, full, core, path, atom in (
        ("11676 猪苓汤空支", set(old[11676]), {37778, -6434}, [53384], 6434),
        ("19444 少阴同次设例", set(old[19444]), set(old[19444]), [26281, 27396, 53297, 53298], 38808),
        ("同次兼欠呻补例", yawn, yawn, [23911, 23912, 53418, 53424], 25157),
    ):
        start = [full] if full == core else [full, core]
        drops = sorted(core)
        block = check(start + [core - {x} for x in drops])
        bad = block[1]["bad"]
        require([r["input"] for r in bad] == list(range(len(start))) and
                all(r["derivation"] == path and r["reason"] == [["opposite", atom]] for r in bad),
                ("极小输入或反证改变", name, bad))
        yield block
        for j in path:
            block = check([core], [k for k in active if k != j])
            require(not block[1]["bad"], ("撤律后仍受阻", name, j))
            yield block
        print(name, "冲突项", atom, "逐撤输入", drops, "逐撤律", path, "均可补全")

    # 保留饮水欲与渴的对应，只撤空支，原输入仍相抵。另一路的汗量明否有见证。
    block = check([set(old[11676]), set(laws[27000][0])], [j for j in active if j != 27001])
    require([r["derivation"] for r in block[1]["bad"]] == [[53384]]
            and 38356 in block[1]["model"][1], "空支与原输入的区别")
    yield block
    # “善呻數欠”不等于当次持脉既欠又呻。试加两个当次明否，同时保留合称。
    both = {person, 34186, *laws[14907][0], -24393, -34188}
    block = check([set(laws[26281][0]) | {person}, set(laws[27396][0]), both])
    require(not block[1]["bad"] and all(x in row for x, row in zip((-38808, 38808, 21065),
            block[1]["model"])), "两条分诊或持脉时点")
    yield block
    print("撤27001不能让11676相容。〔148〕、〔283〕分诊各有解。善呻数欠可与持脉时两项明否并存。")

    # 额外同诊试验，与原输入及补例分计。溢饮的命名与直接给定该病的论域分开。
    warm, = (j for j in reading["added"] if laws[j][:2] == [[W], WARM])
    trial = {person, 3191, W}
    raw = check_run(g["program"], g["profiles"]["joint"]["active"],
                    [list(ordered_codes(fixed | trial))], fixed, shared)
    require(not raw[1]["bad"] and 33854 in raw[1]["model"][0], "原表同诊试设")
    yield raw
    block = check([trial, trial - {W}, trial - {3191}, {person, W, *laws[31833][0], -3191}])
    failure, = block[1]["bad"]
    require(failure["input"] == 0 and failure["derivation"] == [31946, warm, 36068]
            and failure["reason"] == [["denial", 53687]] and 44050 in block[1]["model"][3],
            "合读新增的同次汗法反证")
    yield block
    print("另试溢饮与阳明温病同诊，原表可解。合读经", failure["derivation"],
          "触发53687。只按〔12.2〕得到溢饮之名，尚不能转入〔12.23〕的处置。")


def examples(g, research, reading, *, lean=False):
    sources(g, research, reading)
    blocks = []
    for table, title, linked in ((g, "原表", False), (reading["table"], "合读", True)):
        blocks.append(compare(table, reading, prescriptions(), title+"方后"))
        blocks.append(compare(table, reading, followups(), title+"甘草汤后续方"))
        blocks.append(compare(table, reading, visits(linked), title+"吴氏"))
    current, = (j for j in reading["added"] if reading["table"]["program"]["laws"][j][:2] == [[W], MID])
    blocks.append(compare(reading["table"], reading, [
        ("只给阳明温病", {W}, (MID,), set()), ("首条证齐", WU, (MID,), {MID})],
        "合读撤去病名到本诊中焦", omit=current))
    blocks.extend(obstacles(g, reading))
    if lean:
        replay(blocks)
    print("黄土汤同记分温二服，金匮取三升，吴氏取二升。初服序号不能恢复取液量。")
    print("一物瓜蒂汤，金匮记顿服。吴氏前服后明记不吐才据此再服，吐则宜停。未记吐否时两项各自两可。")
    print("甘草汤许可不能代实服。两支都据服后未愈建议桔梗汤，撤任一共同前件即两可。"
          "两支齐备时只撤仲景初方在二三日的证据，吴氏仍有独立依据。")
    print("合读只从本诊的阳明温病推出温病和本诊中焦，单给中焦不能反推病名。")
    print("第十二、三十三条只给下后所见时，本诊病位仍两可。哕属下焦与下焦复脉法分别指症候和治法。")
    candidate(g, research, reading, lean=lean)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="另用 Lean 核验模型和反证")
    args = parser.parse_args()
    doc = read_document()
    g = joined(doc["global"])
    examples(g, doc["research"], build(g), lean=args.lean)
