"""只读复核注家采说试验。默认离线，--library 可另核原有中医笈成 TXT 摘本。"""
from argparse import ArgumentParser
from itertools import product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
BITS = (False, True)
BOOKS = {
    "金匱要略心典": {
        87: "身煩疼者。濕兼寒而在表也。",
        97: "表尚未解而已虛。汗解之法。不可守矣。",
        110: "而汗出表虛者。不宜重發其汗。",
        883: "脈沉弦者。則邪近下。宜先下也。",
        885: "酒癉雖有可下之例。然必審其腹滿脈沉弦者而後下之。",
    },
    "醫宗金鑑·訂正仲景全書金匱要略註": {
        106: "知非傷寒，不可發汗，乃頭中寒濕之邪",
        109: "若惟身煩痛而不發黃者，則為外感寒濕",
        117: "若小便利，濡瀉止，痹不愈，身仍疼痛，汗之可也。",
        134: "寒濕則脈沉，風濕則脈浮。",
        1276: "此詳申酒疸之為病也。",
        1291: "若心中熱欲吐，脈浮弱者，當吐之，而反下之則為逆也。",
    },
    "醫宗金鑑·訂正仲景全書傷寒論註": {
        12: "絕難意解者，雖勉加註釋，終屬牽強",
        359: "有商量斟酌之意焉。",
        996: "食輒腹滿脈數者，則為胃熱，可下證也。",
        1037: "若屎硬可下之",
        2141: "三「弱」字，當俱是「數」字",
        2142: "脈沉數發熱，解之當以下",
        2227: "然其脈不浮",
        2449: "若脈數動時一止，熱仍不退",
        2644: "數時一止復來者，名曰促脈。",
        2882: "〔弱〕｛數｝",
        2939: "陽明篇存疑",
        2940: "雖脈浮數者，可下之。",
        2962: "辨不可下病篇存疑",
        2971: "脈數者不可下",
    },
    "註解傷寒論": {
        835: "脈弱發熱者，得脈浮，為邪氣還表",
        1712: "《難經》曰：心內證，臍上有動氣，按之牢若痛。",
        1773: "動氣在上，心之動也。",
    },
    "金匱玉函要略輯義": {1798: "〔尤〕酒疸。雖有可下之例。"},
}


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def check_terms():
    anchors = {
        "伤寒杂病论": {
            339: "脈浮者，病在表，可發汗", 536: "其脈不弦緊而弱",
            946: "雖脈浮數者，可下之。", 1398: "脈數者，不可下",
            1589: "濕家身煩疼", 1599: "風濕，脈浮身重，汗出惡風者",
            2470: "沉弦者先下之。", 2474: "酒疸下之，久久為黑疸",
        },
        "温病条辨": {
            302: "仲景謂濕家忌發汗", 784: "其為風濕無疑", 1580: "兼寒者也",
        },
        "难经": {103: "齊上有動氣", 336: "陽濡（或作「浮」。）而弱"},
    }
    check_text(ROOT / "corpus", anchors)


def check_text(folder, anchors):
    for key, marks in anchors.items():
        lines = (folder / f"{key}.txt").read_text(encoding="utf-8").splitlines()
        for number, quote in marks.items():
            require(quote in lines[number - 1], (key, number, quote))
    print(f"已核 {len(anchors)} 部文本的 {sum(map(len, anchors.values()))} 处短引")


def robust(positive, negative):
    values = [c for c in BITS if (not positive or c) and (not negative or not c)]
    # 已采禁汗转述并保留兼寒例外。湿家身烦疼宜汗，宜与禁不能同时成立。
    return bool(values) and all(
        any(yes and (c or no) and not (yes and no) for yes, no in product(BITS, repeat=2))
        for c in values
    )


def survives(row, you):
    b, c, d, e, pattern = row
    # 依次是浮数、浮紧、太阴、风湿四例。仅列不可少的肯定和明禁。
    cases = [(b, True, False, True, True), (c, False, False, True, None),
             (True, False, True, False, False), (True, False, False, you, None)]
    for single, paired, taiyin, ban, ma in cases:
        if not any(
            (not (single and d) or yes) and (not (paired and e) or yes)
            and (not (taiyin and single) or yes) and not (ban and yes)
            and (ma is None or ma == named) and (not (pattern and single) or named)
            for yes, named in product(BITS, repeat=2)
        ):
            return False
    return True


def sweat():
    options = list(product(BITS, repeat=5))
    require([sum(survives(r, y) for r in options) for y in BITS] == [5, 4], "三案和增例")
    for p, n in product(BITS, repeat=2):
        require(robust(p, n) == (p and not n), ("诊察补全", p, n))
    # 固定湿家两例，均有惟身烦痛，一例另有不发黄。风湿支不取《难经》异读。
    kept = 0
    for r, y, g in product(options, BITS, BITS):
        ok = (all(robust(y or g and clear, False) for clear in BITS)
              and not any((not g or pulse) and (not pulse or formula) and not formula
                          for pulse, formula in product(BITS, repeat=2))
              and survives(r, y))
        require(ok == (y and g and not any(r[2:])), ("联合", r, y, g))
        kept += ok
    require(kept == 4, kept)
    print(f"合读可行 {kept}/128 组，原三案 5/32 组，加风湿文献设例并同法 4/32 组")


def rapid():
    rows = list(product(product(BITS, repeat=7), range(3), range(3)))
    for a, b in product(BITS, repeat=2):
        levels = [k for k in range(3) if all(x < k for x in ([0, 1] if a else [0]))
                  and all(k <= x for x in ([1, 2] if b else [2]))]
        require(levels == ([1, 2], [1], [2], [])[2 * a + b], (a, b, levels))
        scopes = []
        for k in levels:
            good = set()
            for j, ((hard, rapid, scope, fast, move, when, how), early, middle) in enumerate(rows):
                first = any((not hard or yes) and not (yes and rapid and k <= early)
                            for yes in BITS)
                # 中诊承气肯定，动气或数脉可禁全部下法。末诊一般下法且禁承气。
                ban = (scope and fast and k <= middle) or (move and when and how)
                stage = any(yes and not (ban and (yes or other))
                            for yes, other in product(BITS, repeat=2))
                end = any((yes or other) and not yes for yes, other in product(BITS, repeat=2))
                if first and stage and end:
                    good.add(j)
                require((j in good) == ((not (hard and rapid) or early < k)
                        and (not (scope and fast) or middle < k) and not (move and when and how)),
                        ("数脉", j, k))
            scopes.append(good)
        require(all(s <= scopes[-1] for s in scopes), ("最大域", a, b))
        print(f"一级许可、一级禁令附加为 {int(a)}、{int(b)}，读法层及 {len(rows)} 组内覆盖数",
              {k: len(s) for k, s in zip(levels, scopes)})


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--library", type=Path, help="中医笈成 TXT 摘本目录")
    args = parser.parse_args()
    check_terms()
    if args.library:
        check_text(args.library, BOOKS)
    sweat()
    rapid()
