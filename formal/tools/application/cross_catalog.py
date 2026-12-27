"""按有号前件、分书原题、制本与本草主体核对求解和证书。"""
from collections import Counter, defaultdict

from application import chart, materia, near, records, versions
from global_conflicts import legal
from verify_solver import Pipe, check, equal


def _premises(pipe, lib):
    d = lib.d
    groups = defaultdict(list)
    for j in d.active:
        needs = set(d.laws[j][0])
        if needs <= lib.givens:
            groups[tuple(sorted(needs - {d.person}))].append(j)
    equal(len(groups), 19315, "不同前件")
    counts = Counter()
    for inputs, laws in groups.items():
        facts = set(inputs)
        try:
            row = pipe.compare("solve", {"facts": inputs}, d.solve(facts))
        except ValueError as exc:
            raise ValueError(("前件", inputs, "律号", laws)) from exc
        check(set(laws) <= set(row["fired"]), "给齐未触发", inputs, laws)
        # 绑定本已不合的输入也逐行回代，与给入合法而后件相抵分开计数。
        status = row["status"] if legal(d.atoms, facts | d.background) else "invalid_binding"
        counts[status] += len(laws)
    equal(dict(counts), {"model": 52852, "incompatible": 3, "invalid_binding": 7}, "按律计")
    print(f"有号前件 {len(groups)} 组求解与回代通过，覆盖 {sum(counts.values())} 条律", flush=True)


def _cases(pipe, lib):
    for book, j in zip(("SW", "LS", "NJ", "SH", "JG", "WB", "BC"),
                       (844, 17183, 53314, 24521, 29185, 36887, 47587)):
        q = lib.example(j)
        result = pipe.compare("library", q, lib.query(q))["result"]
        check(j in result["base"]["fired"] and j in result["books"][book]["own"]["fired"]
              and lib.d.laws[j][1] in result["family"]["must"], book, j)

    _, names, menu = chart._table(lib)
    equal([len(lib.assessment), len(menu)], [473, 404], "判读表")
    for facts in ([f"#{n}" for n in lib.assessment], list(names)):
        q = {"facts": facts}
        pipe.compare("chart", q, chart.read(lib, q))
    history = records.example_numbered()
    for known, observations in [(None, [-6434, 3289, 38743]), (3, [3289, 38743])]:
        if known is not None:
            history["records"][1]["known"] = known
        chart_row = pipe.compare("chart", history, chart.read(lib, history))
        result = pipe.compare("library", history, lib.query(history))
        equal(chart_row["observations"], observations, "当诊判读")
        equal(result["normalized"]["observations"], observations, "有号病历")
    print(f"七分书原题、判读表 473 项及 {len(names)} 个词、两种获知时点通过", flush=True)


def _near(pipe, ref):
    q = dict(facts=[721, 3848, 23872, 34927], menu=[7549, 34120], formula="桂枝汤")
    out = pipe.call("near", q)
    for k, value in q.items():
        equal(out[k], value, "近方/" + k)
    forms = ref.build(frozenset(q["facts"]), set(q["menu"]), q["formula"], out)
    equal(forms[0]["sets"], [dict(add=q["menu"], laws=[24521])], "极小补证")
    equal(pipe.call("near", q, verify=out), {"verified": True}, "近方证书")
    print(f"桂枝汤近方 {len(out['trials'])} 组试验回代通过", flush=True)


def _versions(pipe):
    entries = list(versions.search_versions())
    equal(sorted(v["id"] for v in entries), list(range(524)), "制本原号")
    pipe.compare("versions", {}, entries)
    for entry in entries:
        book, line = entry["book"], entry["line"]
        original = versions.get_version(book, line)
        q = dict(book=book, line=line, id=entry["id"])
        pipe.compare("versions", q, original)
        candidate = original["candidate"]
        pipe.compare("versions", dict(q, candidate=candidate),
                     versions.review_version(book, line, candidate))
    print(f"制本 {len(entries)} 处原本与候选核对通过", flush=True)


def _materia(pipe):
    m = materia.Materia()
    seen = set()
    for n in m.main:
        keys = list(m.match(str(n)))
        pipe.compare("materia", {"herb": str(n)}, [m.record(k) for k in keys])
        seen.update(keys)
    check(seen == m.fields.keys() and len(seen) == 446 and len(m.main) == 365, "本草主体范围")
    print(f"本草 {len(m.main)} 条、{len(seen)} 个主体核对通过", flush=True)


def check_catalog():
    ref = near.Reference()
    with Pipe() as pipe:
        _premises(pipe, ref.lib)
        _cases(pipe, ref.lib)
        _near(pipe, ref)
        _versions(pipe)
        _materia(pipe)


if __name__ == "__main__":
    check_catalog()
