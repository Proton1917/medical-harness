"""从项目底本、既有联合程序和原有摘本复查合病、并病、转属及温病对照。只读、离线。"""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path
import re

from global_closure import accepted
from global_conflicts import legal
from global_document import load
from global_ledger import require
from global_named import joined
from global_solver_trials import _audit, _solve

ROOT = Path(__file__).resolve().parents[2]
TOPIC = 2503
KEYS = {
    32: 'SH06A.7', 33: 'SH06A.8', 36: 'SH06A.20', 48: 'SH06A.42',
    142: 'SH07A.33', 150: 'SH07B.1', 171: 'SH07C.3', 172: 'SH07C.4',
    181: 'SH08A.5', 185: 'SH08A.9', 219: 'SH08C.18', 220: 'SH08C.19',
    244: 'SH08E.15', 256: 'SH08E.30', 268: 'SH09.7',
}
ROUTES = (25140, 26778, 26779, 26780, 26793, 26794, 27143)
BODIES = (
    {35918, 35919, 35920}, {34927, 34973}, {33831, 34927}, {34927, 38033},
    {34927, 38055, 38056}, {33836, 34120, 38058, 38059, 38060},
    {6434, -33774, -33831, 34927, 38536, 38537, 38538},
)


def read(path):
    return [''] + path.read_text(encoding='utf-8').splitlines()


def corpus():
    sh = read(ROOT / 'corpus/伤寒杂病论.txt')[:1493]
    outline = {int(a[2]): a for a in (s.split('\t') for s in read(ROOT / 'formal/outline.tsv')[1:])
               if a[0].startswith('SH')}
    found = {}
    for pattern, expected in (
        ('合病', [32, 33, 36, 172, 219, 256, 268]),
        ('[併並并竝]病', [48, 142, 150, 171, 220]),
        ('轉屬', [48, 181, 185, 185, 244]), ('轉繫', [188]), ('轉入', [266, 384]),
    ):
        hits = []
        for i, s in enumerate(sh):
            for _ in re.finditer(pattern, s):
                k = int(outline[i][4])
                require(s.startswith(f'〔{k}〕'), (i, s))
                hits.append(k)
                if k in KEYS:
                    found[k] = outline[i][0]
        require(hits == expected, (pattern, hits))
        print(pattern, hits)
    require(found == KEYS, '分项索引')
    return read(ROOT / 'corpus/温病条辨.txt')


def local():
    # 与 Lean 的逆构造不同，从各项局部证据出发，穷举原条件。
    trial = set()
    for two, tai, start, sweat, purge, urine, loss, dry, partial, reverse, unpurged, other in product(
            (0, 1), repeat=12):
        if purge and unpurged:
            continue
        q = tai and start and sweat and partial
        y = tai and loss and dry
        trial.add((two and q, y and sweat, y and purge, y and urine, q, reverse, tai and unpurged and other))
    folded = {(a, b or c or d, e, f, g) for a, b, c, d, e, f, g in trial}
    profiles = set()
    for a, b, x, y, t, eq in product(range(4), range(4), range(4), range(4), range(4), (0, 1)):
        if a <= b <= t <= y and a <= x:
            profiles.add((a == b, b <= x, t <= x, x == y, b <= x and eq))
    require((len(trial), len(folded), len(profiles)) == (56, 24, 13), '逆构造与穷举不合')
    print('局部七路、合读、五问', len(trial), len(folded), len(profiles))

    def totals(rows):
        pairs = [(v, w) for v, w in product(rows, profiles) if any(v) and not w[0]]
        history = [(v, w) for v, w in pairs if not v[0] or w[1]]
        return len(pairs), len(history), sum(not w[1] for v, w in history)

    strong = {v for v in trial if not v[4] or v[1]}
    require(totals(trial) == (385, 369, 39) and totals(strong) == (329, 317, 35), '病程拼合')
    print('初诊严格在先、二阳并病曾重叠、再限单值', totals(trial), totals(strong))
    return strong


def checked_models(g, inputs, extra=(), blocks=None):
    p = g['program']
    updated = dict(p, laws=p['laws'] + [[sorted(b, key=abs), y, 'bridge', {f'trial/coexistence.{i}': 4}]
                                         for i, (b, y) in enumerate(extra)])
    active = list(accepted(updated['laws'], 'joint'))
    shared = g['instantiation']['profiles']['joint']['shared']
    fixed = set(shared['forced_or_selected'])
    indices = set(g['instantiation']['shared_atoms'])
    require(len(fixed) == 34 and active[:53382] == g['profiles']['joint']['active']
            and len(active) == 53382 + len(extra), '联合表或共同量改变')
    rows = [sorted(set(xs) | fixed | {TOPIC}) for xs in inputs]
    require(all(legal(p['atoms'], set(xs)) for xs in rows), '输入已相反')
    plan = _solve(updated, active, rows)
    _audit(updated, active, dict(plan, inputs=rows))
    require(all(not m or {i for i in m if abs(i) in indices} == fixed for m in plan['model']), '共同量改变')
    if blocks is not None:
        blocks.append((dict(updated, inputs=rows), dict(plan, active=active), None))
    return list(map(set, plan['model']))


def global_checks(strong, show, blocks):
    g = joined(load(ROOT / 'data/medical-harness.json')['global'])
    laws = g['program']['laws']
    active = g['profiles']['joint']['active']
    selected = {k: [] for k in KEYS.values()}
    for j in active:
        xs, y, kind, refs = laws[j]
        if kind == 'direct':
            for key in {src.split('@')[0] for src, bits in refs.items() if bits & 4} & selected.keys():
                selected[key].append(j)
    citing = {k: c for k, c in g['citations'].items() if k.split('@')[0] in selected}
    require(Counter(c['use'] for c in citing.values()) ==
            {'rule': 71, 'parameter': 7, 'question': 2, 'necessary_forecast': 1}, '分项数改变')
    require({k for k, c in citing.items() if not set(c.get('laws', [])) & set(selected[k.split('@')[0]])}
            == {'SH06A.42@19', 'SH08A.5@1'}, '有未核查的生效直接律来源')
    require(all(selected.values()), '未找到十五条的全部来源')
    ids = sorted({j for row in selected.values() for j in row})
    rows = {frozenset(laws[j][0]) | {TOPIC}: set() for j in ids}
    for j in ids:
        rows[frozenset(laws[j][0]) | {TOPIC}].add(laws[j][1])
    probes = list(rows)
    for k, row in selected.items():
        print(k, len(row), row if show else '')
    refute = [set(laws[j][0]) | {-laws[j][1]} for j in ids]
    models = checked_models(g, probes + refute, blocks=blocks)
    require(all(y <= m for y, m in zip(rows.values(), models)) and not any(models[len(rows):]),
            '完整前件或反面试验失败')
    print('生效直接律、去重前件、逐律反面冲突', len(ids), len(rows), len(refute))
    require(tuple(set(laws[j][0]) for j in ROUTES) == BODIES, '七路前件改变')
    require([laws[j][1] for j in ROUTES] == [35917, 38035, 38035, 38035, 38035, 38057, 38035],
            '转属对象改变')
    # 先去掉“下”和“未下”同给的32种。余下逐一送入所有要求为真的前件。
    # 关闭某一路不提供相反原子。要求在具体见证中该行至少缺一项。
    aligned = [v for v in product((0, 1), repeat=7) if not (v[2] and v[6])]
    inputs = [set().union(*(b for b, yes in zip(BODIES, v) if yes)) for v in aligned]
    first = [(BODIES[0], z) for z in sorted(BODIES[4])]
    second = [(BODIES[4], 34973)]
    for t, s in product((0, 1), repeat=2):
        extra = first * t + second * s
        models = checked_models(g, inputs, extra, blocks)
        feasible = {v for v in aligned if not (t and v[0] and not v[4]) and not (s and v[4] and not v[1])}
        for v, m in zip(aligned, models):
            actual = tuple(int(b <= m) for b in BODIES)
            require(m and (actual == v) == (v in feasible), ('转属实取值', t, s, v, actual))
            if v in feasible and any(v[1:4]):
                require({38032, 38034} <= m, '亡津、胃燥未补齐')
        if t and s:
            require(feasible == strong, '全表与局部加强读法不合')
        print('共用两处发汗、初病发汗计作发汗', t, s, '七路可行', len(feasible),
              '五路可行', len({(a, b or c or d, e, f, h) for a, b, c, d, e, f, h in feasible}))
    # 第244条只对本段同人的同组脉候、转属及其叙述范围作正向接续。
    goals = (38539, 38541, 36206)
    for mask in product((0, 1), repeat=3):
        extra = [(BODIES[6] | ({38035} if z != 38533 else set()), z)
                 for z, take in zip((38533, 38540, 38544), mask) if take]
        given = BODIES[6] | {35506, 38542}
        base, *models = checked_models(g, [given] + [given | {q} for y in goals for q in (y, -y)], extra, blocks)
        require(base and all(models[::2]), '244条正面无见证')
        forced = tuple(int(not m) for m in models[1::2])
        require(forced == (mask[0] * mask[1], mask[0] * mask[1], mask[2]), ('244条', mask, forced))
        print('第244条转用', mask, '三项目标必然', forced)

    warm_checks(g, blocks)

def warm_checks(g, blocks):
    laws = g['program']['laws']
    for j, b, y in [(37287, {51587, 51588}, 51586), (39382, set(range(54547, 54554)), 54546),
                    (41163, {56928, 56962}, 56937), (41164, {56928, 56963}, 56939)]:
        require(set(laws[j][0]) == b and laws[j][1] == y, ('伏暑与滞下', j))
    # 中焦四十二本条及从上焦三十六命名取得同发作范围。张案单独核，不补另一案的溺短。
    named = {51587, 51588} | set(range(54548, 54554))
    zhang = {54547, 54548, 54551, 54552}
    plus = [{i for i, yes in zip((54549, 54550, 54553), mask) if yes}
            for mask in product((0, 1), repeat=3)]
    panels = [zhang | part for part in plus] + [named] + [named - {i} for i in sorted(named)]
    for align in (False, True):
        extra = [({51586}, 54547)] if align else []
        models = checked_models(g, [x | q for x in panels for q in (set(), {54546}, {-54546})], extra, blocks)
        require(all(models[::3]) and all(models[1::3]), '温病补证基本见证')
        forced = [i for i, m in enumerate(models[2::3]) if not m]
        require(forced == ([7, 8] if align else [7]), ('暑温或伏暑的同发作接续', forced))
        print('三焦均受与伏暑命名，同次接续', align, '必然的组号', forced)
    # 四个原因和病机作原表的有类型实参，不另许其反推滞下范围。
    loss = {56927, 56929, 56930, 56931, -56928}
    history = {56928, 56962, 56963}
    probes = [loss, history] + [history - {i} for i in sorted(history)]
    a = checked_models(g, probes, blocks=blocks)
    b = checked_models(g, probes, [({56937, 56939}, 0)], blocks)
    require(all(a) and {56937, 56939} <= a[1] and list(map(bool, b)) == [True, False, True, True, True],
            '易难同立和各撤一项')
    print('兼夹、两种年度证据、逐撤一项', list(map(bool, a)), list(map(bool, b)))


def sources(wb):
    cache = ROOT / 'formal/.lake/tmp'
    paragraphs = []
    spelling = re.compile('太陽與少陽([並合])病，心下痞堅，([頭頸])項強而眩，([^。]*)。')
    for title, loc in [('library/金匱玉函經', [303, 653, 885]), ('SH/脈經', [885]), ('SH/千金翼方', [4102, 4169])]:
        lines = read(cache / (title + '.txt'))
        matches = [(i, hit.groups()) for i, line in enumerate(lines) for hit in spelling.finditer(line)]
        require([i for i, _ in matches] == loc, title)
        for i, (name, neck, advice) in matches:
            require(('勿下' in advice or '忌下' in advice), (title, i))
            paragraphs.append((neck == '頸', '刺' in advice, name == '並'))
    require(len(paragraphs) == 6 and set(paragraphs) == {
        (c, s, n) for c, s, n in product((0, 1), repeat=3) if c or s == n}, '第171条复文')
    print('三书复文', paragraphs)
    for title, i, phrase in [
        ('library/註解傷寒論', 548, '二經俱受邪，相合病者'), ('library/註解傷寒論', 605, '為太陽證罷'),
        ('library/醫宗金鑑·訂正仲景全書傷寒論註', 1915, '其後歸併一經自病者'),
        ('library/醫宗金鑑·訂正仲景全書傷寒論註', 1967, '兩陽歸併未定'),
        ('library/溫熱逢源', 229, '冬寒伏於募原之間'),
        ('library/溫熱逢源', 231, '由太陽而伏於少陰'),
        ('SH/傷寒論條辨', 186, '輕重齊。多少等。'), ('SH/傷寒論條辨', 188, '輕重多寡之不同'),
        ('mainResume/曹氏傷寒金匱發微合刊', 204, '雖續自汗出，不惡寒'),
        ('library/傷寒論輯義', 791, '三陽並病。太陽證罷'), ('library/傷寒論輯義', 925, '正是別條'),
        ('mainResume/仲景傷寒補亡論', 1076, '太陽少陽並病。太陽病不解。轉入少陽者'),
        ('library/古本康平傷寒論', 157, '〖注〗（大陽病證不罷者。不可下。之為逆）'),
    ]:
        require(phrase in read(cache / (title + '.txt'))[i], (title, i))
    ye = read(cache / 'resumeWBB/臨證指南醫案.txt')
    hits = {s: [i for i, line in enumerate(ye[7:], 7) if re.search(s, line)]
            for s in ['合病', '[併並并]病', '轉屬', '伏暑', '三焦均受', '三焦俱急']}
    require(len(ye) == 6994 and list(map(len, hits.values())) == [2, 1, 0, 23, 1, 0]
            and hits['三焦均受'] == [2795], '叶案检索')
    print('《临证指南医案》正文段', len(ye)-7, hits)
    require(all(s in ye[2795] for s in ['舌白罩灰黑', '胸脘痞悶', '潮熱嘔惡', '煩渴汗出', '自利', '伏暑內發'])
            and '溺短' not in ye[2795] and '溺短' in ye[2797] and '汗出溺短' in wb[621], '两案同指错误')
    a, b = Counter(ye[2796].split()), Counter(re.findall('([一-龥]+)（[^）]*）', wb[624]))
    require(sum((a & b).values()) == 8 and a - b == {'橘紅': 1} and b - a == {'桔紅': 1}, '药名异文')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sources', action='store_true', help='另查项目内留存的外书摘本')
    parser.add_argument('--show', action='store_true', help='逐条显示联合表律号')
    parser.add_argument('--replay', action='store_true', help='另用项目 Lean 解释器重放各批')
    args = parser.parse_args()
    warm = corpus()
    feasible = local()
    if args.sources:
        sources(warm)
    checked = [] if args.replay else None
    global_checks(feasible, args.show, checked)
    if args.replay:
        from unified_classification import replay
        replay(checked)
