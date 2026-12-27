"""按 H1 对历史医案逐诊复算。普通检验只读本地表与原典。"""
import argparse
import csv
import html
import re
from collections import Counter, defaultdict
from dataclasses import dataclass
from math import sqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
DATA = ROOT / 'formal/application'
BOOKS = {
    '1047': ('王仲奇醫案', '正文', 1, 41),
    '1049': ('沈菊人醫案', '卷下·三十六、咳嗽', 596, 630),
    '1053': ('汪藝香先生醫案', '上', 2, 54),
}
BOTH = '+-'
FIELDS = ('太陰風溫', '但咳', '身不甚熱', '微渴')
SOURCE = '书号 篇题 全书段 案号 原段'
READINGS = '书号 案号 诊次 全书段 咳嗽 身热 汗 辨证摘句 治法摘句 判读'


def require(truth, detail):
    if not truth:
        raise ValueError(detail)


def rows(name, header):
    with (DATA / name).open(encoding='utf8') as f:
        table = csv.reader(f, delimiter='\t')
        require(next(table) == header.split(), name)
        yield from table


def paragraphs(path):
    """重读中医笈成页面，标题不占段号。"""
    raw = path.read_text(encoding='utf8')
    ps = re.findall(r'<div data-sec="p">(.*?)</div>', raw, re.S)
    require(len(ps) == raw.count('data-sec="p"'), path)
    return {i: html.unescape(re.sub('<[^>]+>', '', p)).strip()
            for i, p in enumerate(ps, 1)}


def windows(text):
    s = re.sub('[^\u3400-\u9fff]', '', text)
    return (s[j:j+20] for j in range(len(s) - 19))


def screen(pages, archive):
    """仅筛查逐段连续二十字，保留同书的潜在重录位置。"""
    index = defaultdict(list)
    for n, page in pages.items():
        for p, text in page.items():
            for word in windows(text):
                index[word].append((n, p))
    cross = set()
    for n, page in pages.items():
        for p, text in page.items():
            for word in windows(text):
                cross.update((b, i, n, p) for b, i in index[word] if b != n)
    require(not cross, cross)
    if not archive:
        return
    other = ROOT / 'formal/.lake/unified'
    paths = {n: archive / (n + '.html') for n in BOOKS}
    paths.update({n: other / (n + '.html') for n in ('Zhang', 'Wang', 'Wu')})
    for n, path in paths.items():
        full = paragraphs(path)
        require(all(full[p] == text for p, text in pages.get(n, {}).items()), n)
        hits = {(b, i, p) for p, t in full.items() for w in windows(t)
                for b, i in index.get(w, ()) if (n, p) != (b, i)}
        print('页面复核', n, len(full), '段，同文位置', sorted(hits))
        require(all(b == n for b, _, _ in hits), hits)


@dataclass(frozen=True)
class Signs:
    cough: str
    heat: str
    sweat: str
    only_cough: bool
    mild_heat: bool
    mild_thirst: bool


def value(reading):
    return reading[0] if reading[0] in BOTH else '?'


def calls(s, diagnosis='', treatment=''):
    """只接收首录观察和本层开放的两个短句，不能接触处方及后诊。"""
    coughing = s.cough == '+'
    inferred_lung = coughing   # 试设中介无独立输入
    expanded = coughing or '肺' in diagnosis
    exact = '太陰風溫' in diagnosis and s.only_cough and s.mild_heat and s.mild_thirst
    return {
        'C': '+' if coughing else '',
        '中介': '+' if inferred_lung else '',
        '加辨证': '+' if expanded else '',
        '加治法': '+' if expanded or '肺' in treatment else '',
        '原方证': '+' if exact else '',
        '恒有': '+', '恒无': '-', '全留': BOTH, '拒答': '',
        '热甲': s.heat if s.heat in BOTH else BOTH,
        '热乙': ('-' if s.sweat == '+' else '+')
                 if s.heat == '+' and s.sweat in BOTH else BOTH,
        '热丙': BOTH, '热丁': '+',
        '咳甲': s.cough if s.cough in BOTH else BOTH, '咳丙': BOTH,
    }


@dataclass
class Case:
    key: str
    source: dict
    visits: list

    def compare(self):
        first = self.visits[0]
        i = int(first[3])
        cough, heat, sweat = map(value, first[4:7])
        d, t = first[7:9]
        # 先在整段查漏。只有经本诊身份和语气判读的观察才进入预测。
        for term in FIELDS:
            require(term not in self.source[i] or term in ''.join(first[4:8]), (self.key, term))
        observations = [o[1:] for o in first[4:7] if o.startswith('+')]
        s = Signs(cough, heat, sweat, *(any(w in o for o in observations) for w in FIELDS[1:]))
        blind = calls(s)
        with_d = calls(s, d)
        with_t = calls(s, d, t)
        preds = {k: blind[k] for k in ('C', '中介', '恒有', '恒无', '全留', '拒答')}
        preds.update({'加辨证': with_d['加辨证'], '加治法': with_t['加治法'],
                      '原方证': with_d['原方证']})
        # 方文按段读取，不将另制、用法或方名当作下一诊。
        cut = int(self.visits[1][3]) if len(self.visits) > 1 else max(self.source) + 1
        rx = [self.source[p] for p in range(i + 1, cut)]
        require(rx and not any('方缺' in text for text in rx), self.key)
        y = '+' if any('杏仁' in text for text in rx) else '-'
        lung = ('+' if '肺' in d else '-') if d != '.' else '?'
        out = {name: (pred, y) for name, pred in preds.items()}
        out['辨证肺'] = (blind['C'], lung)
        if len(self.visits) == 2:
            c2, h2 = map(value, self.visits[1][4:6])
            for name in ('热甲', '热乙', '热丙', '热丁', '咳甲', '咳丙'):
                out[name] = (blind[name], h2 if name.startswith('热') else c2)
        return out


def load(archive=None):
    pages, groups = defaultdict(dict), {}
    last = {}
    for n, title, no, c, text in rows('holdout_source.tsv', SOURCE):
        i = int(no)
        name, chapter, start, _ = BOOKS[n]
        require(title == chapter and i == start + len(pages[n]), (name, i))
        key = f'{n}:{c}'
        if text.startswith('（案'):
            require(text.startswith(f'（案{c}）') and key not in groups, key)
            groups[key] = Case(key, {}, [])
            last[n] = key
        require(last[n] == key, key)
        pages[n][i] = groups[key].source[i] = text
    for n, (_, _, lo, hi) in BOOKS.items():
        require(list(pages[n]) == list(range(lo, hi + 1)), n)
    require(list(groups) == [f'{n}:{j}' for n in BOOKS for j in range(1, 17)], '案序')
    for row in rows('holdout.tsv', READINGS):
        n, c, v, no, cough, heat, sweat, d, t, note = row
        case = groups[f'{n}:{c}']
        text = case.source[int(no)]
        require(int(v) == len(case.visits) + 1 <= 2, row)
        for reading in (cough, heat, sweat):
            require(reading == '.' or (len(reading) > 1 and reading[0] in '+-?'
                    and reading[1:] in text), row)
        require(all(x == '.' or x in text for x in (d, t)), row)
        require(not any(x in d + t for x in ('杏仁', '銀翹散', '桑菊飲')), row)
        if value(cough) == '+':
            require('咳' in cough or '嗽' in cough, row)
        case.visits.append(row)
    for case in groups.values():
        starts = [i for i, text in case.source.items()
                  if text.startswith(('（案', '又，二診', '又：', '二診：'))]
        require(starts == [int(r[3]) for r in case.visits], case.key)
        require(not any(w in t for w in ('銀翹散', '桑菊飲') for t in case.source.values()), case.key)
    screen(pages, archive)
    return groups


def wilson(k, n):
    z = 1.95996398454
    mid = (k + z*z/2) / (n + z*z)
    half = z * sqrt(k*(1-k/n) + z*z/4) / (n + z*z)
    return f'{k}/{n} ({k/n:.1%})，Wilson 95% [{max(0., mid-half):.1%}, {min(1., mid+half):.1%}]'


def count(pairs):
    total = len(pairs)
    valid = [(p, y) for p, y in pairs if y != '?']
    judged = [(p, y) for p, y in valid if len(p) == 1]
    hit = sum(p == y for p, y in judged)
    return (total, len(valid), total - len(valid), sum(not p for p, _ in pairs),
            sum(len(p) == 1 for p, _ in pairs), sum(len(p) for p, _ in pairs),
            sum(bool(set(p) & set(y)) for p, y in valid),
            sum(set(y) <= set(p) for p, y in valid),
            sum(bool(p) and set(p) <= set(y) for p, y in valid),
            hit, len(judged) - hit)


def summary(results):
    by_model = defaultdict(list)
    for scores in results.values():
        for model, pair in scores.items():
            by_model[model].append(pair)
    print('规则 总数 可判 未判 拒答 单值 总宽 相交 全覆盖 全受支持 单对 单错')
    for model, pairs in by_model.items():
        print(model, *count(pairs))
    pairs = by_model['C']
    n = sum(bool(p) for p, _ in pairs)
    k = sum(p == y for p, y in pairs)
    u = sum(bool(p) and y == '?' for p, y in pairs)
    if n:
        print('主问', wilson(k, n-u) if n > u else '无可判',
              f'未判全错至全对 [{k}/{n}, {k+u}/{n}]')
    print('主问错误', [key for key, r in results.items() if r['C'] == ('+', '-')])
    print('主问拒答中实见杏仁', [key for key, r in results.items() if r['C'] == ('', '+')])


def projections(groups, results):
    """揭示后计算任意固定单值映射在实表上的最少错误，不回写预测。"""
    buckets = defaultdict(list)
    for key, scores in results.items():
        row = groups[key].visits[0]
        bits = (row[4].startswith('+'), '肺' in row[7], '肺' in row[8])
        buckets[bits].append((key, scores['C'][1]))
    print('明咳、辨证明肺、治法明肺，有杏仁案号，无杏仁案号')
    for bits, chunk in sorted(buckets.items()):
        print(''.join('1' if b else '0' for b in bits),
              *([k for k, y in chunk if y == sign] for sign in BOTH))
    minima = []
    for k in range(4):
        counts = defaultdict(Counter)
        for bits, chunk in buckets.items():
            counts[bits[:k]].update(y for _, y in chunk)
        errors = sum(min(c['+'], c['-']) for c in counts.values())
        minima.append(errors)
        print('保留前', k, '项，最少错', errors)
    return minima


def check(groups, results):
    lines = (ROOT / 'corpus/温病条辨.txt').read_text(encoding='utf8').splitlines()
    require('咳者，加杏仁利肺氣' in lines[103] and '杏仁（二錢）' in lines[110], '方文')
    require(all(w in lines[107] for w in (*FIELDS, '桑菊飲主之')), '第六条')
    require(calls(Signs('+', '+', '?', True, True, True), '太陰風溫')['原方证'] == '+', '方证')
    require(sum(len(c.visits) for c in groups.values()) == 58, '诊数')
    for key, case in groups.items():
        scores = results[key]
        # 独立按当诊首个方段核杏仁字样，并校验附段不改变结论。
        first = case.visits[0]
        drug = '杏仁' in case.source[int(first[3])+1]
        require((scores['C'][1] == '+') == drug, key)
        require((scores['C'][0] == '+') == first[4].startswith('+'), key)
        require(scores['C'] == scores['中介'], key)
        require(not scores['原方证'][0], key)
        for model, (p, y) in scores.items():
            require(p in ('', '+', '-', BOTH) and y in ('+', '-', '?'), (key, model))
    # 与逐案手核的反例、缺失和相邻诊对照，不用于生成结果。
    errors = {k for k, r in results.items() if r['C'] == ('+', '-')}
    require(errors == {'1047:8', '1047:9', '1047:13', '1047:14', '1049:2', '1049:15'}, errors)
    for model, expected in {
        'C': (48, 48, 0, 28, 20, 20, 14, 14, 14, 14, 6),
        '加辨证': (48, 48, 0, 24, 24, 24, 16, 16, 16, 16, 8),
        '加治法': (48, 48, 0, 24, 24, 24, 16, 16, 16, 16, 8),
        '辨证肺': (48, 46, 2, 28, 20, 20, 11, 11, 11, 11, 8),
        '热甲': (10, 2, 8, 0, 4, 16, 0, 0, 0, 0, 2),
        '热乙': (10, 2, 8, 0, 2, 18, 2, 2, 1, 1, 0),
        '咳甲': (10, 3, 7, 0, 3, 17, 3, 3, 2, 2, 0),
    }.items():
        require(count([r[model] for r in results.values() if model in r]) == expected, model)
    print('H1 核对通过，48 案，58 诊，10 对。')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--check', action='store_true', help='核对原典、案组、段号、摘句与评分')
    p.add_argument('--archive', type=Path, help='可选三书原页目录，另读旧四门存页复核重录')
    p.add_argument('--book', choices=BOOKS, help='按书号汇总')
    p.add_argument('--case', help='查原段、判读和预测，例如 1053:9')
    p.add_argument('--model', help='逐案列示规则，例如 C、加辨证、热甲')
    p.add_argument('--projection', action='store_true', help='事后复算三项记录压缩后的最少错误')
    args = p.parse_args()
    groups = load(args.archive)
    results = {key: c.compare() for key, c in groups.items()}
    if args.check:
        check(groups, results)
    selected = {k:r for k,r in results.items() if not args.book or k.startswith(args.book+':')}
    if args.case:
        if args.case not in selected:
            p.error('无此案，案号取 1 至 16')
        case = groups[args.case]
        print(*BOOKS[args.case.split(':')[0]][:2], args.case)
        for no, text in case.source.items():
            print(no, text)
        print(READINGS)
        for row in case.visits:
            print(*row)
        print('规则 候选 参照')
        for model, (pred, ref) in selected[args.case].items():
            print(model, pred or '拒答', ref)
    elif args.projection:
        minima = projections(groups, selected)
        if not args.book:
            require(minima == [21, 13, 13, 13], minima)
    elif args.model:
        if not any(args.model in r for r in selected.values()):
            p.error('无此规则')
        print('案组 候选 参照')
        for key, scores in selected.items():
            if args.model in scores:
                pred, ref = scores[args.model]
                print(key, pred or '拒答', ref)
    else:
        summary(selected)


if __name__ == '__main__':
    main()
