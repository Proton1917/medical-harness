"""多方保比的有理数计算与原文对读。每方取一个正倍率，共用位只取一份。"""
import argparse
from collections import defaultdict, deque
from fractions import Fraction
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[3]
FIELDS = ('item', 'unit', 'prep', 'amount')
UNKNOWN = json.loads((ROOT/'solver/data/blend.json').read_text(encoding='utf8'))['unknown']


def require(ok, message):
    if not ok:
        raise ValueError(message)


def label(x):
    if x is None:
        return None
    require(type(x) is str, '标识须为字符串')
    return x.strip() if x.strip() not in UNKNOWN else None


def amount(raw):
    if type(raw) is int:
        raw = str(raw)
    raw = label(raw)
    if raw is None:
        return None
    require(re.fullmatch(r'[0-9]+(?:/[0-9]+|\.[0-9]+)?', raw), '量须为正有理数')
    x = Fraction(raw)
    require(x > 0, '量须为正有理数')
    return x


def solve(request):
    """按输入顺序，以一个共用位的首项连接其余各项。"""
    require(type(request) is dict and set(request) == {'parts'}, '只读 parts')
    parts = request['parts']
    require(type(parts) is list and parts, '缺原方')
    names, gaps, groups, seen = [], [], defaultdict(list), defaultdict(list)
    for i, part in enumerate(parts):
        require(type(part) is dict and set(part) == {'id', 'slots'}, '方记录字段')
        name = label(part['id'])
        require(name and name not in names, '原方标识为空或重复')
        names.append(name)
        require(type(part['slots']) is list and part['slots'], '每方须列出药位')
        for p, s in enumerate(part['slots'], 1):
            require(type(s) is dict and set(s) <= set(FIELDS), '药位字段')
            item, unit, prep = [label(s.get(k)) for k in FIELDS[:3]]
            q = amount(s.get('amount'))
            ref = dict(part=name, position=p)
            for field, issue in zip((item, unit, prep, q), ('名实未定', '单位未定', '制法未定', '量未定')):
                if field is None:
                    gaps.append(dict(issue=issue, refs=[ref]))
            if item:
                seen[item].append((unit, prep, ref))
            if item and unit and prep and q:
                groups[item, unit, prep].append((i, p, q))
    for records in seen.values():
        for n, issue in enumerate(('同名异单位', '同名异制')):
            if len({r[n] for r in records if r[n]}) > 1:
                gaps.append(dict(issue=issue, refs=[r[2] for r in records if r[n]]))

    graph = [[] for _ in names]
    for key, members in groups.items():
        i, p, u = members[0]
        for j, q, v in members[1:]:
            graph[i].append((i, j, key, p, q, u/v))
            graph[j].append((j, i, key, q, p, v/u))

    def reverse(e):
        i, j, k, p, q, r = e
        return j, i, k, q, p, 1/r

    def trace(i):
        chain = []
        while i in previous:
            chain.append(previous[i])
            i = previous[i][0]
        return chain

    def conflict(e):
        a, b = trace(e[0]), trace(e[1])
        while a and b and a[-1] == b[-1]:
            a.pop()
            b.pop()
        product = Fraction(1)
        path = []
        for i, j, (item, unit, prep), p, q, ratio in [e, *map(reverse, b), *reversed(a)]:
            path.append({'from': names[i], 'to': names[j], 'item': item, 'unit': unit,
                         'prep': prep, 'left': p, 'right': q, 'ratio': str(ratio)})
            product *= ratio
        require(product != 1, '闭路乘积')
        return dict(status='conflict', gaps=gaps, components=[], cycle=path, product=str(product))

    previous, scales, roots, components = {}, {}, {}, {}
    for start in range(len(names)):
        if start in scales:
            continue
        scales[start] = Fraction(1)
        roots[start] = start
        queue = deque([start])
        components[start] = dict(root=names[start], scales={}, slots=[])
        while queue:
            i = queue.popleft()
            for e in graph[i]:
                j = e[1]
                z = scales[i] * e[-1]
                if j in scales:
                    if scales[j] != z:
                        return conflict(e)
                    continue
                roots[j], scales[j], previous[j] = start, z, e
                queue.append(j)
    for i, name in enumerate(names):
        components[roots[i]]['scales'][name] = str(scales[i])
    for (item, unit, prep), members in groups.items():
        i, p, u = members[0]
        x = u * scales[i]
        require(all(q * scales[j] == x for j, _, q in members), '共用量不合')
        refs = [dict(part=names[j], position=k) for j, k, _ in members]
        components[roots[i]]['slots'].append(dict(item=item, unit=unit, prep=prep,
                                                  amount=str(x), refs=refs))
    return dict(status='incomplete' if gaps else 'solved', gaps=gaps,
                components=list(components.values()), cycle=[], product=None)


def classical():
    """核对投料和分煎原文，抽取两方去皮桂枝、炙甘草，不把单次体积代入投料。"""
    lines = (ROOT/'corpus/伤寒杂病论.txt').read_text(encoding='utf8').splitlines()
    anchors = {
        193: '〔12〕太陽中風', 194: '桂枝湯方', 196: '以水七升，微火煮取三升',
        230: '〔23〕太陽病', 233: '本云：桂枝湯三合，麻黃湯三合，併為六合，頓服。',
        237: '〔25〕服桂枝湯', 240: '本云：桂枝湯二分，麻黃湯一分，合為二升，分再服。今後合為一方。',
        294: '〔35〕太陽病', 295: '麻黃湯方', 297: '煮取二升半，去滓，溫服八合。',
        1635: '〔3.2〕百合病發汗後者，百合知母湯主之。',
        1637: '百合（七枚，擘）　知母（三兩，切）',
        1638: '取一升，去滓；別以泉水二升煎知母，取一升，去滓；後合和，煎取一升五合',
    }
    for line, quote in anchors.items():
        require(quote in lines[line-1], f'底本第{line}行')
    parts = []
    for name, line in [('桂枝汤〔12〕', 195), ('麻黄汤〔35〕', 296)]:
        slots = []
        for item, prep in [('桂枝', '去皮'), ('甘草', '炙')]:
            hits = re.findall(item + '（([一二三])兩，' + prep + '）', lines[line-1])
            require(len(hits) == 1, f'药列第{line}行')
            n = str('〇一二三'.index(hits[0]))
            slots.append(dict(item=item, prep=prep, unit='两', amount=n))
        parts.append(dict(id=name, slots=slots))
    return dict(parts=parts)


def triangle():
    return dict(parts=[dict(id=name, slots=[dict(item=x, unit='两', prep='同制', amount=str(n))
                                           for x, n in row])
                       for name, row in [('甲', [('甲药', 1), ('乙药', 1)]),
                                         ('乙', [('乙药', 1), ('丙药', 1)]),
                                         ('丙', [('丙药', 1), ('甲药', 2)])]])


def shared(entire=False):
    """逐位读取三处制本。取同名交集前保留真实单位与所列处理。"""
    sys.path.insert(0, str(ROOT/'formal/tools'))
    from application.versions import get_version
    rows = [get_version("SH", n) for n in (1056, 227, 371)]
    names = defaultdict(set)
    for v in rows:
        for s in v['slots']:
            names[s['material']].add(v['id'])
    parts = []
    for v in rows:
        article = v['sources'][v['locations'][0]]['clause']
        slots = []
        for s in v['slots']:
            if not entire and len(names[s['material']]) < 2:
                continue
            term, = s['quantity']['terms']
            require(s['role'] == 'member' and all(tag == 'preparation' for tag, _ in s['process']),
                    s['raw'])
            x = Fraction(term['numerator'], term['denominator'])
            slots.append(dict(item=s['material'], unit=term['unit'], amount=str(x),
                              prep='、'.join(label for _, label in s['process']) or None))
        parts.append(dict(id=f"〔{article}〕{v['name']}", slots=slots))
    return dict(parts=parts)


def check():
    for sample in (classical(), triangle(), shared()):
        trial = solve(sample)
        require(trial['status'] == 'conflict', '应有不相容闭路')
        for part in sample['parts']:
            for slot in list(part['slots']):
                pos = part['slots'].index(slot)
                part['slots'].pop(pos)
                require(solve(sample)['status'] == 'solved', '逐位撤项')
                part['slots'].insert(pos, slot)
    actual = shared(True)
    require(solve(actual)['status'] == 'conflict', '全列不相容')
    for i in range(3):
        pair = shared()['parts']
        pair.pop(i)
        require(solve({'parts': pair})['status'] == 'solved', '逐方撤项')
    example = triangle()
    example['parts'][2]['slots'][1]['amount'] = '1'
    require(solve(example)['status'] == 'solved', '单位闭路')
    example['parts'][1]['slots'][0]['amount'] = None
    require(solve(example)['status'] == 'incomplete', '未定量')
    print('已核两方与三方闭路、逐位撤项、可行见证、未定量和底本引文。')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    parser.add_argument('--example', choices=('classical', 'triangle', 'shared', 'entire'))
    parser.add_argument('--input-only', action='store_true')
    args = parser.parse_args()
    if args.check:
        check()
    else:
        examples = {'classical': classical, 'triangle': triangle, 'shared': shared, 'entire': lambda: shared(True)}
        data = examples[args.example]() if args.example else json.load(sys.stdin)
        print(json.dumps(data if args.input_only else solve(data), ensure_ascii=False, indent=2))
