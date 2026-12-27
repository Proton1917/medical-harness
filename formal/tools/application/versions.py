"""三书制本的药位、方后、方名依据与候选复核。只读统一导出和原典。"""
import argparse
from collections import Counter, defaultdict
from copy import deepcopy
from fractions import Fraction
from functools import lru_cache
import json
from pathlib import Path
import sys

TOOLS = Path(__file__).resolve().parents[1]
if str(TOOLS) not in sys.path:
    sys.path.insert(0, str(TOOLS))

from global_ledger import require
from global_math import CONFIGS
from global_objects import properties
from lookup import read_document, sources
from outline import BOOKS, ROOT


def _selected(g, k):
    return g['parameters'].get(k, {}).get('selected', g['formulae'][g['citations'][k]['formula']])


def _items(doc):
    return {a['id']: a for s in doc['research']['locations'] for a in s['items']}


def slot_table(doc):
    """依照 joint 属性取各位量词。另按原分项区间接入处理，保留否定及辅料。"""
    g, items = doc['global'], _items(doc)
    index = g['objects']['index']
    props = properties(g, 'joint')
    table = []
    outside = []
    extras = 0
    for i, recipe in enumerate(g['recipes']):
        row = []
        table.append(row)
        order = recipe['clauses'].index
        for pos, raw in enumerate(recipe['members'], 1):
            refs = sorted(index['recipes'][i][pos - 1], key=order)
            base = ('recipe', i, pos)
            ((material, role), (root,)), = props[base + (('member',),)].items()
            quantity, subsidiary, process, proportions = None, [], [], []
            for key in ('quantity', 'proportion', 'unquantified'):
                values = props.get(base + ((key,),))
                if values:
                    (value, (ref,)), = values.items()
                    if key == 'proportion':
                        proportions.append(value)
                        if quantity is not None:
                            continue
                    require(quantity is None and ref in refs, ('量词归属', i, pos, ref))
                    quantity = (_selected(g, ref)['args']['quantity'] if key == 'quantity'
                                else {key: value})
            for k in refs:
                f = _selected(g, k)
                a = f['args']
                require(f['recipe'] == i and a['position'] == pos, ('药位归属', k))
                if a['material'] != material:
                    subsidiary.append(dict(ref=k, args=a, when=f['when'], unless=f['unless']))
                if k in index['process']['sources']:
                    entry = index['process']['sources'][k]
                    require(entry['value'] == items[k]['object'], ('限定值', k))
                    process.append(k)
            row.append(dict(position=pos, material=material, role=role, raw=raw, quantity=quantity,
                            process=process, proportions=proportions, subsidiary=subsidiary, root=root, refs=refs))
        owned = {k for slot in row for k in slot['refs']}
        for k in recipe['clauses']:
            if k in owned:
                continue
            f = _selected(g, k)
            if f['relation'] != '处理':
                continue
            a = items[k]
            hit = [slot for slot in row if recipe['name'] + '中' + slot['material']
                   == f['subject'][1] == a['subject']]
            if not hit:
                outside.append(k)
                continue
            slot, = hit
            source = items[slot['root']]
            require(f['recipe'] == i and slot['root'].split('@')[0] == k.split('@')[0]
                    and source['start'] <= a['start'] < a['end'] <= source['end']
                    and f['mode'] in ('陈述', '否定') and not f['time'], ('处理归位', k))
            slot['process'].append(k)
            slot['refs'].append(k)
            extras += 1
        for slot in row:
            slot['refs'].sort(key=order)
            slot['process_refs'] = sorted(slot['process'], key=order)
            slot['process'] = [
                [index['process']['sources'][k]['kind'] if k in index['process']['sources']
                 else 'negative' if _selected(g, k)['mode'] == '否定' else 'preparation',
                 items[k]['object']] for k in slot['process_refs']]
    require(extras == 99 and outside == ['JG05.49@9', 'JG07.61@8'], ('处理分项', extras, outside))
    return table


# 仅补入本处明确相关的语境。异名、异书、后诊与同一方名的给证分开。
CONTEXT = {
    ('WB', 100): ['WB01B.1@1', 'WB01B.1@2', 'WB01B.2@1', 'WB01B.2@2',
                  'WB01B.2@3', 'WB01B.2@4', 'WB01B.2@5'],
    ('WB', 103): ['WB01B.1@2', 'WB01B.2@1', 'WB01B.2@5'],
    ('SH', 195): ['SH05B.11@2', 'SH05B.11@6', 'SH05B.11@7'],
    ('JG', 2086): ['JG10.52@5'],
    ('JG', 2979): ['JG22.49@1', 'JG22.49@2'],
    ('SH', 1483): ['SH12B.5@1'],
    ('WB', 1299): [f'WB03H.33@{i}' for i in range(1, 7)],
    ('WB', 1305): [f'WB03H.39@{i}' for i in range(1, 5)],
    ('WB', 1310): [f'WB03H.44@{i}' for i in range(1, 4)],
}
LINKS = {
    (('SH', 195), 'SH05B.5@1'): '〔13〕同名接〔12〕邻条方文，须取此读法',
    (('WB', 103), 'WB01B.1@1'): '第五条承上条，另核已服及复察',
    (('JG', 2700), 'JG20.2@7'): '原文指下利中，转引不改原分项语气',
}
FIELDS = ('position', 'material', 'role', 'quantity', 'proportions', 'process', 'subsidiary')


def _part(g, item, active):
    k = item['id']
    cite, f = g['citations'][k], _selected(g, k)
    mask = 1 << CONFIGS.index('joint')
    laws = []
    for j in cite.get('laws', []):
        body, head, kind, refs = g['program']['laws'][j]
        if j in active and refs.get(k, 0) & mask:
            laws.append(dict(id=j, body=body, head=head, kind=kind))
    result = {key: value for key, value in item.items() if key != 'test'}
    result.update(source=k.split('@')[0], formula=cite['formula'], strength=f['strength'],
                  predicate=f['predicate'], frame=f['frame'], when=f['when'], unless=f['unless'],
                  timing=f['time'], args=f['args'], use=cite['use'], laws=laws)
    if k in g['parameters']:
        result['reading'] = g['parameters'][k]
    if 'limit' in cite:
        result['limit'] = cite['limit']
    return result


def _build(doc):
    g, loc, items = doc['global'], sources(doc), _items(doc)
    slots = slot_table(doc)
    active = set(g['profiles']['joint']['active'])
    atoms = g['program']['atoms']
    selectors = {a[1]: j for j, a in enumerate(atoms) if a and a[0] == 'formulation'}
    named = defaultdict(list)
    by_clause = defaultdict(list)
    for l, entry in loc.items():
        if entry['clause'] and l[:2] in ('SH', 'JG', 'WB'):
            by_clause[l[:2], entry['chapter_line'], entry['clause']].append(l)
    for k in items:
        f = _selected(g, k)
        if f['predicate'] == 'prescribed':
            named[k[:2], f['object'][1]].append(k)
    rows = {}
    groups = defaultdict(list)
    corpus = {b: (ROOT / 'corpus' / (BOOKS[b] + '.txt')).read_text(encoding='utf8').splitlines()
              for b in ('SH', 'JG', 'WB')}
    for i, rec in enumerate(g['recipes']):
        occurrence, = rec['occurrences']
        lines = occurrence['locations']
        title = loc[lines[0]]
        book, line = lines[0][:2], loc[lines[1]]['line']
        key = (book, line)
        require(key not in rows, ('重复药列', key))
        name, = {_selected(g, x['root'])['args']['prescription'] for x in slots[i]}
        groups[name].append(dict(book=book, line=line, id=i, title=rec['name']))
        parts = {k: _part(g, items[k], active) for k in rec['clauses']}
        other = [_part(g, a, active) for l in lines for a in loc[l]['items'] if a['id'] not in parts]
        owned = {k for x in slots[i] for k in x['refs']}
        require(owned <= parts.keys(), ('药位无分项', i))
        # 一行中可兼有列药和服法，一方也可分行列药。按药位归属剥离，不切固定行数。
        post = [a for k, a in parts.items() if k not in owned and a['source'] != lines[0]]
        heading = [a for k, a in parts.items() if k not in owned and a['source'] == lines[0]]
        conditions = []
        for k in named[book, name]:
            a = _part(g, items[k], active)
            at = loc[a['source']]
            local = bool(title['clause']) and at['chapter_line'] == title['chapter_line'] and (
                at['clause'] == title['clause'])
            a['link'] = LINKS.get((key, k), '同篇同条同方名' if local else '仅同书同方名')
            a['local'] = local
            conditions.append(a)
        context = [_part(g, items[k], active) for k in CONTEXT.get(key, [])]
        # 同条异名、先后次序和加减均是待核线索。不能从邻接直接补方证。
        nearby = []
        if not any(a['local'] and _positive(a) for a in conditions):
            seen = {a['id'] for a in conditions + context}
            for l in by_clause[book, title['chapter_line'], title['clause']]:
                if loc[l]['line'] >= title['line']:
                    continue
                for a in loc[l]['items']:
                    if a['id'] not in seen and a['layer'] == '正文' and (
                            _selected(g, a['id'])['predicate'] in ('prescribed', 'indication')
                            or a['object'] == name or a['relation'] in ('底方', '加药', '去药', '治法')):
                        nearby.append(_part(g, a, active))
        allparts = [*parts.values(), *other, *conditions, *context, *nearby]
        keys = dict.fromkeys([*lines, *(a['source'] for a in allparts)])
        refs = {l: {field: loc[l][field] for field in
                    ('key', 'book', 'chapter', 'clause', 'line', 'text', 'readings')} for l in keys}
        for k, entry in refs.items():
            require(k[:2] == book and corpus[book][entry['line']-1] == entry['text'], ('底本行', k))
        for a in allparts:
            require(refs[a['source']]['text'][a['start']:a['end']] == a['quote'], ('分项引文', a['id']))
        ids = {abs(t) for a in allparts for law in a['laws']
               for t in [*law['body'], law['head']] if t}
        ids.add(selectors[i])
        rows[key] = dict(id=i, name=name, title=rec['name'], book=book, line=line, locations=lines,
                         selector=selectors[i], slots=slots[i], heading=heading, post=post,
                         ingredients=[a for k, a in parts.items() if k in owned],
                         adjacent=other, nearby=nearby, sources=refs, conditions=conditions, context=context,
                         atoms={str(j): atoms[j] for j in sorted(ids)})
    for v in rows.values():
        v['same_name'] = [a for a in groups[v['name']] if a['id'] != v['id']]
        v['evidence'] = _evidence(v)
        v['gaps'] = _gaps(v)
        v['ratios'] = _ratios(v['slots'])
    require(len(rows) == 524, '制本数')
    return rows


def _positive(a):
    return a['layer'] == '正文' and a['strength'] in ('advised', 'permitted') and bool(a['laws'])


def _evidence(v):
    if any(a['local'] and _positive(a) for a in v['conditions']):
        return '同条正文宜可'
    if any(a['local'] and a['layer'] == '正文' and a['strength'] == 'actual'
           for a in v['conditions']):
        return '同条正文陈述'
    if any(a['predicate'] == 'indication' for a in v['heading'] + v['post']):
        return '方中主治'
    if v['conditions']:
        return '另有同书方名'
    if v['nearby'] or any(a['relation'] == '主治' for a in v['adjacent']):
        return '同条线索或同处主治'
    return '待考'


SPECIAL_GAPS = {
    ('SH', 1483): '卷末无条号。〔352〕方题另有当归二字，且1211行当归三两、此处二两',
    ('JG', 1748): '仅据头风摩散方名与摩法不能恢复独立方证',
    ('JG', 2979): '〔22.20〕记温阴中坐药，尚缺由诊察到此用法的前件',
    ('JG', 2999): '方题有归属疑问，不能从长服及增量反推所治',
    ('JG', 3032): '又方未另列主治，不自动继承前方的适用条件',
    ('WB', 1490): '方后有便溏、淋带、癥瘕加减，不能由加减条件反推底方指征',
    ('WB', 1299): '加减见下行按语，未并入方文',
    ('WB', 1305): '加减见下行按语，未并入方文',
    ('WB', 1310): '下行按语指《伤寒论》分量制法，尚须逐位核对药名、顺序和处理',
    ('WB', 103): '衄支去豆豉，药列作淡豆豉，所指须核。减其制未定减量数',
    ('SH', 195): '〔16〕两项用桂枝简称，另列语境，不自动合并禁令',
    ('JG', 2086): '前方以桂枝汤五合解之，不能移入〔17.36〕攻表方证',
}


def _gaps(v):
    gaps = []
    if not any(a['local'] and _positive(a) for a in v['conditions']):
        gaps.append('未接到同条正文的宜或可用方律，另核主治、语气及方名所指')
    if v['same_name']:
        gaps.append('另有同名制本，不共用药列、方证或方后')
    missing = [str(s['position']) for s in v['slots'] if s['quantity'] is None]
    if missing:
        gaps.append('主列量词未定的药位为' + '、'.join(missing))
    if not v['post']:
        gaps.append('制本索引未另接方后分项，不能推定无服法或禁忌')
    if any(not a['laws'] for a in v['post']):
        gaps.append('部分方后分项无本配置生效律')
    if v['adjacent']:
        gaps.append('同处另有分项未编入本制本，需辨明注文、异读和归属')
    if (v['book'], v['line']) == ('WB', 100):
        gaps.append('煎服回指的目标、所含步骤、剂量尺度和复察同指须另给')
    if (v['book'], v['line']) in SPECIAL_GAPS:
        gaps.append(SPECIAL_GAPS[v['book'], v['line']])
    return gaps


@lru_cache(maxsize=1)
def _index():
    return _build(read_document())


_configured = None


def configure_document(doc):
    """复用调用方的完整导出，缓存投影，不持有原文档。传 None 后恢复按需读取。"""
    global _configured
    _index.cache_clear()
    _configured = _build(doc) if doc is not None else None


def _rows():
    return _configured if _configured is not None else _index()


def _candidate(v):
    return dict(slots=[{k: x[k] for k in FIELDS} for x in v['slots']],
                post=[{k: a[k] for k in ('id', 'subject', 'relation', 'object', 'mode',
                                          'when', 'unless', 'timing', 'args')} for a in v['post']])


def get_version(book, line):
    """按分书代码、药列首行查一处制本。返回独立副本，允许编辑 candidate。"""
    v = _rows()[book, line]
    result = deepcopy(v)
    result['candidate'] = deepcopy(_candidate(v))
    if (book, line) == ('WB', 100):
        target = _rows()['SH', 195]
        result['reference'] = dict(source='WB01A.16@1', assumption='试指〔12〕，范围另定',
                                   target={'book': 'SH', 'line': 195},
                                   methods=['SH05B.4@3', 'SH05B.4@4', 'SH05B.4@7'],
                                   stop='SH05B.4@14', repeat='SH05B.4@16',
                                   text=target['sources']['SH05B.4']['text'])
    return result


def _simple_amount(q):
    """只合并同一原单位、同一量纲的正有理数。"""
    if not isinstance(q, dict) or q.get('op') not in ('sum', 'components'):
        return None
    terms = q.get('terms')
    if not isinstance(terms, list) or not terms:
        return None
    unit = None
    value = Fraction()
    for t in terms:
        if not isinstance(t, dict):
            return None
        u = (t.get('dimension'), t.get('unit'))
        n, d = t.get('numerator'), t.get('denominator')
        if (not all(isinstance(x, str) and x for x in u) or (unit and u != unit)
                or type(n) is not int or type(d) is not int or min(n, d) <= 0):
            return None
        unit = u
        value += Fraction(n, d)
    return unit, value


def _ratios(slots):
    by_unit = defaultdict(list)
    for slot in slots:
        if slot.get('role') != 'member':
            continue
        pair = _simple_amount(slot.get('quantity'))
        if pair:
            by_unit[pair[0]].append((slot.get('position'), pair[1]))
    return [dict(dimension=dim, unit=unit, positions=[p for p, x in seq],
                 ratios=[str(x / seq[0][1]) for p, x in seq])
            for (dim, unit), seq in by_unit.items() if len(seq) > 1]


def _same(x, y):
    if type(x) is not type(y):
        return False
    if isinstance(x, dict):
        return x.keys() == y.keys() and all(_same(x[k], y[k]) for k in x)
    if isinstance(x, list):
        return len(x) == len(y) and all(_same(a, b) for a, b in zip(x, y))
    return x == y


def _compare(expected, candidate):
    if not isinstance(candidate, dict):
        raise ValueError('候选须为对象')
    changes = []
    for field, records in expected.items():
        got = candidate.get(field)
        if not isinstance(got, list) or not all(isinstance(x, dict) for x in got):
            raise ValueError(field + ' 须为对象列表')
        for i in range(max(len(records), len(got))):
            if i >= min(len(records), len(got)):
                changes.append(dict(section=field, position=i+1,
                                    change='新增' if i >= len(records) else '缺项',
                                    record=got[i] if i >= len(records) else records[i]))
                continue
            a, b = records[i], got[i]
            for k in sorted(a.keys() | b.keys()):
                if k not in a or k not in b or not _same(a[k], b[k]):
                    changes.append(dict(section=field, position=i+1, field=k,
                                        change='新增' if k not in a else '缺项' if k not in b else '差异',
                                        original=a.get(k), candidate=b.get(k)))
    if candidate.keys() != expected.keys():
        raise ValueError('候选只读取 slots 与 post')
    return changes


def _branches(parts, facts):
    # 每条律的每个来源独立检查。不能把另一律已有的结论作本律前件齐全。
    results = []
    for a in parts:
        for law in a['laws']:
            missing = [x for x in law['body'] if x not in facts]
            opposed = [x for x in missing if -x in facts]
            results.append(dict(id=a['id'], law=law['id'], kind=law['kind'], head=law['head'],
                                status='有反证' if opposed else '缺证' if missing else '前件齐',
                                missing=missing, opposed=opposed, strength=a['strength'],
                                layer=a['layer'], link=a.get('link')))
    return results


def review_version(book, line, candidate, facts=()):
    """核对候选和原制本，另对原制本作同一次决定的直接前件检查。"""
    v = _rows()[book, line]
    expected = _candidate(v)
    changes = deepcopy(_compare(expected, candidate))
    repeated = [m for m, count in Counter(x['material'] for x in candidate['slots']
                if isinstance(x.get('material'), str) and x.get('role') != 'removed').items() if count > 1]
    if not isinstance(facts, (list, tuple, set, frozenset)) or any(type(x) is not int or not x for x in facts):
        raise ValueError('facts 须为非零有号原子号列表')
    facts = set(facts)
    if facts & {-x for x in facts} or -v['selector'] in facts:
        raise ValueError('输入同时给出相反证据或否定所核制本')
    needed = {abs(x) for group in ('ingredients', 'conditions', 'post', 'context')
              for a in v[group] for law in a['laws'] for x in law['body']}
    used = {x for x in facts if abs(x) in needed}
    local = used | {v['selector']}
    condition = _branches(v['conditions'], used)
    positive = [x['id'] for x in condition if x['layer'] == '正文' and x['kind'] == 'direct'
                and x['status'] == '前件齐' and x['strength'] in ('advised', 'permitted')]
    barred = [x['id'] for x in condition if x['layer'] == '正文' and x['kind'] == 'direct'
              and x['status'] == '前件齐' and x['strength'] == 'forbidden']
    return dict(book=book, line=line, matches=not changes, differences=changes,
                repeated=repeated, ratios=dict(original=_ratios(v['slots']), candidate=_ratios(candidate['slots'])),
                unused=sorted(facts-used), reference_checks=dict(
                    conditions=condition, positive=sorted(set(positive)), forbidden=sorted(set(barred)),
                    ingredients=_branches(v['ingredients'], local), post=_branches(v['post'], local),
                    context=_branches(v['context'], used)),
                gaps=v['gaps'][:], scope='同书方名与原制本分项的直接前件',
                unchecked=['病例同指与时序实证', '加减后全方作用与配伍', '累计暴露及合并用药',
                           '现代制品、过敏、特殊人群、器官功能和安全性'])


def reference_trial(volumes, facts=(), *, same_review=False, warm=False, same_sweat=False):
    """吴氏回指试取〔12〕。只比较比例及两项附加的初服分支，不生成跨书律。"""
    if not isinstance(volumes, (list, tuple)) or len(volumes) != 3 or any(
            type(x) not in (str, int) for x in volumes):
        raise ValueError('水、煮取、每服须给三个正有理数')
    values = [Fraction(x) for x in volumes]
    if min(values) <= 0 or any(type(x) is not bool for x in (same_review, warm, same_sweat)):
        raise ValueError('体积须正，同指与辛温假设须为布尔值')
    if not isinstance(facts, (list, tuple, set, frozenset)) or any(type(x) is not int or not x for x in facts):
        raise ValueError('facts 须为非零有号原子号列表')
    given = set(facts)
    sh, wb = _rows()['SH', 195], _rows()['WB', 100]
    if given & {-x for x in given} or {sh['selector'], -sh['selector'], -wb['selector']} & given:
        raise ValueError('试读只固定吴氏制本，输入不得同时给出相反证据')
    parts = {a['id']: a for a in sh['post'] + wb['context']}
    method = [parts['SH05B.4@' + str(j)] for j in (3, 4, 7)]
    scale = [v / _simple_amount(a['args']['quantity'])[1] for v, a in zip(values, method)]
    stop, repeat, barred = (parts[k] for k in ('SH05B.4@14', 'SH05B.4@16', 'WB01B.2@3'))
    # 试改的只是制本选择前件。不得用原方药列及剂量替代吴氏药列。
    selected = [stop, repeat] if same_review else []
    tests = _branches(selected, given | {sh['selector']}) + _branches([barred], given)
    fired = {t['id'] for t in tests if t['status'] == '前件齐'}
    incompatible = same_sweat and ({721, -35158} <= given or {-721, 35158} <= given)
    conflict = same_review and warm and {repeat['id'], barred['id']} <= fired
    return dict(source='WB01A.16@1', method=[a['id'] for a in method], proportional=len(set(scale)) == 1,
                same_values=all(q == 1 for q in scale), same_review=same_review, warm=warm,
                same_sweat=same_sweat, input_conflict=incompatible,
                repeat_conflict=None if incompatible else conflict, branches=tests,
                scope='试指〔12〕并只取水、取液、每服之比。另可试转同次停续，辛温禁令限原表读法。')


def search_versions(*, name=None, drug=None, book=None, line=None, source=None):
    """原题与显示名可按片段查，药名和药位原文按片段查，仅作检索。"""
    for v in _rows().values():
        if book and v['book'] != book:
            continue
        if line is not None and line not in [v['sources'][k]['line'] for k in v['locations']]:
            continue
        if source and not any(source == a['id'] or source == a['source']
                              for group in ('conditions', 'heading', 'ingredients', 'post',
                                            'context', 'adjacent', 'nearby') for a in v[group]):
            continue
        title = v['sources'][v['locations'][0]]
        if name and not any(name in t for t in (v['title'], v['name'], title['text'])):
            continue
        if drug and not any(drug in s['material'] or drug in s['raw'] for s in v['slots']):
            continue
        yield dict(book=v['book'], line=v['line'], chapter=title['chapter'], clause=title['clause'],
                   name=v['name'], title=v['title'], id=v['id'], evidence=v['evidence'],
                   slots=len(v['slots']), post=len(v['post']), gaps=v['gaps'][:])


def check():
    from global_closure import accepted
    from global_named import program
    from unified_recipes import catalogue

    doc = read_document()
    configure_document(doc)
    rows, g = _rows(), doc['global']
    forms, _ = catalogue(doc)
    live = set(accepted(program(g)['laws'], 'joint'))
    require(len(live) == 53382, '联合律范围')
    counts = Counter(v['evidence'] for v in rows.values())
    require(counts == {'同条正文宜可': 281, '同条正文陈述': 131, '方中主治': 40,
                       '另有同书方名': 21, '同条线索或同处主治': 45, '待考': 6}, counts)
    total = Counter()
    for key, v in rows.items():
        i = v['id']
        original = g['recipes'][i]
        title, form = forms[i]
        require(title == v['title'] and len(form) == len(v['slots']), ('药位数', key))
        for p, (slot, (root, measures, process)) in enumerate(zip(v['slots'], form), 1):
            require((slot['material'], slot['role']) == root and slot['position'] == p and
                    slot['raw'] == original['members'][p-1] and
                    any(slot['raw'] in v['sources'][l]['text'] for l in v['locations']), ('药位', key, p))
            indexed = [tuple(x) for x, k in zip(slot['process'], slot['process_refs'])
                       if k in g['objects']['index']['process']['sources']]
            require(tuple(sorted(indexed)) == process, ('处理', key, p))
            q = slot['quantity']
            require(bool(measures) == bool(q), ('缺量', key, p))
            for kind, value in measures:
                if kind == 'proportion':
                    require(value in slot['proportions'], ('份比', key, p))
                elif kind == 'unquantified':
                    require(q[kind] == value, ('不定量', key, p))
                elif value[0] == 'terms':
                    require(q['terms'] == list(map(dict, value[1])), ('单位或数值', key, p))
                else:
                    actual = dict(value)
                    if 'factors' in actual:
                        actual['factors'] = list(actual['factors'])
                    if 'values' in actual:
                        actual['values'] = list(actual['values'])
                    require(q == actual, ('比较量', key, p))
            total.update(slots=1, process=len(slot['process']), missing=int(q is None))
        main = v['heading'] + v['ingredients'] + v['post']
        require(Counter(a['id'] for a in main) == Counter(original['clauses']), ('丢失或重复', key))
        for a in main + v['conditions'] + v['context'] + v['nearby'] + v['adjacent']:
            k = a['id']
            expected = [j for j in g['citations'][k].get('laws', [])
                        if j in live and g['program']['laws'][j][3][k] & (1 << CONFIGS.index('joint'))]
            require([law['id'] for law in a['laws']] == expected, ('来源生效律', k))
            for law in a['laws']:
                require([law['body'], law['head'], law['kind']] == g['program']['laws'][law['id']][:3],
                        ('律或时点', k))
        for a in v['conditions']:
            require(a['id'].startswith(key[0]) and _selected(g, a['id'])['object'][1] == v['name'],
                    ('跨书或异名误联', key, a['id']))
        candidate = json.loads(json.dumps(_candidate(v)))
        result = review_version(*key, candidate)
        require(result['matches'] and not result['repeated'], ('原制本未还原', key))
        candidate['slots'].pop()
        require(not review_version(*key, candidate)['matches'], ('漏末味', key))
        total.update(versions=1, clauses=len(main), locations=len(v['locations']),
                     post=len(v['post']), with_post=int(bool(v['post'])),
                     post_laws=sum(bool(a['laws']) for a in v['post']))
    require(total == dict(versions=524, slots=2751, missing=135, process=817, clauses=10574,
                          locations=1560, post=3691, with_post=507, post_laws=3685), total)
    _examples(rows)
    return dict(total=total, evidence=counts, examples='回指、停续、禁例、量比、误联与改方核对通过')


def _examples(rows):
    sh, wb, yin, bai = (get_version(*k) for k in [('SH', 195), ('WB', 100), ('WB', 103), ('WB', 117)])
    require(sh['ratios'][0]['ratios'][1] == '1' and wb['ratios'][0]['ratios'][1] == '1/2'
            and len(sh['same_name']) == 3 and len(bai['same_name']) == 1, '同名与量比')
    require([a['material'] for a in yin['slots']] ==
            ['连翘', '银花', '苦桔梗', '薄荷', '竹叶', '生甘草', '芥穗', '淡豆豉', '牛蒡子']
            and bai['slots'][0]['process'] == [['preparation', '研']], '吴氏方列')
    require(rows['JG', 1748]['slots'][0]['proportions'] == ['equal_parts'] and
            rows['JG', 1748]['slots'][0]['quantity']['terms'][0]['unit'] == '枚', '兼有份比和计件')
    require(rows['JG', 2073]['slots'][0]['process'] == [
                ['size', '大者'], ['preparation', '熬'], ['preparation', '去皮'], ['negative', '㕮咀']] and
            rows['WB', 411]['slots'][34]['subsidiary'][0]['args']['material'] == '高米醋'
            and rows['WB', 1490]['slots'][10]['subsidiary'][0]['args']['material'] == '九制洋参',
            '否定、辅料和替代')
    require(len(list(search_versions(name='桂枝湯方', book='WB', line=101))) == 1 and
            len(list(search_versions(source='SH05B.4@14'))) == 1, '反查')
    changes = review_version('SH', 195, wb['candidate'])
    require(not changes['matches'] and {d.get('field') for d in changes['differences']} >=
            {'quantity', 'material', 'process'}, '跨书同名候选')
    same = deepcopy(sh['candidate'])
    same['slots'][0]['quantity']['terms'][0]['numerator'] = 6
    require(review_version('SH', 195, same)['ratios']['candidate'][0]['ratios'][1] == '1/2',
            '改量应改比')
    same = deepcopy(sh['candidate'])
    same['post'][13]['when'] = ['and', '汗出']
    require(not review_version('SH', 195, same)['matches'], '误删病差')
    for v, k in [(wb, 'WB01A.12@1'), (yin, 'WB01A.12@2'), (yin, 'WB01B.1@1'),
                 (bai, 'WB01B.9@1'), (bai, 'WB01B.19@3'), (bai, 'WB01B.13@1'),
                 (bai, 'WB01B.13@2'), (sh, 'SH05B.1@5'), (sh, 'SH05B.5@1'),
                 (sh, 'SH05B.4@14'), (sh, 'SH05B.4@16')]:
        group = 'post' if k in {a['id'] for a in v['post']} else 'conditions'
        part, = [a for a in v[group] if a['id'] == k]
        for law in part['laws']:
            body = set(law['body']) - {v['selector']}

            def hits(facts):
                test = review_version(v['book'], v['line'], v['candidate'], facts)
                return any(x['id'] == k and x['law'] == law['id'] and x['status'] == '前件齐'
                           for x in test['reference_checks'][group])
            require(hits(body) and all(not hits(body - {x}) and not hits((body - {x}) | {-x})
                                      for x in body), ('撤项或反转', k))
    require(not review_version('WB', 100, wb['candidate'], [721, 35154, 35155])
            ['reference_checks']['positive'], '不得以伤寒方后反推温病方证')
    common = [35154, -35158, 49685, 49975]
    require(reference_trial([14, 6, 2])['proportional'] and not reference_trial([14, 6, 2])['same_values']
            and not reference_trial([8, 3, 1])['proportional'], '比例和绝对量')
    def trial(xs, same=True, warm=True):
        return reference_trial([7, 3, 1], xs, same_review=same, warm=warm)['repeat_conflict']
    require(trial(common) and not trial(common, False) and not trial(common, warm=False)
            and all(not trial(set(common)-{x}) for x in common)
            and reference_trial([7, 3, 1], common+[721], same_sweat=True)['input_conflict'],
            '续服和禁令同指')


def _json_input(text):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            if key in result:
                raise ValueError('重复字段 ' + key)
            result[key] = value
        return result

    def invalid(value):
        raise ValueError('不支持非有限量 ' + value)

    return json.loads(text, object_pairs_hook=unique, parse_constant=invalid)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group()
    action.add_argument('--check', action='store_true', help='检查全表及撤项反例')
    action.add_argument('--candidate', action='store_true', help='输出一处可编辑的候选 JSON')
    action.add_argument('--review', metavar='PATH', help='审查候选 JSON 文件，- 读标准输入')
    action.add_argument('--reference', nargs=3, metavar=('水', '煮取', '每服'), help='吴氏桂枝汤煎服回指试验')
    parser.add_argument('--book', choices=['SH', 'JG', 'WB'])
    parser.add_argument('--line', type=int, help='制本所含题名、药列或方后行')
    parser.add_argument('--source', help='精确位置或分项号')
    parser.add_argument('--name', help='方名片段')
    parser.add_argument('--drug', help='药位原文或药名片段')
    parser.add_argument('--facts', help='同次决定的有号原子号 JSON 数组')
    parser.add_argument('--same-review', action='store_true', help='试将停续分支接到同一次复察')
    parser.add_argument('--same-sweat', action='store_true', help='试核同一服汗出和不汗的冲突')
    parser.add_argument('--warm', action='store_true', help='试将再服接到禁辛温的同一行动')
    parser.add_argument('--detail', action='store_true', help='列出全部命中的详细证据')
    args = parser.parse_args()
    selection = dict(book=args.book, line=args.line, source=args.source, name=args.name, drug=args.drug)
    if (args.same_review or args.same_sweat or args.warm) and not args.reference:
        parser.error('回指假设须与 --reference 同用')
    if args.facts is not None and not (args.review or args.reference):
        parser.error('给证须指定 --review 或 --reference')
    if (args.reference or args.check) and any(x is not None for x in selection.values()):
        parser.error('回指和全表检查不接受筛选条件')
    if args.line is not None and (not args.book or args.line <= 0):
        parser.error('行号须为正数并指定分书')
    if any(x == '' for x in selection.values()):
        parser.error('检索条件不可为空字符串')
    if args.check:
        result = check()
    else:
        try:
            facts = _json_input(args.facts) if args.facts is not None else []
            if args.reference:
                result = reference_trial(args.reference, facts, same_review=args.same_review,
                                         warm=args.warm, same_sweat=args.same_sweat)
            else:
                matches = list(search_versions(**selection))
                if args.review or args.candidate or args.line is not None:
                    if len(matches) != 1:
                        parser.error(f'命中 {len(matches)} 处，请用分书和行号定位一处')
                    hit, = matches
                    key = hit['book'], hit['line']
                    if args.review:
                        raw = sys.stdin.read() if args.review == '-' else Path(args.review).read_text(encoding='utf8')
                        result = review_version(*key, _json_input(raw), facts)
                    else:
                        result = get_version(*key)
                        if args.candidate:
                            result = result['candidate']
                elif args.detail:
                    result = [get_version(m['book'], m['line']) for m in matches]
                else:
                    result = matches
        except (OSError, ValueError, ZeroDivisionError) as ex:
            parser.error(str(ex))
    print(json.dumps(result, ensure_ascii=False, indent=2, allow_nan=False))


if __name__ == '__main__':
    main()
