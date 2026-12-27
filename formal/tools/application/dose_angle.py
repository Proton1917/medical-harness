"""按原书药位比较正有理量，另按 H2 的计量假设复算。"""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
import json
from math import atan2, degrees, sqrt
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT/'formal/tools'))
from application import external, versions, blend

FILE = ROOT/'solver/data/dose_angle.json'


def require(condition, message):
    if not condition:
        raise ValueError(message)


# 表内位置限 H2 已对读的七处制本，不作为全库别名。
SITES = dict(桂='桂枝', 芍='芍药', 姜='生姜', 枣='大枣', 草='甘草', 母='知母',
             膏='石膏', 米='粳米', 翘='连翘', 花='银花', 桔='苦桔梗', 荷='薄荷',
             竹='竹叶', 芥='芥穗', 豉='淡豆豉', 蒡='牛蒡子')
DISPLAY = dict(zip('桂枝 芍藥 生薑 炙甘草 甘草 生甘草 大棗 知母 石膏 生石膏 粳米 連翹 銀花 苦桔梗 薄荷 淡豆豉 牛蒡子'.split(),
                   '桂枝 芍药 生姜 炙甘草 甘草 生甘草 大枣 知母 石膏 生石膏 粳米 连翘 银花 苦桔梗 薄荷 淡豆豉 牛蒡子'.split()))
UNITS = dict(兩='两', 錢='钱', 分='分', 枚='枚', 個='个', 片='片', 合='合', 斤='斤')
EXTRA = {('A16', '清半夏'): (3, '钱'), ('A17', '乾薑'): (5, '分'),
         ('A17', '五味子'): (5, '分'), ('A17', '細辛'): (3, '分')}
PREP = {'大棗（二個，去核）': ['去核'], '薄荷七分': ['合包'],
        '生石膏（四兩，不可煅，用煅則傷人）': ['不可煅']}


def case_slot(case, token, pos):
    raw, _, match = token.partition(':')
    stem = re.split(r'[（一二三四五六七八九十用錢]', raw, 1)[0]
    # 复合药位只取本位量，保留辅料、合包和各量的原文。
    original = raw.split('，')[0]
    if '錢半' in original:
        terms = [dict(value='3/2', unit='钱')]
    elif (case, raw) in EXTRA:
        x, u = EXTRA[case, raw]
        terms = [dict(value=str(x),unit=u)]
    else:
        terms = []
        for m in external.AMOUNT.finditer(original):
            x, u = external.measure(m.group())
            terms.append(dict(value=str(x),unit=UNITS[u]))
    site = SITES[match.strip('?')] if match else None
    return dict(position=pos, raw=raw, material=DISPLAY.get(stem, stem) if match else raw,
                prep=PREP.get(raw, []), site=site, trial=match.startswith('?'),
                terms=terms)


def extract():
    rows = versions._rows()
    units = {}
    for row in rows.values():
        for s in row['slots']:
            for t in (s['quantity'] or {}).get('terms', []):
                if t['dimension'] != 'unconverted':
                    units[t['unit']] = t['dimension']
    templates = {}
    for code, (name, keys) in external.VERSIONS.items():
        v = rows[code[:2], int(code[2:])]
        require(v['name'] == name and len(v['slots']) == len(keys), code)
        templates[code] = dict(book=v['book'], line=v['line'], name=name,
                               materials=[s['material'] for s in v['slots']],
                               sites=[SITES[t] for t in keys])
    source = {(s['案号'], s['全书段']): s for s in external.read('source')}
    answers = external.indexed('answer')
    cases = {}
    for key, item in external.indexed('drugs').items():
        row = source[key, item['全书段']]
        name, = external.words(answers[key]['方名']) & external.ALL
        slots = [case_slot(key, raw, i+1) for i, raw in enumerate(item['药位'].split()) if raw != '.']
        require(all(s['raw'] in row['原段'] for s in slots), key)
        cases[key] = dict(name=name, book=row['书号'], chapter=row['篇题'], paragraph=row['全书段'],
                          detail=item['明细'], procedure=item['工序原词'], note=item['判读'], slots=slots)
    return dict(dimensions=units, independent=['mass'], scales=dict(h2=dict(dimension='mass', unit='钱',
                rates={UNITS[u]: str(q) for u, q in external.SCALE.items()})),
                templates=templates, cases=cases, complete='列', role='member')


@lru_cache(maxsize=1)
def config():
    return json.loads(FILE.read_text(encoding='utf-8'))


def raw_terms(q):
    if not isinstance(q, dict):
        return []
    if q.get('op') in ('sum', 'components'):
        return [dict(value=str(F(t['numerator'], t['denominator'])), unit=t['unit'], dimension=t['dimension'])
                for t in q['terms']]
    if q.get('op') == 'product':
        value = 1
        for f in q['factors']:
            value *= f
        return [dict(value=str(value), unit=q['unit'], dimension=q['dimension'])]
    return []


def source(selector):
    cfg = config()
    if type(selector) is int:
        selector = {'id': selector}
    if 'case' in selector:
        k = selector['case']
        row = cfg['cases'][k]
        return dict(case=k, **{a: b for a, b in row.items() if a != 'slots'}), row['slots']
    model = None
    if 'parts' in selector:
        out = blend.solve(selector)
        require(out['status'] == 'solved' and len(out['components']) == 1, '合方须有一个已定相对倍率的分量')
        model, = out['components']
        selector = dict(slots=model['slots'])
    template = {}
    if 'slots' in selector:
        info = dict(custom=True)
        if model:
            info['blend'] = model
        slots = selector['slots']
    else:
        if 'id' in selector:
            idx = selector['id']
            require(type(idx) is int and 0 <= idx < len(versions._rows()), '制本号')
            v = list(versions._rows().values())[idx]
        else:
            v = versions._rows()[selector['book'], selector['line']]
        info = {k: v[k] for k in ('id', 'name', 'book', 'line')}
        template = cfg['templates'].get(v['book']+str(v['line']), {})
        slots = v['slots']
    records = []
    for i, s in enumerate(slots):
        if 'item' in s:
            require(set(s)<={'item','unit','prep','amount','raw','refs','dimension'},'简式药位字段')
            if 'dimension' in s:
                require(cfg['dimensions'].get(s.get('unit'))==s['dimension'],'量纲不合')
            prep = [s['prep']] if s.get('prep') else []
            t = [dict(value=str(F(s['amount'])), unit=s['unit'])] if s.get('amount') is not None and s.get('unit') else []
            name = s['item']
        else:
            require(not set(s).intersection({'unit','amount','prep','dimension'}),'药位字段混用')
            prep = [p[1] if p[0] == 'preparation' else p for p in s.get('process', [])]
            name = s['material']
            t = raw_terms(s.get('quantity')) if s.get('role', cfg['role']) == cfg['role'] else []
        site = name
        if template:
            require(name == template['materials'][i], '原药位变化')
            site = template['sites'][i]
        records.append(dict(position=i+1, material=name, site=site, raw=s.get('raw'), prep=prep,
                            trial=False, terms=t))
    return info, records


def quantity(record, units):
    scale = config()['scales'].get(units, {})
    values = defaultdict(F)
    for term in record['terms']:
        u = term['unit']
        d = term.get('dimension') or config()['dimensions'].get(u)
        if not d:
            return None
        x = F(term['value'])
        require(x > 0, '原量须正')
        if scale.get('dimension') == d and u in scale['rates']:
            x *= F(scale['rates'][u])
            u = scale['unit']
        values[d, u] += x
    if len(values) != 1:
        return None
    (d, u), x = next(iter(values.items()))
    return d, u, x


def measure(key, pairs):
    d, a, b = key
    dot = sum(x*y for _, x, y in pairs)
    p = sum(x*x for _, x, _ in pairs)
    q = sum(y*y for _, _, y in pairs)
    det = p*q-dot*dot
    theta = round(degrees(atan2(sqrt(det), dot)), 9) if len(pairs) > 1 else None
    return dict(dimension=d, left_unit=a, right_unit=b,
                items=[dict(**item, left_amount=str(x), right_amount=str(y)) for item, x, y in pairs],
                dot=str(dot), left_norm2=str(p), right_norm2=str(q), determinant=str(det), degrees=theta)


def compare(left, right, alignment='strict', units='original', items=None):
    require(alignment in ('strict','position','wide'), '药位读法')
    require(units == 'original' or units in config()['scales'], '单位读法')
    info1, a = source(left)
    info2, b = source(right)
    groups, excluded = defaultdict(list), []
    names = defaultdict(lambda: [[], []])
    for side, row in enumerate((a, b)):
        for s in row:
            if not s['site']:
                excluded.append(dict(reason='outside', left=[s] if not side else [], right=[s] if side else []))
            else:
                k = s['material'] if alignment == 'strict' else s['site']
                names[k][side].append(s)
    if items is not None:
        require(isinstance(items,list) and len(items)>=2 and len(set(items))==len(items),'比较位置')
        names = dict(sorted(names.items(),key=lambda pair:items.index(pair[0]) if pair[0] in items else len(items)))
    for k, (xs, ys) in names.items():
        reason = None
        if items is not None and k not in items:
            reason = 'not_selected'
        elif not xs or not ys:
            reason = 'one_side'
        elif len(xs) != 1 or len(ys) != 1:
            reason = 'ambiguous'
        else:
            x, y = xs[0], ys[0]
            u, v = quantity(x, units), quantity(y, units)
            if alignment != 'wide' and (x['trial'] or y['trial']):
                reason = 'identity'
            elif alignment == 'strict' and x['prep'] != y['prep']:
                reason = 'process'
            elif u is None or v is None:
                reason = 'amount'
            elif u[0] != v[0] or u[1] != v[1] and u[0] not in config()['independent']:
                reason = 'dimension'
            else:
                item = dict(key=k,left=x,right=y,same_record=x['material']==y['material'] and x['prep']==y['prep'])
                groups[u[0],u[1],v[1]].append((item,u[2],v[2]))
        if reason:
            excluded.append(dict(reason=reason,left=xs,right=ys))
    blocks = [measure(key, entries) for key, entries in groups.items()]
    valid = sum(t['degrees'] is not None for t in blocks)
    full = not excluded and len(blocks)==1 and valid and all(
        src.get('detail', config()['complete'])==config()['complete'] for src in (info1,info2))
    report = dict(left=info1,right=info2,alignment=alignment,units=units,blocks=blocks,excluded=excluded,
                status='full' if full else 'partial' if valid else 'insufficient')

    if items is not None:
        complete=len(blocks)==1 and len(blocks[0]['items'])==len(items)
        report['selection']=dict(items=items,complete=complete,degrees=blocks[0]['degrees'] if complete else None)
        if not complete:
            report['status']='insufficient'
    return report


def query(req):
    if not req.get('audit'):
        return compare(**req)
    alignment, units = req.get('alignment','strict'), req.get('units','original')
    rows = []
    for k, case in config()['cases'].items():
        for ref, t in config()['templates'].items():
            if t['name'] != case['name']:
                continue
            r=compare({'case':k},dict(book=t['book'],line=t['line']),alignment,units)
            rows.append(dict(case=k,version=ref,status=r['status'],angles=[
                dict(keys=[m['key'] for m in b['items']],degrees=b['degrees'])
                for b in r['blocks'] if b['degrees'] is not None]))
    usable=[r for r in rows if r['angles']]
    return dict(alignment=alignment,units=units,pairs=len(rows),usable=len(usable),
                cases=len(config()['cases']),comparable=sorted({r['case'] for r in usable}),rows=rows)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--case')
    parser.add_argument('--write',action='store_true')
    parser.add_argument('--check',action='store_true')
    args=parser.parse_args()
    if args.write or args.check:
        cfg=extract()
        if args.write:
            FILE.write_text(json.dumps(cfg,ensure_ascii=False,indent=2)+'\n',encoding='utf8')
        require(cfg==config(),'药位输入差异')
        for units in ('original','h2'):
            scope=Counter()
            for i,row in enumerate(versions._rows().values()):
                r=compare(i,i,units=units)
                require(all(b['determinant']=='0' for b in r['blocks']), '自比非零')
                scope[row['book'],r['status']]+=1
            print(units,scope)
        require(compare(2,0,'position',items=['桂枝','芍药'])['selection']['degrees']==18.434948823, '两书桂芍')
        require(not compare(2,0,'position',items=['桂枝','芍药','生姜'])['selection']['complete'],'量纲')
        for m in ('strict','position','wide'):
            for u in ('original','h2'):
                report=query(dict(audit=True,alignment=m,units=u))
                print(m,u,report['pairs'],report['usable'],report['comparable'])
    else:
        print(json.dumps(query(json.loads(args.case) if args.case else json.load(sys.stdin)),ensure_ascii=False,indent=2))
