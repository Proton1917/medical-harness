"""《濒湖脉学》二十七题。核对来源位置、最小证据、合读和旧表反证。"""
from argparse import ArgumentParser
from collections import defaultdict
from csv import DictReader
from html import unescape
from itertools import product
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
WORK = ROOT / 'formal'
TABLE = WORK / 'semantics_unified' / 'pulse.tsv'
NAMES = '浮沉迟数滑涩虚实长短洪微紧缓芤弦革牢濡弱散细伏动促结代'
TITLES = '浮沉遲數滑澀虛實長短洪微緊緩芤弦革牢濡弱散細伏動促結代'
# 各题段长按中医笈成标点本的 Unicode 码点计，含诗题。顺序只至四言举要前。
LENGTHS = [
    [156,37,102,69,55], [153,37,58,129], [19,60,37,103,94], [92,37,68,106],
    [121,50,141], [123,37,74,111], [100,79,102], [55,37,63,153],
    [100,52,45], [135,53,55], [147,37,52,112], [49,107,110],
    [119,37,10,120], [206,37,9,133], [167,37,37,37], [182,37,43,149],
    [217,39,10], [116,39,117], [76,37,69,81], [101,37,9,137],
    [186,37,37,36], [76,37,10,111], [51,37,9,249], [176,37,80],
    [82,37,9,78], [100,37,9,77], [210,37,83,271],
]


def check(test, why):
    if not test:
        raise ValueError(why)


def source(html):
    page = unescape(re.sub(r'<(?!/?(?:h1|div)\b)[^>]*>', '', html))
    body = page.split('<h1 data-sec="h1">序</h1>')[1].split('<h1 data-sec="h1">四言舉要</h1>')[0]
    blocks = re.split('<h1 data-sec="h1">(.*?)</h1>', body, flags=re.S)
    book = [[title, *re.findall('<div data-sec="p">(.*?)</div>', text, flags=re.S)]
            for title, text in zip(blocks[1::2], blocks[2::2])]
    check([list(map(len, b[1:])) for b in book] == LENGTHS, '原站分段或字数已变')
    return book


def terms(expr):
    clauses = []
    for clause in expr.split('|'):
        parts = clause.split('&')
        check(all(re.fullmatch(r'[^=|&\s]+=[^=|&\s]+', t) for t in parts), expr)
        check(len(set(parts)) == len(parts), expr)
        clauses.append(frozenset(parts))
    return tuple(clauses)


def read(html):
    book = source(html) if html else None
    refs = {x.split('\t')[0] for x in (WORK / 'outline.tsv').read_text().splitlines()}
    with TABLE.open(encoding='utf-8') as f:
        rows = list(DictReader(f, delimiter='\t'))
    i = 0
    for b, sizes in enumerate(LENGTHS, 1):
        title = rows[i]['原题']
        check(title.startswith(TITLES[b-1] + '（'), title)
        if book:
            check(title == book[b-1][0], title)
        for p, length in enumerate([len(title), *sizes]):
            a, j = 0, 0
            while a < length:
                r = rows[i]
                j += 1
                i += 1
                key = f'BH{b:02}.{p}.{j}'
                check(all(r.values()) and r['键'] == key and r['原题'] == title, key)
                z = int(r['止'])
                check(int(r['起']) == a and a < z <= length, key)
                check(r['层次'] in ('述','引','驳','按','疑','转') and r['取型'] in ('形','辨','-'), key)
                check(r['旧项'] == '-' or set(r['旧项'].split(',')) <= refs, key)
                if book:
                    seg = book[b-1][p][a:z]
                    check(re.sub('^〔[^〕]+〕','',seg).startswith(r['短引']), (key,r['短引']))
                terms(r['条件'])
                terms(r['后件'])
                a = z
    check(i == len(rows) == 779, '分项数或边界变化')
    return rows


def patterns(rows):
    """原语义方向仍在 TSV。取型只输出候选，不反推原名实有。"""
    rules = defaultdict(lambda: defaultdict(list))
    for r in rows:
        if r['取型'] == '-':
            continue
        forward = r['取型'] == '辨'
        name, guard = ((r['后件'],r['条件']) if forward else (r['条件'],r['后件']))
        check(r['关系'] == ('名' if forward else '体') and r['层次'] in ('引','述','按'), r['键'])
        check(name.startswith('脉=') and name[2:] in NAMES and len(name) == 3, name)
        for g in terms(guard):
            check(not any(t.startswith(('脉=','兼=')) for t in g), (r['键'],g))
            rules[name[2:]][g].append(r['键'])
    check(set(rules) == set(NAMES), '并未覆盖二十七题')
    return rules


def minimal(book):
    return {q: {g for g in guards if not any(h < g for h in guards)}
            for q,guards in book.items()}


def hit(guards, x):
    return any(g <= x for g in guards)


def answers(book, x):
    return {q for q,guards in book.items() if hit(guards,x)}


def consequences(rows, book):
    """保留后件的整组选择及模态。对依赖一个脉名的分支消去中间候选。"""
    result = defaultdict(set)
    routes = defaultdict(list)
    for r in rows:
        if r['层次'] not in ('述','按','引') or r['关系'] not in ('主','预','多','必','定','宜','忌','禁','可','或'):
            continue
        for g in terms(r['条件']):
            keys = [s[2:] for s in g if s.startswith('脉=')]
            if len(keys) != 1 or keys[0] not in book:
                continue
            name = keys[0]
            b = (r['关系'], frozenset(terms(r['后件'])))
            extra = g - {'脉=' + name}
            routes[b].append((name,extra,r['键']))
            for h in book[name]:
                result[b].add(h | extra)
    return result, routes


def evaluate(rows, show, query):
    raw = patterns(rows)
    core = minimal(raw)
    all_cols = set()
    essential = set()
    for q in NAMES:
        for g in raw[q]:
            all_cols.update(g)
            check(hit(core[q],g), (q,g))
        for g in core[q]:
            essential.update(g)
            for a in g:
                check(not hit(raw[q],g-{a}), (q,g,a))
        if show == q:
            for g, ids in raw[q].items():
                print(q,'最小' if g in core[q] else '较详','&'.join(sorted(g)),*ids)
    full, routes = consequences(rows,raw)
    reduced, _ = consequences(rows,core)
    out = minimal(full)
    check(out == minimal(reduced), '先归并与先接下游结果不一致')
    for b in full:
        for g in full[b]:
            check(hit(out[b],g) and any(e <= g and hit(raw[q],g) for q,e,_ in routes[b]), b)
        for g in out[b]:
            check(all(not hit(full[b],g-{a}) for a in g), b)
    counts = (sum(len(ids) for v in raw.values() for ids in v.values()),
              sum(map(len,raw.values())),sum(map(len,core.values())),len(all_cols),len(essential))
    totals = (sum(map(len,routes.values())),sum(map(len,full.values())),sum(map(len,out.values())),len(out))
    check(counts == (135,107,82,125,106) and totals == (338,1285,1000,272), (counts, totals))
    check(len({key for v in routes.values() for _,_,key in v}) == 324, '后续分项变化')
    check([sum(len(g) for v in group.values() for g in v) for group in (core,out)]
          == [203,3378], '逐撤数变化')
    print('形条、不同证据、最小证据、原列、最少列',*counts)
    print('后续分支、合用前件、最小合用前件、不同回答',*totals)
    if query:
        for x in terms(query):
            found = answers(raw,x)
            check(found == answers(core,x),x)
            print('符合的候选', *sorted(found))
            for b in sorted(answers(out,x),key=str_key):
                print('后续条目',b[0],str_key(b)[1],
                      *(key for q,e,key in routes[b] if q in found and e <= x))


def str_key(b):
    return b[0], '|'.join(sorted('&'.join(sorted(g)) for g in b[1]))


def legacy():
    from global_closure import accepted
    from global_document import load
    from global_named import joined
    from global_solver_trials import _audit
    from global_witness import expand
    g = joined(load(ROOT / 'data' / 'medical-harness.json')['global'])
    p = g['program']
    active = list(accepted(p['laws'],'joint'))
    cols, select, saved = expand(g,'joint')
    check(len(cols) == 10134 and len(active) == 53382 and not saved['bad'], '旧表基准已变')
    _audit(p,active,dict(saved,inputs=select['inputs']))
    for j,n in enumerate('弦细芤迟'):
        key = 24421+j
        law = p['laws'][key]
        check(key in active and law[:2] == [[35001],35008+j], key)
        check(all(law[3][f'{s}@{j+5}'] & 4 for s in ('SH04.17','JG02B.30')),key)
        check(p['atoms'][35008+j] == ['actual','pulse','脉象','太阳中暍',n,None],key)
    check(p['atoms'][35001] == ['scope','太阳中暍'], '作用域')
    forced = [c for c,v in zip(cols, select['inputs']) if 35001 in v]
    check(forced == [10854] and set(range(35008,35012)) <= set(saved['model'][cols.index(10854)]), forced)
    # 细、芤是否给定，两条取径、同标移送、粗细互斥。穷举三列见证。
    failed = []
    for f,k,u,v,s,e in product((0,1),repeat=6):
        fits = any((not (f and u) or a) and (not (k and v) or b) and
                   (not (s and b) or c) and not (e and a and c)
                   for a,b,c in product((0,1),repeat=3))
        if not fits:
            failed.append((f,k,u,v,s,e))
    check(failed == [(1,)*6],failed)
    print('旧表生效律、规定列、太阳中暍列',len(active),len(cols),*forced,'六项开关唯一无解',failed[0])


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--source-stdin',action='store_true',help='从标准输入接收中医笈成原站 HTML，核对各段与短引')
    parser.add_argument('--target',help='按后件原子回查分项，如 病机=血虚')
    parser.add_argument('--legacy',action='store_true',help='重放现有有据联合见证')
    parser.add_argument('--key',help='分项或上级键')
    parser.add_argument('--local',help='五书原行键')
    parser.add_argument('--name',choices=list(NAMES),help='按候选反查形条')
    parser.add_argument('--given',help='观察合取，如 征=浮&径=细&感=软')
    args = parser.parse_args()
    text = sys.stdin.read() if args.source_stdin else None
    check(not args.source_stdin or text,'未收到原站页面')
    rows = read(text)
    print('原题、正文段、题与分项合计',len(LENGTHS),sum(map(len,LENGTHS)),len(rows),
          '已核原站' if text else '离线核对')
    if args.local or args.key or args.target:
        found = [r for r in rows if (not args.key or (r['键']+'.').startswith(args.key+'.'))
                 and (not args.local or args.local in r['旧项'].split(','))
                 and (not args.target or any(args.target in c for c in terms(r['后件'])))]
        check(found,'无匹配分项')
        for r in found:
            print(*r.values(),sep='\t')
    evaluate(rows,args.name,args.given)
    if args.legacy:
        legacy()


if __name__ == '__main__':
    main()
