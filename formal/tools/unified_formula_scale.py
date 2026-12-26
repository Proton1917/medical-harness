"""三书制本的同药目、同方名、量比和取液对照。只读现有对象与底本。"""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
import re

from global_ledger import require
from global_objects import properties
from lookup import label, read_document, sources
from outline import BOOKS, ROOT
from unified_recipes import catalogue

# 变量取本书的两、升等为各自基准。不作跨量纲除法。
EQUAL, NEVER, EMPTY = '恒同', '不合', '无二味可比'
SJ, JW, S4, J4, J16 = '伤斤=金斤', '金斤=温斤', '伤斤=4', '金斤=4', '金斤=16'
WULING = '伤两24铢且金两4分'
JALT = '金斤=16/3'
GATES = (SJ, JW, S4, J4, J16)


def load():
    doc = read_document()
    forms, _ = catalogue(doc)
    g, rows = doc['global'], sources(doc)
    rs = g['recipes']
    keys, posts, histories = [], [], []
    corpus = {code: (ROOT/'corpus'/(BOOKS[code]+'.txt')).read_text(encoding='utf-8').splitlines()
              for code in ('SH', 'JG', 'WB')}
    items = {x['id']: x for row in rows.values() for x in row['items']}
    for i, (name, slots) in enumerate(forms):
        r = rs[i]
        place, = r['occurrences']
        keys.append(place['locations'][0])
        for key in place['locations']:
            row = rows[key]
            require(row['text'] == corpus[key[:2]][row['line']-1], ('底本差异', key))
        # 后文扫描另与三书所有行重查，避免漏掉药列以外的同句式。
        posts.append(place['locations'][2:])
        require(name == r['name'] and len(slots) == len({d for d, _, _ in slots}), ('药位重复', i))
        details = {}
        ingredients = g["objects"]["index"]["recipes"][i]
        require(len(ingredients)==len(slots), ("药位数", i))
        for (d, _, actions), refs in zip(slots, ingredients):
            ordered = tuple((g['citations'][k]['role'], items[k]['object'])
                            for k in sorted(refs, key=r['clauses'].index)
                            if g['citations'][k]['role'] in ('preparation','size','selection','step','harvest'))
            require(tuple(sorted(ordered)) == actions, ('处理来源', i, d))
            details[d] = ordered
        histories.append(details)
    for k, row in rows.items():
        if k[:2] in corpus:
            require(row['text'] == corpus[k[:2]][row['line']-1], ('原文行', k))
    original = properties(g, 'original')
    return forms, keys, rows, posts, histories, original


def pair_groups(keys):
    groups = defaultdict(list)
    for i, key in enumerate(keys):
        groups[key].append(i)
    repeated = [g for g in groups.values() if len(g) > 1]
    return repeated, {p for g in repeated for p in combinations(g, 2)}


def operand(book, q, aliases):
    """正系数多项式。空名称为常数，未知换算因子按书和单位命名。"""
    if not q:
        return None
    if q == (('proportion', 'equal_parts'),):
        return '等分', {'': F(1)}
    (kind, data), = q
    if data[0] != 'terms':
        require(dict(data) == {'comparison': 'same_size_as', 'reference': '鸡子'}, ('另须裁读', q))
        return None
    require(kind == 'quantity', q)
    poly, dims = defaultdict(F), set()
    for term in map(dict, data[1]):
        dim, unit = term['dimension'], term['unit']
        c = F(term['numerator'], term['denominator'])
        require(c > 0, q)
        if dim == 'count':
            # 个、枚仅在开启这项试读后相接。片不换枚，也不按质量读。
            dims.add('枚或个' if aliases and unit in ('枚', '个') else unit)
            poly[''] += c
        elif dim in ('mass', 'unconverted', 'capacity', 'length'):
            if dim == 'unconverted':
                require(unit == '分' and book in ('SH', 'JG'), q)
                dim = 'mass'  # 试读为本书一未定正单位，纯分的比例中自动约去。
            dims.add(dim)
            if book == 'WB' and unit == '钱':
                unit, c = '两', c / 10
            poly['' if unit in ('两','升','尺') else book+unit] += c
        else:
            raise ValueError(('未覆盖量纲', dim))
    dim, = dims
    return dim, dict(poly)


def minor(a, b, c, d):
    """ad−bc 的逐项系数。合并同次项，不能把同一单位在两个药位上分开取值。"""
    out = defaultdict(F)
    for sign, l, r in [(1,a,d), (-1,b,c)]:
        for u, x in l.items():
            for v, y in r.items():
                out[tuple(sorted(t for t in [u,v] if t))] += sign*x*y
    return {k: v for k, v in out.items() if v}


def normalized(p):
    key = min(p)
    return {k: v / p[key] for k, v in p.items()}


def linear_gate(p):
    """去掉非零常数倍后比对。新读法产生新多项式时须再次求解。"""
    rules = {SJ: {('SH斤',):1, ('JG斤',):-1}, JW: {('JG斤',):1, ('WB斤',):-1},
             S4: {('SH斤',):1, ():-4}, J4: {('JG斤',):1, ():-4}, J16: {('JG斤',):1, ():-16},
             JALT: {('JG斤',):3, ():-16}}
    for tag, rule in rules.items():
        if normalized(p) == normalized({k:F(v) for k,v in rule.items()}):
            return tag
    raise ValueError(('量比约束需另证', p))


def check_wuling(index, a):
    expected = {
        32: [{'SH铢':18}, {'':1, 'SH铢':6}, {'':F(1,2)}],
        232: [{'JG分':3}, {'':1, 'JG分':1}, {'JG分':2}],
        404: [{'':1}, {'':F(8,5)}, {'':F(1,2)}]}
    require([a[n][1] for n in ('猪苓','泽泻','桂枝')] == expected[index] and
            a['猪苓'] == a['茯苓'] and
            a['猪苓'] == a['赤术' if index == 404 else '白术'], ('五苓散', index))


def compare(pair, sides):
    i, j = pair
    a, b = sides
    blocks, gaps = defaultdict(list), []
    for d in sorted(a.keys() & b.keys()):
        if not a[d] or not b[d] or a[d][0] != b[d][0]:
            gaps.append(d)
        else:
            blocks[a[d][0]].append(d)
    equations = {}
    for block in blocks.values():
        for d, e in combinations(block, 2):
            equations[d,e] = minor(a[d][1], a[e][1], b[d][1], b[e][1])
    if not equations:
        return EMPTY, gaps, equations
    if {i,j} <= {32,232,404}:
        check_wuling(i, a)
        check_wuling(j, b)
        # FormulaScale.song_jin_iff、calibrated，分别经两种退化检验。
        return (WULING if j == 232 else NEVER), gaps, equations
    if not any(equations.values()):
        return EQUAL, gaps, equations
    if any(p and len({c > 0 for c in p.values()}) == 1 for p in equations.values()):
        return NEVER, gaps, equations
    gate, = {linear_gate(p) for p in equations.values() if p}
    return gate, gaps, equations


def assignments(book, units):
    """输入为本书一斤折两数。只验证参数位置，不由通过数选择史实。"""
    s,j,w = units
    return {'SH': s,'JG': j,'WB': w}[book]


def accepted(units):
    s, j, w = units
    return frozenset(g for g,h in zip(GATES, (s==j, j==w, s==4, j==4, j==16)) if h)


def maxima(entries, alternate=False):
    # 只问与4、16和相互之间的相等性。三个额外值足以实现其余所有划分。
    values = (4,16,1,2,3) + ((F(16,3),) if alternate else ())
    def select(u):
        return accepted(u) | ({JALT} if alternate and u[1] == F(16,3) else set())
    masks = {select(u) for u in product(values, repeat=3)}
    patterns = {frozenset(p for p,h in entries.items() if h in m) for m in masks}
    maximal = {m for m in patterns if not any(m < n for n in patterns)}
    choices = [(4,4,4),(16,16,16),(4,16,16)]
    if alternate:
        choices.extend([(F(16,3),)*3,(4,F(16,3),F(16,3))])
    expected = {frozenset(p for p,h in entries.items() if h in select(u)) for u in choices}
    require(maximal == expected and len(maximal) == len(choices), ('极大组', maximal))
    print('斤两条件的取值模式', len(masks), '可增比较数的极大组', sorted(map(len,maximal), reverse=True))
    return maximal


def sample(i, j, sides, units=(16,16,16), x=24, y=4):
    """独立按各位换算值相除，在每个非空量纲下直接比较。未参与判别的自由量任取正数。"""
    rates = {book+'斤':F(assignments(book, units)) for book in ('SH','JG','WB')}
    rates.update({'':F(1),'SH铢':F(1,x),'JG分':F(1,y),'SH分':F(1,y),
                  'JG合':F(1,10),'SH合':F(1,10),'WB合':F(1,10),'WB分':F(1,100)})
    def value(poly):
        return sum(c*rates[v] for v,c in poly.items())
    a,b = sides
    groups = defaultdict(lambda: defaultdict(list))
    for d in sorted(a.keys() & b.keys()):
        if a[d] and b[d] and a[d][0] == b[d][0]:
            groups[a[d][0]][value(b[d][1])/value(a[d][1])].append(d)
    return groups


def components(pairs, n):
    """显式复核等价类。在无不同制本通过时只保留自身。"""
    groups = [set([i]) for i in range(n)]
    for i,j in pairs:
        group = groups[i] | groups[j]
        for k in group:
            groups[k] = group
    parts = {tuple(sorted(g)) for g in groups}
    require({p for g in parts for p in combinations(g, 2)} == pairs, '不可传递')
    return Counter(map(len,parts))


def absolute(pairs, side, keys, ratios):
    """在共同量比可达组上读绝对量，限定斤两数同值、两书每升十合。
    五苓散定出金匮的分对两之比。伤寒纯分的绝对量仍留自由。"""
    kinds = Counter()
    for i,j in sorted(pairs):
        books = keys[i][:2]+keys[j][:2]
        needs = set()
        for d,(dim,poly) in side[i].items():
            require(side[j][d][0] == dim and set(ratios[i,j][dim]) == {F(1)}, ('名数',i,j,d))
            if books[:2] == books[2:]:
                continue
            if dim == 'mass':
                if set(poly)=={'SH分'}:
                    require(set(side[j][d][1])=={'JG分'},('分对读',i,j))
                    needs.add('分')
                else:
                    needs.add(books)
            elif dim == 'capacity':
                require(books=='SHJG', ('容量来源',i,j))
                needs.add('升')
            else:
                require(dim=='枚或个', ('计数对象',i,j,d))
        kinds[tuple(sorted(needs))] += 1
    require(kinds == {():13,('SHJG',):19,('SHJG','升'):7,('升',):1,
                      ('SHWB',):3,('JGWB',):3,('分',):2}, ('绝对量分组',kinds))
    # 三把质量尺最多有三种不同值。容量、纯分量的相等可分别实现。
    answers = set()
    for s,j,w in product((1,2,3),repeat=3):
        for liq,part in product((False,True),repeat=2):
            tests = {'SHJG':s==j,'SHWB':s==w,'JGWB':j==w,'升':liq,'分':part}
            answers.add(sum(n for ks,n in kinds.items() if all(tests[k] for k in ks)))
    print('绝对量的附加条件',dict(kinds),'可达总数',sorted(answers))


def analyze(forms, keys, rows, posts, histories, original, args):
    n = len(forms)
    mg, members = pair_groups(tuple(sorted(d for d,_,_ in slots)) for _,slots in forms)
    ng, names = pair_groups(name for name,_ in forms)
    # 第二种遍历直接比较全体无序对，核实没有漏对或成分重数合并。
    bags = [Counter(d for d,_,_ in slots) for _,slots in forms]
    require(members == {(i,j) for i,j in combinations(range(n),2) if bags[i]==bags[j]}
            and names == {(i,j) for i,j in combinations(range(n),2) if forms[i][0]==forms[j][0]}, '分组')
    require((n,len(mg),len(members),len(ng),len(names),len(members&names)) == (524,54,108,60,99,57), '分母')
    print('同药目组、对，同名组、对，交集对', len(mg),len(members),len(ng),len(names),len(members&names))
    print('同药目各组大小、参与制本', dict(sorted(Counter(map(len,mg)).items())),sum(map(len,mg)))
    print('同药目书对', dict(Counter(tuple(sorted([keys[i][:2],keys[j][:2]])) for i,j in sorted(members))))
    allpairs = sorted(members|names)
    used = sorted({i for p in allpairs for i in p})
    for aliases in (False,True):
        side = {}
        for i in used:
            side[i] = {d:operand(keys[i][:2],q,aliases) for (d,role),q,_ in forms[i][1] if role=='member'}
            require(len(side[i]) == len(forms[i][1]), ('非主药位',i))
        result = {p:compare(p, [side[k] for k in p]) for p in allpairs}
        definite, optimum = set(), set()
        summary = Counter()
        for p,(tag,gaps,eqs) in result.items():
            i,j = p
            whole = p in members and not gaps
            good = tag in (EQUAL,EMPTY)
            summary['全列' if whole else '同药目有缺' if p in members else '同名异药目', tag] += 1
            if whole and good:
                definite.add(p)
            for units,x,y in [((16,16,16),24,4),((4,4,4),6,7),((4,16,16),24,5),((7,4,11),26,4)]:
                actual = sample(i,j,(side[i],side[j]),units,x,y)
                expected = good or tag in accepted(units) or (tag==WULING and (x,y)==(24,4))
                require(all(len(v)==1 for v in actual.values()) == expected, ('直接验量',p,units,x,y))
            if whole and (good or tag in accepted((16,16,16)) or tag==WULING):
                optimum.add(p)
        print('同药个枚对读' if aliases else '原计数词')
        for group in ('全列','同药目有缺','同名异药目'):
            print(group, {t:v for (k,t),v in summary.items() if k==group})
        for desc,s in [('任意参数',definite),('可同时达到',optimum)]:
            print(desc,len(s),'同名',len(s&names),'类大小',dict(sorted(components(s,n).items())))
        if not aliases:
            strict = result
            continue
        require((len(definite),len(optimum))==(45,50), '量比可达数')
        print('可比性或整组判定改变', [p for p in allpairs if result[p][:2]!=strict[p][:2]])
        tags = {p:r[0] for p,r in result.items()}
        maxima(tags)
        alt = {**side[231], '茯苓': ('mass',{'':F(4)})}
        require('一法四兩' in rows['JG12B.39']['text'] and tags[231,428]==J4, '小半夏加茯苓汤')
        tags[231,428] = compare((231,428),(alt,side[428]))[0]
        require(tags[231,428]==JALT, '小半夏加茯苓汤另一读法')
        maxima(tags, alternate=True)
        nominal = Counter((p in names, '全列同比' if p in optimum else
                           '比例不同' if result[p][0] in (NEVER,S4,J4) else '其余有缺')
                          for p in members)
        require(nominal == {(True,'全列同比'):36,(True,'比例不同'):13,(True,'其余有缺'):8,
                            (False,'全列同比'):14,(False,'比例不同'):31,(False,'其余有缺'):6},
                '同名和异名制本')
        print('按十六两等试算的同名对与异名对', dict(sorted(nominal.items())))
        # 分别检验同药位处理（依分项先后）、开列次序与所附后文整段的字面同一。
        sequence = [tuple(d for d,_,_ in slots) for _,slots in forms]
        after = [tuple(rows[k]['text'] for k in pp) for pp in posts]
        proc = {(i,j) for i,j in optimum if histories[i]==histories[j]}
        ordered = {(i,j) for i,j in optimum if sequence[i]==sequence[j]}
        post = {(i,j) for i,j in optimum if after[i]==after[j]}
        print('量比通过且药位处理同、开列序同、两项同、方后逐字同、三项同',
              len(proc),len(ordered),len(proc&ordered),len(post),sorted(proc&ordered&post))
        ratios = {p:sample(*p,[side[i] for i in p]) for p in allpairs}
        proportion = {p for p in optimum if '等分' in ratios[p]}
        scaled = {p for p in optimum if any(k!=1 for block in ratios[p].values() for k in block)}
        require((len(proc),len(ordered),len(proc & ordered),len(post),proc & ordered & post)
                ==(17,24,11,5,{(61,119)}),'制法、开列与后文对照')
        require(proportion=={(59,222)} and scaled=={(72,131)}, ('等份或异倍',proportion,scaled))
        absolute(optimum-proportion-scaled,side,keys,ratios)
        # 一方三两另读，且仅用在本条。四逆汤强人支同样只改变本药位的数字。
        alt = {**side[69], '生姜': ('mass',{'':F(3)})}
        require('生薑（一兩半，一方三兩，切）' in rows['SH07C.9']['text']
                and result[69,267][0]==NEVER and compare((69,267),(alt,side[267]))[0]==EQUAL,
                '黄芩加半夏生姜汤的生姜异量')
        require('乾薑（三兩，強人可四兩）' in rows['SH11B.58']['text'], '通脉强人')
        for i in (15,269):
            require('大附子一枚' in rows[posts[i][0]]['text'] and
                    '乾薑三兩' in rows[posts[i][0]]['text'], ('四逆汤强人',i))
            changed = {**side[i], '干姜': ('mass',{'':F(3)})}
            require(compare((i,100),(changed,side[100]))[0]==EQUAL
                    and result[tuple(sorted((i,100)))][0]==NEVER, '两种干姜量')
        # 原读大青龙汤桂枝三两，采用读法二两。两处皆有计数差，石膏均未写定量。
        changed = {}
        for i in used:
            for pos, ((d,_),q,_) in enumerate(forms[i][1],1):
                for tag,z in q:
                    vals = original.get(('recipe',i,pos,(tag,)),{})
                    if z not in vals:
                        old, = vals
                        changed[i,d] = operand(keys[i][:2],((tag,old),),aliases)
        require(changed == {(223,'桂枝'):('mass',{'':F(3)})}, ('采用读法变化',changed))
        before = dict(side[223], 桂枝=changed[223,'桂枝'])
        require(compare((20,223),(side[20],before))[0] == NEVER == result[20,223][0], '大青龙汤')
        if args.pairs:
            print('甲与乙\t药目\t名\t共同药目上全部可比项\t量纲不同或缺量\t等式数\t药位处理同\t开列次序同\t后文逐字同')
            for (i,j),(tag,gaps,eqs) in result.items():
                def loc(k):
                    row = rows[keys[k]]
                    return f'{k} {keys[k]} {label(row)} 行{row["line"]} {forms[k][0]}'
                print(loc(i)+' / '+loc(j), int((i,j) in members),int((i,j) in names),
                      tag, ','.join(gaps) or '—',len(eqs),int(histories[i]==histories[j]),
                      int(sequence[i]==sequence[j]),int(after[i]==after[j]),sep='\t')
        if args.classes:
            for (i,j),blocks in ratios.items():
                print(i,j,forms[i][0],forms[j][0],
                      ' | '.join(dim+' '+', '.join(str(c)+'×'+'、'.join(ds)
                                 for c,ds in block.items()) for dim,block in blocks.items()))
        return optimum


# 只取核过的量词。杯和碗各在本方内相除，不能折成升。
NUM = r'[一二三四五六七八九兩半]'
VOL = NUM + r'(?:斗(?:二升)?|升(?:半|[一二三四五六七八九]合)?|合|杯|碗)'
WATER, TAKE = re.compile('水('+VOL+')'), re.compile('取('+VOL+')')
DAILY = re.compile('服('+VOL+')[，、。]?日([三再二四兩])服')


def num(char):
    if char=='半':
        return F(1,2)
    if char in '兩再':
        return F(2)
    return F('〇一二三四五六七八九'.index(char))


def vol(word):
    require(re.fullmatch(VOL,word) is not None, ('未知液量',word))
    if word[1] in '杯碗':
        return word[1], num(word[0])
    factor = {'斗':100,'升':10,'合':1}
    return '合', (num(word[0])*factor[word[1]]
                  + (vol(word[2:])[1] if len(word)==4 else 5 if word.endswith('半') else 0))


def water_tests(pairs, forms, rows, posts, show):
    chart = {}
    for i in sorted({k for p in pairs for k in p}):
        text = ' '.join(rows[k]['text'] for k in posts[i])
        water, take = WATER.findall(text), TAKE.findall(text)
        if not water or not take:
            continue
        require(len(water)==1 or (i in (27,192) and water==['一斗','二斗']), ('用水所指', i))
        require(len(take)==1 or take in (['六升','三升'],['五升','二升']), ('末次明取', i))
        u,a = vol(water[0])
        v,b = vol(take[-1])
        require(u==v, ('同方异量纲',i))
        chart[i] = water[0],take[-1],b/a
    change = []
    observed = 0
    for i,j in sorted(pairs):
        if i in chart and j in chart:
            observed += 1
            if chart[i][2] != chart[j][2]:
                change.append((i,j))
            if show:
                print(i,j,forms[i][0],forms[j][0],*(f'{x}→{y} {z}' for x,y,z in (chart[i],chart[j])))
    require((chart[72][:2],chart[131][:2]) == (('六升','兩升'),('三升','一升')), '去桂加白术两方')
    for i,expected in [(72,[6,8,6,4,24,12,4]),(131,[3,4,3,2,12,6,2])]:
        values = {d:dict(q[0][1][1][0]) for (d,_),q,_ in forms[i][1]}
        vec = [2*F(values[d]['numerator'], values[d]['denominator'])
               for d in ('附子','白术','生姜','甘草','大枣')]
        vec += [vol(word)[1]/5 for word in chart[i][:2]]
        require(vec == expected and '分溫三服' in rows[posts[i][0]]['text'], ('量列',i,vec))
    # 十枣汤的取液原读、校读在原分项中均可回指。
    old_new = [(x['mode'],x['object']) for x in rows['JG12B.5']['items'] if x['relation']=='初取']
    require(old_new==[('陈述','八合'),('异文','六合')] and chart[222][1]=='六合'
            and vol('八合')[1]/vol(chart[222][0])[1] == chart[59][2], '十枣汤取液')
    require(observed==42 and change==[(56,214),(59,222),(80,253),(81,265),(118,214),
                                      (134,366),(263,492)], '取液比较')
    print('有首用水、末取两数的对数',observed,'底本取液比有别',change,'十枣汤改读后减少一对')


def daily(forms, rows, posts, show):
    matches = [(i,k,m) for i,group in enumerate(posts) for k in group
               for m in DAILY.finditer(rows[k]['text'])]
    expected = Counter((k,m.start()) for k,row in rows.items() if k[:2] in ('SH','JG','WB')
                       for m in DAILY.finditer(row['text']))
    require(Counter((k,m.start()) for _,k,m in matches)==expected, '有方文以外同句式，须重核分母')
    counts, short = Counter(), []
    for i,k,m in matches:
        text = rows[k]['text']
        before = list(TAKE.finditer(text[:m.start()]))
        if not before:
            counts['未明取液','未知'] += 1
            if show:
                print(i,k,forms[i][0],m[0],'未明取液')
            continue
        last = before[-1]
        again = text[last.end():m.start()]
        # 取液后再煎或加药，最后一次明记的量只能作中间量。
        if '再煎' in again:
            phase = '后再煎'
        elif '內' in again:
            phase = '后加药'
        else:
            phase = '直读'
            require(re.fullmatch(r'[，、。]?(?:去滓[，。])?[溫每]?',again), ('取服之间', k, again))
        unit, have = vol(last[1])
        other, each = vol(m[1])
        require(unit==other, ('取服单位', k))
        n = int(num(m[2]))
        rest = have - each*n
        mark = '不足' if rest<0 else '有余' if rest>0 else '恰尽'
        counts[phase,mark] += 1
        if rest<0:
            short.append((i,k,phase))
        if show:
            print(i,k,label(rows[k]),forms[i][0],text[last.start():m.end()],phase,'差',str(rest)+unit)
    require(len(matches)==66 and counts=={
        ('直读','恰尽'):33, ('直读','有余'):15, ('直读','不足'):3,
        ('后加药','恰尽'):4, ('后加药','有余'):2, ('后加药','不足'):3,
        ('后再煎','有余'):2, ('未明取液','未知'):4}, '日服对账')
    print('定量日服句式',len(matches),dict(sorted(counts.items())),'按末次明量少一合',short)
    require({i for i,_,_ in short}=={78,81,89,157,165,244}, '日量缺口')
    require(all('取二升' in rows[k]['text'] and '服七合，日三服' in rows[k]['text'] for _,k,_ in short),
            '六处取服原句')
    require('取一升，溫服五合，日再服' in rows['JG18.22']['text'], '排脓汤计量条件')


def adjustments(rows):
    """查同一汤法的加减顺序，不合并两书原有模态。只在这两行逐项对齐。"""
    sh,wb = rows['SH13.13']['items'][18:29],rows['WB02G.6']['items'][1:12]
    require(len(sh)==len(wb)==11, '理中两方分项')
    require({x['mode'] for x in sh}=={'陈述'} and {x['mode'] for x in wb}=={'宜'},'原语气')
    def reduced(xs):
        out=[]
        for it in xs:
            cond, = it['conditions']
            if cond=='腹痛':
                require('腹中痛者' in it['quote'], it['id'])
                cond='腹中痛'
            if cond=='渴欲得水':
                cond='渴欲饮水'
            rel={'复用':'恢复','增至':'增量'}.get(it['relation'],it['relation'])
            obj=it['object'].replace('足前','共')
            out.append((cond,rel,obj))
        return out
    text = [('脐上筑','去药','术'),('脐上筑','加药','桂四两'),
            ('吐多','去药','术'),('吐多','加药','生姜三两'),('下多','恢复','术'),
            ('悸','加药','茯苓二两'),('渴欲饮水','增量','术共四两半'),
            ('腹中痛','增量','人参共四两半'),('寒','增量','干姜共四两半'),
            ('腹满','去药','术'),('腹满','加药','附子一枚')]
    require(reduced(sh)==reduced(wb)==text, '两段加减')
    # 术的数值以半两为一格。其余六个独立条件分别改动不同药位，
    # 可以直接从终量读回，故只把这六个条件的开关和术的终量组合。
    def final(a,b,c,e,h):
        return 0 if h else 9 if e else 6 if c else 0 if a or b else 6
    targets = Counter()
    stable, weak, paired = 0,0,0
    for a,b,c,d,e,f,g,h in product((False,True), repeat=8):
        actions = [v for on,v in [(a,0),(b,0),(c,6),(e,9),(h,0)] if on]
        outcomes = {order[-1] if order else 6 for order in permutations(actions)}
        exact = {n for n in (0,6,9) if all(n==z for z in actions)}
        flexible = {n for n in (0,6,9) if (not (a or b or h) or n==0) and
                    (not c or n>0) and (not e or n==9)}
        require(bool(exact) == (len(outcomes)==1), '恢复原量的合用与顺序')
        stable += bool(exact)
        weak += bool(flexible)
        n = final(a,b,c,e,h)
        require(n==(actions[-1] if actions else 6), '行文次序')
        targets[(a,b,d,f,g,h,n)] += 1
        for other in (False,True):
            same = n == final(a,b,c,other,h)
            require(same == (h or e==other), '口渴读法')
            paired += same
    require((stable,weak,len(targets),paired)==(80,88,120,384),'八条件结果')
    print('理中加减 256 组，顺序无关、弱读相容、列序终量种数、终量原像数分布、512 组未合渴义同答',
          stable,weak,len(targets),dict(sorted(Counter(targets.values()).items())),paired)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--pairs', action='store_true', help='同药目或同名的每一对及所据篇条')
    parser.add_argument('--classes', action='store_true', help='指定试算下各量纲同倍率的最大药位组')
    parser.add_argument('--water', action='store_true', help='首用水与末取液原数、比值')
    parser.add_argument('--daily', action='store_true', help='取液与日服次数的原句、时序及算术差')
    args = parser.parse_args()
    forms, keys, rows, posts, history, original = load()
    require('桂枝（五錢）' in rows['WB02F.16']['text'] and
            '桂枝一兩半，足前成二兩' in rows['WB02G.17']['text'], '吴氏钱两换算')
    chosen = analyze(forms, keys, rows, posts, history, original, args)
    water_tests(chosen, forms, rows, posts, args.water)
    daily(forms, rows, posts, args.daily)
    adjustments(rows)


if __name__=='__main__':
    main()
