"""五汁饮的原方、加法与跨方假说。保留主列和方后条件。"""
import argparse
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations, product
import json
from pathlib import Path
import sys

TOOLS = Path(__file__).resolve().parents[1]
if str(TOOLS) not in sys.path:
    sys.path.insert(0, str(TOOLS))

from application.materia import screening
from application.versions import slot_table
from global_ledger import require
from lookup import read_document, sources
from outline import BOOKS, ROOT
from unified_recipes import join

BASE = ('梨汁', '荸荠汁', '鲜苇根汁', '麦冬汁')
FIFTH = ('藕汁', '蔗浆')
GOALS = ('清表热', '泻阳明独胜热而保肺化源', '救阴血', '宣肺气', '行三焦开邪出路')
# 核对端按第五十一条的原句重读，两个顿号都作同加。
BUNDLES = (('竹叶', '连翘'), ('知母',), ('生地', '元参'), ('杏仁',), ('滑石',))
LEAF = '桑叶'
DOMAIN = BASE + FIFTH + sum(BUNDLES, ()) + (LEAF,)
HEAT = ('但热不寒', '微寒多热', '均不合')
YES_NO = ('是', '否')
OPEN = '未记'
COLD = ('和匀', '凉服')
WARM = ('和匀', '重汤炖', '温服')
ANCHORS = ('WB01G.7', 'WB01G.8', 'WB01G.9', 'WB01G.10',
           'WB01B.35', 'WB01B.36', 'WB01B.37', 'WB01B.6', 'WB01B.7', 'WB01B.8',
           'WB02J.47', 'SH06B.55', 'SH06B.64', 'BC181.10', 'BC305.4', 'BC181.4')


def subsets(xs):
    for n in range(len(xs) + 1):
        yield from combinations(xs, n)


@lru_cache(maxsize=1)
def evidence():
    doc = read_document()
    rows = sources(doc)
    corpus = {b: (ROOT/'corpus'/(BOOKS[b]+'.txt')).read_text(encoding='utf-8').splitlines()
              for b in ('WB', 'SH', 'JG', 'BC')}
    table = {}
    refs = set(ANCHORS)
    slots = slot_table(doc)
    require(len(slots) == len(doc['global']['recipes']), '目录长度')
    for r, row in zip(doc['global']['recipes'], slots):
        place, = r['occurrences']
        refs.update(place['locations'])
        table[place['locations'][1]] = row
    require(len(table) == 524 and sum(map(len, table.values())) == 2751, '制本分母')
    mentions = {k for k,p in rows.items() if '五汁飲' in p['text']}
    require({rows[k]['line'] for k in mentions} ==
            {i for i,line in enumerate(corpus['WB'], 1) if '五汁飲' in line}
            == {136, 140, 339, 341, 956, 957, 1119, 1121}, '五汁饮明称')
    for name in ('荸薺汁','鮮葦根汁','麥冬汁','藕汁','蔗漿'):
        require([(b,i) for b in ('WB','SH','JG') for i,t in enumerate(corpus[b],1)
                 if name in t] == [('WB',141)], ('三书原药名反查',name))
    edits = {i['id'] for p in rows.values() for i in p['items']
             if '五汁饮' in i['subject'] and i['relation'] in ('加药','去药','替代物')}
    require(edits == {'WB01B.36@6'} | {f'WB01G.10@{n}' for n in range(2,9)}, '加减范围')
    for k in refs | mentions:
        p = rows[k]
        require(corpus[k[:2]][p['line'] - 1] == p['text'], ('原文位置', k))
        for i in p['items']:
            require(p['text'][i['start']:i['end']] == i['quote'], i['id'])
    items = {i['id']: i for k in ANCHORS for i in rows[k]['items']}
    require([items[f'WB01G.7@{j}']['conditions'] for j in (2,4)] ==
            [[h, '舌干', '口渴'] for h in HEAT[:2]], '方证')
    require(all(items[f'WB01G.7@{j}']['object'] == '五汁饮' for j in (2,4)) and
            items['WB01G.9@1']['object'] == '前第十二条' and
            items['WB01G.10@1']['object'] == '甘寒救胃阴', '回指和治法')
    require(tuple(x['material'] for x in table['WB01B.36']) == BASE + FIFTH[:1] and
            all(x['quantity'] is None for x in table['WB01B.36']) and
            items['WB01B.36@6']['subject'] == '五汁饮中藕汁' and
            items['WB01B.36@6']['object'] == FIFTH[1], '原列与替代')
    require(items['WB01B.37@2']['exceptions'] == items['WB01B.37@3']['conditions']
            == ['不甚喜凉'] and rows['WB01B.37']['text'] ==
            '臨時斟酌多少，和勻涼服，不甚喜涼者，重湯燉溫服。', '服法')
    require(items['WB01B.8@21']['subject'] == LEAF and
            items['WB01B.8@21']['object'] == '走肺络宣肺气' and
            items['WB01B.7@2']['object'] == '一杯' and
            items['WB02J.47@6']['object'] == '清表热', '跨方参照')
    require(items['BC305.4@4']['quote'] == '有毒。' and items['BC305.4@4']['subject'] == '杏核仁'
            and items['BC181.10@13']['subject'] == '桑根白皮的叶' and
            items['BC181.4@12']['subject'] == '竹叶的根', '部位与制品')
    groups = defaultdict(list)
    for n in range(2,9):
        x = items[f'WB01G.10@{n}']
        cond, = x['conditions']
        require(cond.startswith('欲') and x['subject'] == '五汁饮', x)
        groups[cond[1:]].append((x['object'], x['id']))
    require(tuple(groups) == GOALS and tuple(tuple(m for m,_ in g)
            for g in groups.values()) == BUNDLES, '加法与目标')
    return table, items, dict(groups)


def generate(goals, cumulative=False, transfer=False):
    """从目标分别选取有据组，保留所有被当前读法许可的非空子集。"""
    groups = evidence()[2]
    choices = []
    for goal in goals:
        pool = [tuple(m for m,_ in groups[goal])]
        if transfer and goal == '宣肺气':
            pool.append((LEAF,))
        choices.append([s for s in subsets(pool) if s])
    for last, selected in product(FIFTH, product(*choices)):
        blocks = sum(selected, ())
        if cumulative or len(blocks) <= 1:
            yield BASE + (last,) + sum(blocks, ())


def recognize(members, cumulative, transfer):
    """只读最终药位反求覆盖。缺半组、重位和无依据的余项均拒绝。"""
    m = set(members)
    if len(m) != len(members) or not m <= set(DOMAIN) or not set(BASE) <= m:
        return None
    if len(m.intersection(FIFTH)) != 1 or (LEAF in m and not transfer):
        return None
    covered = set()
    for goal, group in zip(GOALS, BUNDLES):
        if m.intersection(group):
            if not m.issuperset(group):
                return None
            covered.add(goal)
    if not cumulative and len(covered) + int(LEAF in m) > 1:
        return None
    if LEAF in m:
        covered.add('宣肺气')
    return frozenset(covered)


def nearest(members, rows):
    """一次增或删计一。比较带角色的多重集，与方名、单位、开列次序无关。"""
    q = Counter((m,'member') for m in members)
    distances = defaultdict(list)
    for key, row in rows.items():
        ref = Counter((x['material'],x['role']) for x in row)
        distances[sum((q-ref).values()) + sum((ref-q).values())].append(key)
    d = min(distances)
    return d, sorted(distances[d])


def detail(members, aversion):
    table, items, groups = evidence()
    added = set(members[5:])
    refs = [f'WB01B.36@{i}' for i in range(1,6)]
    if members[4] == FIFTH[1]:
        refs.append('WB01B.36@6')
    roles = {g:[r for m,r in group if m in added] for g,group in groups.items()}
    if LEAF in added:
        roles['宣肺气'].append('WB01B.8@21')
    refs += [r for rs in roles.values() for r in rs]
    how = 'WB01B.37@3' if aversion else 'WB01B.37@2'
    refs.extend(['WB01B.37@1',how])
    caution = {}
    if '杏仁' in added:
        caution['BC305.4@4'] = '杏核仁明记有毒，杏仁与该条的基原及制品对应待定'
    if LEAF in added:
        caution['BC181.10@13'] = '桑根白皮另记叶的功效，主药毒性不转给叶'
    if '竹叶' in added:
        caution['BC181.4@12'] = '止渴见于根，不转给竹叶'
    refs.extend(caution)
    d, keys = nearest(members, table)
    familiar = [set()] + [set(g) for g in BUNDLES]
    distance = min(len(added ^ g) for g in familiar)
    return dict(药位=members, 第五位=members[4], 分类=(
        '跨方假说' if LEAF in added else '多支合用假说' if distance else
        '明文单支加法' if added else '原方含替位'),
        治法='甘寒救胃阴', 加法依据={k:v for k,v in roles.items() if v},
        方后次序=WARM if aversion else COLD, 复察='本段未载',
        量域={m:f'q{i}>0' for i,m in enumerate(members,1)},
        缺证=['绝对量、比例、服次、累计量和复察', '现代药物身份、相互作用及个体风险'] +
             (['加药制法与原服法能否相合'] if added else []) +
             (['桑叶跨方作用、同制同量及共用条件'] if LEAF in added else []),
        本草待核=caution, 甘草相反同列待核=screening(members),
        最近制本=dict(增删数=d, 药列键=keys),
        最近同一第五位的原方或单支=[dict(加组=sorted(g), 增=sorted(added-g), 删=sorted(g-added))
                             for g in familiar if len(added^g) == distance],
        原句={r:items[r]['quote'] for r in refs})


def solve(goals=(), heat=OPEN, dry=OPEN, thirst=OPEN, aversion=OPEN,
          cumulative=False, transfer=False, exclude=(), review=False):
    """未给条件留作所有补全，病例范围限于同一疟病诊次。"""
    require(set(goals) <= set(GOALS) and set(exclude) <= set(DOMAIN), '域外药位或目标')
    goals = tuple(g for g in GOALS if g in goals)
    require(heat in HEAT+(OPEN,) and all(x in YES_NO+(OPEN,) for x in (dry,thirst,aversion)),
            '诊次变量越界')
    table, items, _ = evidence()
    histories, paths, ids_by_path, lost = [], {}, {}, Counter()
    candidates = tuple(generate(goals, cumulative, transfer))
    for row in candidates:
        require(recognize(row,cumulative,transfer) == frozenset(goals), ('目标回代',row))
    for h,d,t,a in product(*(domain if v == OPEN else [v]
                            for v,domain in zip((heat,dry,thirst,aversion),(HEAT,YES_NO,YES_NO,YES_NO)))):
        facts = {h} | ({'舌干'} if d == '是' else set()) | ({'口渴'} if t == '是' else set())
        proof = [k for k in ('WB01G.7@2','WB01G.7@4') if facts.issuperset(items[k]['conditions'])]
        missing = [] if proof else [w for w,b in [('寒热支',h=='均不合'), ('舌干',d=='否'), ('口渴',t=='否')] if b]
        ids = []
        if proof:
            if not candidates:
                missing.append('单支不能同时覆盖所给目标')
            for row in candidates:
                rejected = set(row).intersection(exclude)
                if rejected:
                    lost[tuple(sorted(rejected))] += 1
                    continue
                if review:
                    missing.append('缺少明文服后复察')
                    continue
                key = (row,a)
                if key not in paths:
                    paths[key] = detail(row,a == '是')
                    ids_by_path[key] = len(paths)
                ids.append(ids_by_path[key])
            if candidates and not ids and not missing:
                missing.append('外给排除后无候选')
        histories.append(dict(寒热=h,舌干=d,口渴=t,不甚喜凉=a,方证=proof,方案号=ids,缺项=sorted(set(missing))))
    common = set.intersection(*(set(h['方案号']) for h in histories))
    return dict(范围='疟病同诊，第五十一条。',
                同词异方={'桑叶':items['WB01B.8@21']['quote'], '原方煮取':items['WB01B.7@2']['quote'],
                          '柴胡':items['WB02J.47@6']['quote'], '柴胡处理':'原主方和病因不同，未转入'},
                加法目标=goals, 累用=cumulative, 桑叶转用=transfer, 须明文复察=review,
                外给排除=sorted(exclude), 受排除的行次=[(k,v) for k,v in lost.items()],
                共同方案号=sorted(common), 可能方案号=list(ids_by_path.values()), 解释=histories,
                方案={i:p for i,p in enumerate(paths.values(),1)},
                依据={r:items[r]['quote'] for r in ('WB01G.7@2','WB01G.7@4','WB01G.7@5',
                       'WB01G.8@7','WB01G.9@1','WB01G.10@1')}, 反查制本数=len(table))


@lru_cache(maxsize=4)
def exhaustive(cumulative, transfer):
    """穷举十四个药名的每个子集，按最终列重读目标。"""
    found = defaultdict(set)
    for row in subsets(DOMAIN):
        goals = recognize(row, cumulative, transfer)
        if goals is not None:
            found[goals].add(frozenset(row))
    return found


def audit(out, goals=(), heat=OPEN, dry=OPEN, thirst=OPEN, aversion=OPEN,
          cumulative=False, transfer=False, exclude=(), review=False):
    table, items, _ = evidence()
    raw = exhaustive(cumulative, transfer).get(frozenset(goals), set())
    allowed = {r for r in raw if not r.intersection(exclude) and not review}
    seen, common = set(), set(out['方案'])
    worlds = {x for x in product(HEAT,YES_NO,YES_NO,YES_NO)
              if all(v == OPEN or v == y for v,y in zip((heat,dry,thirst,aversion),x))}
    for world in out['解释']:
        state = tuple(world[k] for k in ('寒热','舌干','口渴','不甚喜凉'))
        require(state in worlds, ('解释重复或越界',state))
        worlds.remove(state)
        h,d,t,a = state
        eligible = h in HEAT[:2] and d == t == '是'
        require(world['方证'] == ([{'但热不寒':'WB01G.7@2','微寒多热':'WB01G.7@4'}[h]]
                             if eligible else []), '方证回代')
        found = set()
        for idx in world['方案号']:
            row = out['方案'][idx]
            slots = tuple(row['药位'])
            members = frozenset(slots)
            require(slots[:4] == BASE and slots[4] in FIFTH and
                    len(members) == len(slots) and members not in found, '药位与重列')
            require(tuple(row['方后次序']) == (('和匀','重汤炖','温服') if a == '是' else
                                         ('和匀','凉服')) and row['复察'] == '本段未载', '制法服法')
            require(row['量域'] == {m:f'q{i}>0' for i,m in enumerate(slots,1)}, '未选位不可带量')
            require(row['治法'] == items['WB01G.10@1']['object'] and
                    set(row['加法依据']) == set(goals), '目标回代')
            for goal, refs in row['加法依据'].items():
                expected = [r for r,x in items.items() if r.startswith('WB01G.10@') and
                            x['conditions'] == ['欲'+goal] and x['object'] in members]
                if goal == '宣肺气' and LEAF in members:
                    expected.append('WB01B.8@21')
                require(refs == expected and all(row['原句'][r] == items[r]['quote'] for r in refs),
                        '目标来源')
            found.add(members)
            seen.add(idx)
        require(found == (allowed if eligible else set()) and bool(found) != bool(world['缺项']),
                ('覆盖或排除',state,found))
        common.intersection_update(world['方案号'])
    require(not worlds and seen == set(out['方案']) == set(out['可能方案号']) and
            common == set(out['共同方案号']), '解释或投影遗漏')
    # 另一算法按匹配位数算增删距离，不调用生成端的多重集差。
    for row in out['方案'].values():
        names = set(row['药位'])
        dist = {k:len(names) + len(v) - 2 * len(names.intersection(
                x['material'] for x in v if x['role'] == 'member')) for k,v in table.items()}
        best = min(dist.values())
        require(row['最近制本'] == dict(增删数=best, 药列键=sorted(k for k in dist if dist[k] == best)),
                '制本反查')


def counterexample():
    table, items, _ = evidence()
    triples = {k:tuple((x['material'],x['role']) for x in row)
               for k,row in table.items() if len(row)==3}
    rows = set(triples.values())
    fake = tuple((m,'member') for m in ('栀子','生姜','枳实'))
    windows = {}
    for n in (1,2):
        for subset in combinations(range(3),n):
            witnesses = [k for k,row in triples.items() if all(row[i] == fake[i] for i in subset)]
            require(witnesses, ('缺局部见证',subset))
            windows[''.join(str(i+1) for i in subset)] = witnesses
    require(fake not in rows and fake in join(rows,2) and
            all(Counter(fake) != Counter(row) for row in rows), '整列反例')
    require((len(rows),len(join(rows,2))) == (70,72), '三位投影')
    # 分开同条的入方呕与进一服后得吐。只有同服、同次复察的得吐触发停止。
    needs = items['SH06B.55@7']['conditions']
    require(needs == ['汗吐下后','虚烦不眠','呕'] and
            items['SH06B.64@9']['conditions'] == ['得吐'] and
            items['SH06B.64@9']['object'] == '停止', '时点和后件')
    steps = [items[f'SH06B.64@{i}']['quote'] for i in range(3,9)]
    require(''.join(steps) == '先煮梔子、生薑取二升半，內豉，煮取一升半，去滓，分二服，溫進一服。','先后')
    order = [(a,b) for a,b in zip(steps,steps[1:])]
    legal = [s for s in permutations(steps) if all(s.index(a)<s.index(b) for a,b in order)]
    require(legal == [tuple(steps)], '次序覆盖')
    def follow(same, first, vomit):
        return ['停止'] if same and first and vomit else []
    require(sum(bool(follow(*state)) for state in product((False,True), repeat=3)) == 1,
            '复察触发范围')
    return dict(三位制本数=len(triples), 互异药列=len(rows), 两两合回=len(join(rows,2)),
                错列=[x[0] for x in fake], 局部见证=windows, 先后=steps,
                方证=needs, 复察=[dict(同次=s, 已进一服=f, 得吐=v, 有据后件=follow(s,f,v))
                                for s,f,v in product((False,True), repeat=3)])


def check():
    table, _, _ = evidence()
    counter = counterexample()
    totals = {}
    for cumulative, transfer in product((False,True),repeat=2):
        found = exhaustive(cumulative,transfer)
        for goals in subsets(GOALS):
            candidates = list(generate(goals,cumulative,transfer))
            target = found.get(frozenset(goals),set())
            require({frozenset(r) for r in candidates} == target and len(candidates) == len(target),
                    ('穷举分歧',goals,cumulative,transfer))
            if candidates:
                require({frozenset(r) for r in generate(goals[::-1],cumulative,transfer)} == target,
                        '改变处理次序')
        totals[cumulative,transfer] = sum(map(len,found.values()))
    require(list(totals.values()) == [12,14,64,128], '四种读法')
    for rows in exhaustive(True,True).values():
        for row in rows:
            d, closest = nearest(row, table)
            require(closest == ['WB01B.36'] and d == len(row)-5+2*('蔗浆' in row),
                    ('最近制本',row))
    for q in [dict(), dict(goals=GOALS,cumulative=True,transfer=True),
              dict(goals=GOALS[:2]), dict(heat='均不合'),dict(review=True),
              dict(goals=['宣肺气'],exclude=['杏仁']),dict(dry='否'),dict(thirst='否'),
              dict(heat='微寒多热',dry='是',thirst='是',aversion='是')]:
        audit(solve(**q),**q)
    pair = ('宣肺气','清表热')
    require(all(not screening(r) for rows in exhaustive(True,True).values() for r in rows),
            '新增待核药对')
    require(not list(generate(pair)) and all(list(generate([x])) for x in pair)
            and len(list(generate(pair,True))) == 2, '单支限制及逐撤')
    # 原加组间不重位，逐个加入所有目标，药位集合与五组处理的先后无关。
    for perm in permutations(GOALS):
        require(set(next(generate(perm,True))) == set(BASE + FIFTH[:1] + sum(BUNDLES,())),
                '组间先后')
    result = solve(['宣肺气'],transfer=True,exclude=['杏仁'])
    audit(result,['宣肺气'],transfer=True,exclude=['杏仁'])
    require(len(result['方案'])==4 and not result['共同方案号'], '替换假说与服法未定')
    # 交换服法后必须被核对端拒绝。
    result['方案'][1]['方后次序'] = COLD[::-1]
    try:
        audit(result,['宣肺气'],transfer=True,exclude=['杏仁'])
    except (AssertionError, ValueError) as exc:
        require('制法服法' in str(exc), exc)
    else:
        raise AssertionError('未识别逆序')
    print('五汁饮 524 制本，2751 药位，14 项取舍，32 组目标。单支、单支含转用、累用、累用含转用',
          list(totals.values()), '三位药列及两两合回',counter['互异药列'],counter['两两合回'])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--check',action='store_true')
    p.add_argument('--counterexample',action='store_true',help='三位药列与得吐止后服')
    p.add_argument('--goal',choices=GOALS,action='append',default=[],dest='goals')
    p.add_argument('--heat',choices=HEAT+(OPEN,),default=OPEN)
    for k,t in [('dry','舌干'),('thirst','口渴'),('aversion','不甚喜凉')]:
        p.add_argument('--'+k,choices=YES_NO+(OPEN,),default=OPEN,help=t)
    p.add_argument('--exclude',choices=DOMAIN,action='append',default=[],help='外给排除，非原文禁忌')
    p.add_argument('--cumulative',action='store_true',help='试设各支可累用')
    p.add_argument('--transfer',action='store_true',help='试设桑叶宣肺气可转入')
    p.add_argument('--review',action='store_true',help='须有明文服后复察')
    args = vars(p.parse_args())
    if args.pop('check'):
        return check()
    if args.pop('counterexample'):
        out = counterexample()
    else:
        out = solve(**args)
        audit(out,**args)
    print(json.dumps(out,ensure_ascii=False,indent=2))


if __name__ == '__main__':
    main()
