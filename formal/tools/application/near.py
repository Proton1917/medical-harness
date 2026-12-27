"""按原表的零抑制决策图重建补证族，核对近方结果。"""
import argparse
from collections import defaultdict
import csv
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from application.library import Library, OBS
from application.support import ATLAS, minimal, symbolic
from global_ledger import require
from global_program import norm
from unified_case import unique


def ranked(xs):
    return sorted(minimal(xs), key=lambda x: (len(x), sorted(x)))


class Reference:
    def __init__(self):
        lib = self.lib = Library()
        d = self.d = lib.d
        self.free = d.external - d.background
        self.routes = defaultdict(list)
        for name, branches in lib.routes.items():
            for args in branches:
                b = lib._key(*args)
                if b['role'] == 'text':
                    self.routes[name].append(b)
        focus = {b['law'] for bs in self.routes.values() for b in bs}
        self.table, _ = symbolic(d, self.free, focus)
        self.observe = {x for x in self.free if d.atoms[abs(x)][0] in OBS}
        self.today = {x for x,v in lib.assessment.items() if v['分层']=='当诊'}
        self.history = self.today | {x for x,v in lib.assessment.items() if v['分层']=='病史'}

    def paths(self, name, facts, menu, solve):
        accepted = defaultdict(set)
        branches = []
        outside = False
        for branch in self.routes[name]:
            j, opt, x = (branch[k] for k in ('law','option','target'))
            candidates = [s-facts for s in self.table[j] if (s-facts) <= menu]
            def available(add):
                r = solve(add)
                require(j in r['fired'], ('正向未触发',j,sorted(add)))
                return r['status']=='model' and (opt is None or x in r['available'][opt])

            passed, blocked = [], []
            # 先收全部能与原诊同史成立的组，再按包含关系删冗。
            for s in set(candidates):
                if available(s):
                    accepted[s].add(j)
                    passed.append(s)
                else:
                    blocked.append(s)
            minimal_raw = minimal(candidates)
            ok = ranked(passed)
            missing = frozenset(set(self.d.laws[j][0])-self.known)
            direct = available(missing) if not ok else None
            outside |= direct is True
            branches.append(dict(law=j,target=x,option=opt,
                    refs=[c['id'] for c in branch['basis'] if c['layer']=='正文'],missing=sorted(missing),
                    minimum=len(ok[0]) if ok else None,
                    status=('current' if not ok[0] else 'reachable') if ok else
                           'outside_menu' if direct else 'blocked',
                    sets=[sorted(s) for s in ok],blocked=[sorted(s) for s in ranked(set(blocked)&minimal_raw)],
                    direct=None if ok else sorted(missing)))
        sets = [dict(add=sorted(s),laws=sorted(accepted[s])) for s in ranked(accepted)]
        return dict(name=name, minimum=len(sets[0]['add']) if sets else None, sets=sets, branches=branches,
                    status=('current' if not sets[0]['add'] else 'reachable') if sets else
                           'outside_menu' if outside else 'blocked')

    def build(self, facts, menu, formula=None, answer=None):
        require(facts <= self.free and menu <= self.free, '给证或菜单越域')
        exact = {}
        def solve(add):
            if add not in exact:
                exact[add] = self.d.solve(facts|add)
            return exact[add]
        base = solve(frozenset())
        self.known = facts | self.d.background | {self.d.laws[j][1] for j in base['trace']}
        names = self.routes.keys() if formula in (None,'*') else self.routes.keys() & {norm(formula)}
        forms = ([self.paths(k,facts,menu,solve) for k in sorted(names)] if base['status']=='model' else [])
        forms.sort(key=lambda r: (r['minimum'] is None,r['minimum'],r['name']))
        if answer is not None:
            canonical = lambda x: json.loads(json.dumps(x, ensure_ascii=False))
            require(base['status']==answer['status'] and canonical(base)==answer['base'], '基础列不合')
            require(answer['current']==sorted(f['name'] for f in forms if f['minimum']==0), '原诊方名不合')
            trials, seen = answer['trials'], set()
            for t in trials:
                add = frozenset(t['add'])
                require(add not in seen and sorted(add)==t['add'] and not add&facts,'补项有重复')
                seen.add(add)
                row = solve(add)
                cols = {k:row[k] for k in ('status','trace','available','reasons') if k in row}
                require(canonical(dict(cols,add=sorted(add))) == t, ('回代不合',sorted(add)))
            used = set()
            def addition(i):
                require(type(i) is int and 0<=i<len(trials),'试验号越界')
                used.add(i)
                return trials[i]['add']
            actual = []
            for f in answer['forms']:
                branches = []
                for b in f['branches']:
                    branches.append(dict(b,sets=list(map(addition,b['sets'])),blocked=list(map(addition,b['blocked'])),
                                         direct=None if b['direct'] is None else addition(b['direct'])))
                for s in f['sets']:
                    require(addition(s['trial'])==s['add'], '支路和方名的补项不合')
                actual.append(dict(f,branches=branches,sets=[dict(add=s['add'],laws=s['laws']) for s in f['sets']]))
            require(actual==forms and len(used)==len(trials),'未覆盖全部分支或有额外结果')
        return forms

    def check(self):
        columns = {}
        for level,menu in [('当诊',self.today),('当诊和病史',self.history),('观察',self.observe)]:
            forms=self.build(frozenset(),menu)
            rows={(b['law'],b['target']):(f['name'],b['refs'],b['sets']) for f in forms for b in f['branches']
                  if b['sets']}
            columns[level]=rows
            print(level,'可达方名',sum(bool(f['sets']) for f in forms),'按名极小组',sum(len(f['sets']) for f in forms),
                  '可达分支',len(rows),'按支极小组',sum(len(row[2]) for row in rows.values()))
        with ATLAS.open(encoding='utf8') as src:
            entries=list(csv.DictReader(src,delimiter='\t'))
        require(len(entries)==len(columns['观察']), '观察范围的方证支路数有异')
        for entry in entries:
            key=int(entry['律号']),int(entry['后件'])
            name,refs,_=columns['观察'][key]
            require(norm(entry['方名'])==name and refs==entry['正文分项'].split(),('原分项',key))
            for m,rows in columns.items():
                sets=rows.get(key,(None,None,[]))[2]
                require(int(entry[m+'极小组数'])==len(sets) and
                    entry[m+'最少项数']==(str(len(sets[0])) if sets else '-') and
                    entry[m+'最少组一例']==(' '.join(map(str,sets[0])) if sets else '-'),('补证表',m,key))
        given=frozenset([34927,23872,3848,721])
        ans=self.build(given,{34120,7549},'桂枝汤')
        require(ans[0]['sets']==[dict(add=[7549,34120],laws=[24521])],'已给事实误受菜单约束')
        print('逐行核对',len(entries),'条支路，受限补问通过')


def main():
    p=argparse.ArgumentParser(description=__doc__)
    group=p.add_mutually_exclusive_group(required=True)
    group.add_argument('--check',action='store_true')
    group.add_argument('--verify',nargs='+',help='一个或多个近方 JSON，- 为标准输入')
    args=p.parse_args()
    ref=Reference()
    if args.check:
        ref.check()
    for source in args.verify or ():
        text=sys.stdin.read() if source=='-' else Path(source).read_text(encoding='utf8')
        answer=json.loads(text,object_pairs_hook=unique)
        facts,menu=map(frozenset,(answer['facts'],answer['menu']))
        require(sorted(facts)==answer['facts'] and sorted(menu)==answer['menu'],'输入有重复')
        result=ref.build(facts,menu,answer['formula'],answer)
        print('已核',source,'可达方名',sum(bool(f['sets']) for f in result),
              '极小组',sum(len(f['sets']) for f in result),'试验',len(answer['trials']))


if __name__=='__main__':
    main()
