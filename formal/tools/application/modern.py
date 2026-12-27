"""H5 现代方药表。先只接诊察词保存预测，揭示参照时另作制本可表达性检验。"""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
import json
import math
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "formal/tools"))
from application.library import Library, family
from application.versions import get_version
from application.materia import screening
from global_ledger import require
from global_program import norm

DATA = ROOT / "formal/application"
BLIND = DATA / "modern_observations.json"
RESULT = DATA / "modern_results.json"
SPELLING = {721: "汗出", -721: "无汗", 2971: "呕吐", 3289: "脉浮", 3848: "身热",
            6434: "口渴", -6434: "不渴", 6917: "咳", 16384: "项强",
            33774: "恶寒", -33774: "不恶寒", 34120: "发热"}


def read(source, entry):
    with (source / entry).open(encoding="utf8") as f:
        for line in f:
            yield json.loads(line)


def lexicon(lib):
    vocab = defaultdict(set)
    for k, row in lib.assessment.items():
        a = lib.d.atoms[abs(k)]
        if row['分层'] != '当诊' or a[0] != 'observed' or len(a) != 2:
            continue
        if k in SPELLING:
            vocab[SPELLING[k]].add(k)
        elif k > 0 and re.fullmatch(r'[\u3400-\u9fff]+', a[1]):
            vocab[a[1]].add(k)
    require(vocab['呕吐'] == {2971, 37732}, '呕吐须留疑')
    return vocab


def obscure(lib, source):
    vocab = lexicon(lib)
    seen, result = set(), []
    all_names = lib.recipes.keys() | lib.routes.keys()
    for row in read(source, "10.TCM_FRD.jsonl"):
        question = row['question']
        require(isinstance(question, str) and question.strip(), "题面缺失")
        words = set(re.split(r'[，、。；;, \s]+', question)) - {''}
        matches = {t: next(iter(vocab[t])) for t in sorted(words) if len(vocab.get(t, ())) == 1}
        require(not any(len(k) >= 2 and k in question for k in all_names if k.endswith(('汤','散','丸','饮'))),
                ('题面涉及方名', row['id']))
        result.append(dict(id=row['id'], duplicate=question in seen, words=matches,
                           ambiguous=sorted(t for t in words if len(vocab.get(t, ())) > 1)))
        seen.add(question)
    require(len(result) == len({r['id'] for r in result}) == 200, '题数或索引不合')
    return result


def predict(lib, hidden):
    routes = [(n,lib._key(j,x,o)) for n, rows in lib.routes.items() for j,x,o in rows]
    proofs = [lib.d.solve(set(r['words'].values())) for r in hidden]
    lib._check_rows(proofs)
    rows = []
    for source, row in zip(hidden, proofs):
        live = family(lib.d, row)
        possible = set(live['may']) if live else set()
        names, support, other = set(), [], []
        for n,r in routes:
            if r['law'] in row['fired']:
                cite = [r['law'], r['target'], r['role'], n]
                if r['role'] == 'text' and r['target'] in possible:
                    names.add(n)
                    support.append(cite)
                else:
                    other.append(cite)
        rows.append(dict(source, status=row['status'], names=sorted(names),
                         positive=support, other=other))
    return rows


def store(path, value):
    path.write_text(json.dumps(value, ensure_ascii=False, separators=(',', ':')) + '\n', encoding='utf8')


def freeze(source):
    lib = Library()
    rows = predict(lib, obscure(lib, source))
    store(BLIND,rows)
    print('教材题',len(rows),'无当诊号',sum(not x['words'] for x in rows),
          '有候选',sum(bool(x['names']) for x in rows),'重复',sum(x['duplicate'] for x in rows),
          '分支',Counter(t for r in rows for t in r['names']))


# 揭示阶段。不得由方名反推本题的给证。
REFERENCE = DATA / "modern_textbook.json"
PATTERNS = DATA / "modern_pr_counts.json"


def references(source, blind):
    out = []
    for row in read(source, '10.TCM_FRD.jsonl'):
        a = row['answer']
        require(sorted(a.keys()) == sorted(['治法', '方剂', '药物组成']), '教材字段')
        # 揭示后的整案检索，保留时距、年龄及其所指，数字不独立充作观察。
        out.append(dict(id=row['id'], signs=list(dict.fromkeys(t.strip() for t in re.split(
            r'[，、。；;,]+', row['question']) if t.strip())), method=a['治法'], formula=a['方剂'],
            members=a['药物组成'].split('、')))
    require([x['id'] for x in blind] == [x['id'] for x in out], '题号有变')
    return dict(source='Kong et al., MTCMB, 10.TCM_FRD, 10.5281/zenodo.20465629',
                license='CC BY 4.0 https://creativecommons.org/licenses/by/4.0/',
                rows=out)


def prescriptions(source):
    from ast import literal_eval
    n = 0
    for row in read(source, '9.TCM_PR.jsonl'):
        items = literal_eval(row['answer'])
        require(isinstance(items, list) and all(isinstance(m,str) and m.strip() for m in items),
                '参考药名栏格式')
        n += 1
        yield items
    require(n == 100, '处方记录数')


def versions(lib):
    result = {}
    for pairs in lib.recipes.values():
        for b,l in pairs:
            v = get_version(b,l)
            result[v['id']] = v['name'], frozenset(s['material'] for s in v['slots']
                                                  if s['role'] == 'member')
    require(sorted(result) == list(range(524)), '制本不全')
    return result


def nearest(pool, y):
    # 分数全程按整数比比较。最接近的不同制本可以有相同药名集。
    ratios = {k:Fraction(len(y & v),len(y | v)) for k,(_,v) in pool.items()}
    edits = {k:len(y ^ v) for k,(_,v) in pool.items()}
    best, minimum = max(ratios.values()), min(edits.values())
    a = sorted(k for k,r in ratios.items() if r == best)
    b = sorted(k for k,r in edits.items() if r == minimum)
    require(all(len(y)+len(v)-2*len(y&v) == edits[k] for k,(_,v) in pool.items()), '增删量')
    return dict(jaccard=str(best), distance=minimum, overlap=a, fewest=b,
                contained=any(y<=v for _,v in pool.values()),
                contains=any(v<=y for _,v in pool.values()))


def comparison(table, rows, detailed=False):
    counts, j, d, sizes = Counter(), Counter(), Counter(), Counter()
    nearest_names, ties = Counter(), Counter()
    traces = []
    for names, items in rows:
        counts['total'] += 1
        # 题 19、58、145 的药列各以顿号结尾，保留源字段，计数时去掉末尾空项。
        y = set(filter(None,items))
        counts['empty_tokens'] += items.count('')
        if not y:
            counts['empty'] += 1
            continue
        sizes[len(y)] += 1
        counts['present'] += 1
        counts['repeats'] += int(len(items)-items.count('')!=len(y))
        counts['flagged'] += int(bool(screening(sorted(y))))
        nearby = nearest(table,y)
        j[nearby['jaccard']] += 1
        d[str(nearby['distance'])] += 1
        counts['equal'] += int(nearby['distance']==0)
        for k in ('contains','contained'):
            counts[k] += int(nearby[k])
        ties['either'] += int(set(nearby['overlap']) != set(nearby['fewest']))
        for v in nearby['overlap']:
            nearest_names[str(v)] += 1
        same = {k:pair for k,pair in table.items() if pair[0] in names}
        if same:
            counts['same'] += 1
            s = nearest(same,y)
            counts['same_equal'] += int(s['distance']==0)
            counts['same_contains'] += int(s['contains'])
            counts['same_contained'] += int(s['contained'])
            nearby['same'] = s
        if detailed:
            traces.append(nearby)
    return dict(counts=dict(counts), jaccard=dict(j), distance=dict(d), sizes={str(k):v for k,v in sizes.items()},
                max_uses=dict(nearest_names), ties=dict(ties), traces=traces)


def summary(s):
    c,j,d = s['counts'],s['jaccard'],s['distance']
    n = c['present']
    require(n == sum(j.values()) == sum(d.values()) == sum(s['sizes'].values())
            and n + c.get('empty',0) == c['total'] and j.get('1',0)==c['equal']==d.get('0',0)
            and all(0 <= Fraction(x) <= 1 for x in j), '药列分母或界')
    return dict(counts=c, J=round(float(sum(Fraction(x)*a for x,a in j.items())/n),6),
                D=round(sum(int(x)*a for x,a in d.items())/n,6),
                equal_ci=interval(c['equal'],n), different=s['ties']['either'])


def interval(x,n):
    if not n:
        return None
    z=1.959963984540054
    return [round(100*(x+z*z/2+s*z*math.sqrt(x*(n-x)/n+z*z/4))/(n+z*z),3) for s in (-1,1)]


def accuracy(pairs):
    counts = Counter()
    for p,y in pairs:
        if not y:
            counts['absent'] += 1
            continue
        counts['total'] += 1
        counts['intersect'] += int(bool(p & y))
        counts['cover'] += int(y <= p)
        counts['precision'] += int(bool(p) and p <= y)
        counts['empty'] += int(not p)
        counts['single'] += int(len(p)==1)
        counts['width'] += len(p)
    n=counts['total']
    return dict(counts, ci=interval(counts['intersect'],n))


def bound(rows):
    groups = defaultdict(Counter)
    for k,v in rows:
        groups[k][v] += 1
    return dict(groups=len(groups), ambiguous=sum(len(v)>1 for v in groups.values()),
                best=sum(max(v.values()) for v in groups.values()),
                example=next(([str(k),[list(x) if type(x) is tuple else x for x in v]]
                              for k,v in groups.items() if len(v)>1),None))


def score(blind, ref, table, pr):
    import csv
    with (DATA/'prescription_support.tsv').open(encoding='utf8') as f:
        all_names = {r['方名'] for r in csv.DictReader(f, delimiter='\t') if int(r['当诊极小组数'])}
    require(len(all_names)==28,'当诊全列')
    def clean(x): return re.sub(r'\s','',x).rstrip('，。；、')
    rows = ref['rows']
    require(len(rows)==len(blind)==200 and all(r['id']==t['id'] for r,t in zip(blind,rows)), '揭示样本')
    labels=[{clean(n) for n in r['formula'].split('或') if clean(n)} for r in rows]
    by_input = [(set(r['names']),y) for r,y in zip(blind,labels)]
    lower = [(p,{re.sub(r'(加味|加减)$','',v) for v in y}) for p,y in by_input]
    report = dict(main=accuracy(by_input), relaxed=accuracy(lower),
        complete=accuracy((all_names,y) for y in labels),
        same_scope=accuracy((all_names,y) for p,y in by_input if p),
        abstain=accuracy((set(),y) for y in labels),
        duplicates=accuracy(row for row,b in zip(by_input,blind) if not b['duplicate']),
        with_input=accuracy(row for row,b in zip(by_input,blind) if b['words']),
        status=dict(Counter(b['status'] for b in blind)),
        no_input=sum(not b['words'] for b in blind), ambiguous=sum(bool(b['ambiguous']) for b in blind),
        answered=[[b['id'],b['names'],sorted(y)] for (p,y),b in zip(by_input,blind) if p],
        method=bound((clean(r['method']),clean(r['formula'])) for r in rows),
        formula=bound((clean(r['formula']),tuple(sorted(set(filter(None,r['members']))))) for r in rows))
    ratios = comparison(table, ((y,r['members']) for y,r in zip(labels,rows)),True)
    return dict(prediction=report, FRD=summary(ratios), PR=summary(pr), records=ratios)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source",type=Path,help="保留原文件名的发布目录")
    action=parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--freeze",action="store_true")
    action.add_argument("--reveal",action="store_true")
    action.add_argument("--check",action="store_true")
    args=parser.parse_args()
    if args.freeze or args.reveal:
        require(args.source is not None,'缺发布目录')
    if args.freeze:
        return freeze(args.source)
    lib=Library()
    def load(file):
        return json.loads(file.read_text(encoding='utf8'))
    blind=load(BLIND)
    hidden=[{k:r[k] for k in ('id','duplicate','words','ambiguous')} for r in blind]
    table=versions(lib)
    if args.source:
        require(obscure(lib,args.source)==hidden,'遮蔽词表变化')
    require(predict(lib,hidden)==blind,'原有据律或预测变化')
    if args.source:
        ref=references(args.source,blind)
        pr=comparison(table, (([],a) for a in prescriptions(args.source)))
        if args.reveal:
            store(REFERENCE,ref)
            store(PATTERNS,pr)
        else:
            require(ref==load(REFERENCE) and pr==load(PATTERNS),'发布源回代')
    report=score(blind,load(REFERENCE),table,load(PATTERNS))
    if args.reveal:
        store(RESULT,report)
    require(load(RESULT)==report,'得分变化')
    print(json.dumps({k:r for k,r in report.items() if k!='records'},ensure_ascii=False))


if __name__=='__main__':
    main()
