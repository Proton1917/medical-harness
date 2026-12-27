"""从统一导出抽取三书制本、原文分项与形式条件。保留数组原号，不求解候选。"""
import argparse
import gzip
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from global_math import CONFIGS
from lookup import read_document
from outline import ROOT

PATH = ROOT / 'solver/data/versions.json.gz'


def extract(doc):
    g = doc['global']
    recipes = g['recipes']
    books = {r['occurrences'][0]['locations'][0][:2] for r in recipes}
    items, locations, forms, params, cites = {}, {}, {}, {}, {}
    for loc in doc['research']['locations']:
        l = loc['key']
        if l[:2] not in books:
            continue
        refs = []
        for item in loc['items']:
            k = item['id']
            cite = g['citations'][k]
            index = cite['formula']
            f = g['formulae'][index]
            refs.append(k)
            items[k] = {a: b for a, b in item.items() if a != 'test'}
            cites[k] = {a: cite[a] for a in ('formula', 'role', 'use', 'laws', 'limit') if a in cite}
            forms[str(index)] = f
            if k in g['parameters']:
                params[k] = g['parameters'][k]
        if refs:
            locations[l] = dict({a: loc[a] for a in ('key', 'book', 'chapter', 'chapter_line',
                                                     'clause', 'line', 'text', 'readings')}, items=refs)
    program = g['program']
    ids = {j for cite in cites.values() for j in cite.get('laws', ())}
    laws = {str(j): program['laws'][j] for j in sorted(ids)}
    atoms = {abs(t) for body, head, _, _ in laws.values() for t in [*body, head] if t}
    atoms.update(j for j, a in enumerate(program['atoms']) if a and a[0] == 'formulation')
    return dict(recipes=recipes, locations=locations, items=items, citations=cites, formulae=forms,
                parameters=params, laws=laws, atoms={str(j): program['atoms'][j] for j in sorted(atoms)},
                profiles={c: dict(mask=1 << n, branch='original' if n == 0 else 'selected',
                                  active=sorted(ids.intersection(g['profiles'][c]['active'])))
                          for n, c in enumerate(CONFIGS)},
                slots=g['objects']['index']['recipes'], process=g['objects']['index']['process']['sources'])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true', help='重新抽取并写入原始分项')
    parser.add_argument('--check', action='store_true', help='逐字段对照现有分项，默认执行')
    opts = parser.parse_args()
    data = extract(read_document())
    raw = json.dumps(data, ensure_ascii=False, separators=(',', ':'), allow_nan=False).encode('utf8')
    if opts.write:
        PATH.write_bytes(gzip.compress(raw, compresslevel=6, mtime=0))
    if gzip.decompress(PATH.read_bytes()) != raw:
        raise ValueError('制本原始分项与统一导出不一致')
    print({key: len(data[key]) for key in ('recipes', 'locations', 'items', 'laws', 'atoms')})


if __name__ == '__main__':
    main()
