"""只审第四条所指的同一次桂枝辛温解肌。保留原表每一项依据。"""
import argparse
from itertools import product
import json
from pathlib import Path
import sys

TOOLS = Path(__file__).resolve().parents[1]
if str(TOOLS) not in sys.path:
    sys.path.insert(0, str(TOOLS))

from global_ledger import require
from outline import ROOT

# 只在本项审查中限定三个来源。给别处的辛温禁令和主动发汗禁令均不改。
FOUR = {35966, 35967, 35968, 35969}
GENERAL = {37011, 37048, 37049}
CHILLS = {6046, 21590, 36559}
SUBTYPES = {49490, 49219, 49491, 49496}
EXCLUDE = {-49492, -49493, -49494, -49497}


def review(fired, *, other_bans=()):
    """输入同一决定有据触发的律号。other_bans 只放另经认定适用的同动作禁令。"""
    fired = set(fired)
    branch = bool(fired & FOUR) and 35998 in fired
    # 35998 的病机在第四条全证内供给 35999 的论域。方名、药味和出汗均不作入口。
    hard = (fired & {37048, 36146}) | set(other_bans)
    specific = hard - {37048} if branch else hard
    return dict(
        fourth=sorted(fired & FOUR), method_bridge=branch,
        general=sorted(fired & GENERAL),
        restricted=sorted(fired & GENERAL) if branch else [],
        broad_bans=sorted(hard), scoped_bans=sorted(specific),
        broad_supported=branch and not hard, scoped_supported=branch and not specific,
        sweat_bans=sorted(fired & {35980, 36068, 36400, 37047, 44724, 46415}),
    )


def rules(corpus):
    g, loc = corpus.g, corpus.locations
    raw = (ROOT / 'corpus/温病条辨.txt').read_text(encoding='utf-8').splitlines()
    selected = {}
    active = set(g['profiles']['joint']['active'])

    def verify(j, ref, body, head):
        xs, y, _, refs = g['program']['laws'][j]
        require(j in active and set(xs) == body and y == head and refs.get(ref, 0) & 4, (j, ref))
        line = loc[ref.split('@')[0]]
        item, = [a for a in line['items'] if a['id'] == ref]
        text = raw[line['line'] - 1]
        require(line['text'] == text and item['quote'] == text[item['start']:item['end']], ref)
        selected[j] = set(xs)

    for j, subtype in zip(sorted(FOUR), (49490, 49219, 49491, 49496)):
        verify(j, 'WB01A.12@1', CHILLS | EXCLUDE | {subtype}, 35114)
    verify(35980, 'WB01A.13@4', {48727}, 16561)
    verify(35998, 'WB01A.13@22', {36559, 48727}, 49769)
    verify(35999, 'WB01A.13@23', {49771}, 49770)
    verify(36068, 'WB01A.20@1', {48727}, 33957)
    verify(36146, 'WB01B.2@3', {49685, 49975}, 49974)
    verify(36400, 'WB01C.1@1', {49685}, 33957)
    verify(37011, 'WB01D.12@1', {48727, -49494, -51188}, 51193)
    for j, head in [(37047, 33957), (37048, 49974), (37049, 50488)]:
        verify(j, f'WB01D.17@{j - 37039}', {48727, -49493, -49494}, head)
    verify(44724, 'WB04A.3@23', {49219}, 33957)
    verify(46415, 'WB06C.6@10', {49490}, 33957)
    return selected


def check():
    from application.lawbridge import Bridge, CASES
    bridge = Bridge()
    bodies = rules(bridge.c)

    def fire(facts):
        return {j for j, body in bodies.items() if body <= facts}

    # 固定已明给温病。四类可并存，暑病论域与暑温类别分置。只枚举本题局部前件。
    axis = sorted(CHILLS | SUBTYPES | {-x for x in EXCLUDE} | {51188})
    counts = dict.fromkeys(('rows', 'fourth', 'scope24', 'scope25', 'broad', 'scoped'), 0)
    for signs in product((-1, 1), repeat=len(axis)):
        facts = {48727} | {i * sign for i, sign in zip(axis, signs)}
        fired = fire(facts)
        r = review(fired)
        fourth = CHILLS <= facts and EXCLUDE <= facts and bool(SUBTYPES & facts)
        require(r['method_bridge'] == fourth and 35999 not in fired, facts)
        require(r['scoped_supported'] == fourth and not r['broad_supported'], facts)
        require(set(r['sweat_bans']) == ({35980, 36068} |
                ({37047} if {-49493, -49494} <= facts else set()) |
                ({44724} if 49219 in facts else set()) | ({46415} if 49490 in facts else set())), facts)
        if not fourth:
            require(not r['restricted'] and r['scoped_bans'] == r['broad_bans'], facts)
        else:
            require(r['restricted'] == ([37011] if -51188 in facts else []) + [37048, 37049], facts)
        counts['rows'] += 1
        counts['fourth'] += fourth
        counts['scope24'] += 37011 in r['restricted']
        counts['scope25'] += 37048 in r['restricted']
        counts['broad'] += r['broad_supported']
        counts['scoped'] += r['scoped_supported']
    require(tuple(counts.values()) == (4096, 30, 15, 30, 0, 30), counts)

    # 未给一项只撤证，不补相反值。检验输入缺项、同名方、独立禁令及复诊。
    for j in FOUR:
        for x in bodies[j]:
            require(not review(fire({48727} | (bodies[j] - {x})))['method_bridge'], (j, x))
    trial = {48727} | CASES['wb4']
    raw = fire(trial)
    require(37011 not in raw and 37048 in raw and 35999 not in raw, raw)
    require(not review(fire(CASES['wb4-open'] | {48727}))['restricted'], '例外未核')
    require(not review({24521, 35998, 37048})['method_bridge'], '仲景同名方')
    require(review(raw | {36146})['scoped_bans'] == [36146], '不得撤另一来源的禁令')
    require(review(fire(CASES['wb5-comment']))['scoped_bans'] == [36146], '复诊独立禁令')
    require(not review(raw, other_bans={36068})['scoped_supported'], '若强并解肌与发汗则受阻')
    examples = {}
    for key in ('wb4', 'wb4-open', 'wb4-excluded', 'wb4-cool', 'wb5-comment', 'both', 'sh13'):
        row = bridge.run(CASES[key])['results']['joint']
        require(row['status'] == 'model', key)
        require(row['available'] == ({56: [49686, 49687]} if key == 'wb5-comment' else {}), key)
        used = fire(set(row['closure']))
        require(used == set(row['fired']) & bodies.keys(), key)
        if row['available']:
            for skip in row['available'][56]:
                alternate = bridge.trial('joint', CASES[key], omit={skip})
                require(alternate['status'] == 'model' and skip not in alternate['model']
                        and fire(set(alternate['model'])) == used, (key, skip))
        examples[key] = review(used)
        require(examples[key]['scoped_supported'] == (key in ('wb4', 'both')), key)
    require(examples['wb4'] == review(raw) == examples['both'], '同名方不增改本支')
    require(examples['wb4-cool']['scoped_bans'] == [37048], '辛凉支')
    require(examples['wb5-comment']['scoped_bans'] == [36146], '原表复诊')
    return dict(laws=len(bodies), counts=counts, examples=examples)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true', required=True)
    parser.parse_args()
    print(json.dumps(check(), ensure_ascii=False, indent=2))
