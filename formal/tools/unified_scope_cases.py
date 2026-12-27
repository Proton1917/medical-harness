"""从同一份有号余表和收费范围重建 Lean 证书数据，不在验证时写入源码。"""
from collections import Counter
from itertools import combinations, product
from pathlib import Path

from global_ledger import require
from unified_irredundance import conflict


START = "/- 余表与触发范围的有限数据。 -/"
STOP = "/- 有限数据结束。 -/"


def _reason(t, a, b):
    """先看显后件、必读项和缺项模型。最后才用额外的原模型。"""
    if not a.gives & b.gives:
        return "后件"
    if any(not a.allowed & b.allowed & q for q in a.reads + b.reads):
        return "必读项"
    if any(b.model <= d for d in a.absent) or any(a.model <= d for d in b.absent):
        return "缺项"
    witnesses = []
    for left,right in ((a,b),(b,a)):
        for d,y in left.forces:
            u = t.close(d | right.model)[0]
            if conflict(u) is None and not y <= u:
                witnesses.append((frozenset(u),frozenset(y)))
    require(witnesses,"两组收费可能重合")
    return witnesses


def _pool(t, obligations):
    """合并相容的反例。每次取并后重求原闭包，并保留全部已要求的缺项。"""
    items = sorted({p for options in obligations for p in options},
                   key=lambda p:(-len(p[0]),sorted(p[0]),sorted(p[1])))
    candidates = []
    for start,y in items:
        value, missing = start, {y}
        for other,target in items:
            w = t.close(value | other)[0]
            if conflict(w) is None and all(not z <= w for z in missing | {target}):
                value = frozenset(w)
                missing.add(target)
        if value not in candidates:
            t.check(value)
            candidates.append(value)
    result = []
    pending = list(obligations)
    def fits(m,row):
        return any(w <= m and not y <= m for w,y in row)
    while pending:
        model = max(candidates,key=lambda m:sum(fits(m,row) for row in pending))
        rest = [row for row in pending if not fits(model,row)]
        require(len(rest)<len(pending),"反例合并后有未覆盖的强制条件")
        result.append(model)
        pending=rest
    return result


def _data(t, groups):
    require(len(t.all)==551 and tuple(map(len,groups))==(5,4,18,10,5),
            "余表或五组触发范围数量变化")
    stats, needed = Counter(), []
    for left,right in combinations(groups,2):
        for a,b in product(left,right):
            reason = _reason(t,a,b)
            if isinstance(reason,str):
                stats[reason]+=1
            else:
                needed.append(reason)
    pool = _pool(t,needed)
    stats['强制关系']=len(needed)
    require(sum(stats.values())==637 and len(pool)==4,"分离数量或共同反例数变化")
    print("分离判据",dict(stats),"共同模型项数",list(map(len,pool)))
    def ints(items):
        return '['+','.join(map(str,sorted(items)))+']'
    def label(h):
        return 'none' if not h else ('some '+str(h) if h>0 else 'some ('+str(h)+')')
    def vector(vals):
        return '['+', '.join(vals)+']'
    lines=[START, 'set_option maxRecDepth 4096 in', 'def laws : List (Law Int) := [']
    rows=['⟨'+ints(t.body[j])+', '+label(t.head[j])+'⟩' for j in sorted(t.all)]
    lines.extend('  '+', '.join(rows[i:i+4])+(',' if i+4<len(rows) else ']')
                 for i in range(0,len(rows),4))
    common=set.intersection(*map(set,pool))
    lines.extend(['','private def common : Terms := '+ints(common),
                  'def examples : List Terms := ['])
    lines.append(',\n'.join('  common ++ '+ints(m-common) for m in pool)+']')
    refs={}
    def ref(v):
        if v not in refs:
            refs[v]='v'+str(len(refs)+1)
            lines.append('private def '+refs[v]+' : Terms := '+ints(v))
        return refs[v]
    def arm(a):
        model=ref(a.model)
        visible=model if a.allowed==a.model else model+'.erase ('+str(next(iter(a.model-a.allowed)))+')' if len(a.model-a.allowed)==1 else ints(a.allowed)
        return '⟨'+', '.join([model,visible,vector(map(label,sorted(a.gives))),
            vector(map(ints,a.reads)),vector(map(ref,a.absent)),
            vector('('+ints(d)+','+ints(y)+')' for d,y in a.forces)])+'⟩'
    lines.append('')
    arms=[',\n    '.join(arm(a) for a in group) for group in groups]
    lines.extend(['','def areas : List (List Arm) := [',
                  '  ['+'],\n  ['.join(arms)+']]',STOP])
    return '\n'.join(lines)


def scope_data(t, selected, pairs, U, P, close):
    from unified_layer_joint import (three_scopes,scope27070,six_paths,route_scopes,two_input_ranges)
    args=t,selected,pairs,U,P,close
    require(len(U)==75,"须使用包含两种条件和额外入口的总顶")
    return _data(t,[three_scopes(*args),scope27070(*args),tuple(six_paths(*args)),
                    route_scopes(*args),two_input_ranges(*args)])


def check_scope_cases(t,selected,pairs,U,P,close,path):
    text=Path(path).read_text(encoding='utf8')
    require(text.count(START)==text.count(STOP)==1 and
            text[text.index(START):text.index(STOP)+len(STOP)]==scope_data(t,selected,pairs,U,P,close),
            "Lean 余表、模型或范围与实表不符")


def check_implementation(table, program, first):
    """将本次归约得到的两张表直接交给 Lean 核对。保留标记号和每个有号项。"""
    import os
    import subprocess
    from outline import FORMAL

    tags = sorted({x for h, body in program for x in body | {h} if x >= first})
    # Lean 分组次序为直接律、入口、中转、出口，同组依后件和原前件排列。
    groups = [(False, False), (True, False), (True, True), (False, True)]

    def key(law):
        h, body = law
        return groups.index((h >= first, any(x >= first for x in body))), h, sorted(body)

    source = [([h] if h else [], sorted(b)) for h, b in (table[j] for j in sorted(table))]
    # 出口先读标记，再读原可见前件。分开比较可见编号和隐标记编号。
    def tagged(x):
        return (int(x >= first), x)

    rules = [([tagged(h)] if h else [], [tagged(x) for x in sorted(b, key=lambda x: (x < first, x))])
             for h, b in sorted(program, key=key)]
    code = f"""import MedicalHarness.Unified.LayerCosts.Cases.Upper469
open MedicalHarness.Global.Joint MedicalHarness.Unified.LayerCosts
open Upper469
set_option pp.maxSteps 2000
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
example : originalTags = {tags} := by decide +kernel
def readNumber : Int ⊕ Signed → Nat × Int
  | .inl x => (0,x)
  | .inr (i,s) =>
    let x : Int := Int.ofNat (originalTags[i.val]'(by
      exact Nat.lt_of_lt_of_eq i.isLt (show 29 = originalTags.length by decide +kernel)))
    (1,if s then x else -x)
def asRow {{A B : Type}} (num : A → B) (r : Law A) : List B × List B :=
  ((r.gives.map num).toList, r.needs.map num)
example : Scope.Finite.laws.map (asRow id) = {source} := by decide +kernel
example : Upper469.rules.map (asRow readNumber) = {rules} := by decide +kernel
"""
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                   cwd=FORMAL, input=code, text=True, check=True,
                   env=dict(os.environ, LEAN_PATH=".lake/build/lib/lean", TMPDIR=str(FORMAL / ".lake")))
    print(f"Lean 逐条核对 {len(source)} 条余律、{len(rules)} 条构造律和 {len(tags)} 个标记")
