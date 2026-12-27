"""十枣汤两读与同次复察。重算时撤掉一项原始记录，余项不变。"""
from global_ledger import require
from itertools import combinations, product
from outline import ROOT
from collections import Counter

def partition_keys(entries):
    keys = {}
    return tuple(keys.setdefault(x, len(keys)) for x in entries)

def common(left, right):
    # 两套观察各自同答的都应保留在一个分组，故取两种同答关系之并的传递闭包。
    labels=tuple(range(len(left)))
    for i,j in combinations(range(len(left)),2):
        if left[i]==left[j] or right[i]==right[j]:
            a,b=labels[i],labels[j]
            labels=tuple(a if v==b else v for v in labels)
    return partition_keys(labels)

def stable(labels, actions, split):
    sizes = [len(set(labels))]
    while True:
        if split:
            nxt = partition_keys((v,*(labels[f[i]] for f in actions)) for i,v in enumerate(labels))
        else:
            # 同类分别接受同一操作，所得后继必须同类。
            nxt=labels
            for f in actions:
                for i,j in combinations(range(len(f)),2):
                    if labels[i] == labels[j] and nxt[f[i]] != nxt[f[j]]:
                        a,b=nxt[f[i]],nxt[f[j]]
                        nxt=tuple(a if x==b else x for x in nxt)
            nxt=partition_keys(nxt)
        if nxt==labels:
            return labels,sizes
        labels=nxt
        sizes.append(len(set(labels)))

def classical_text():
    book=(ROOT / "corpus/伤寒杂病论.txt").read_text(encoding="utf-8").splitlines()
    require("芫花（熬）　甘遂　大戟" in book[656] and book[2218].startswith(book[656]), "未满足 '芫花（熬）\\u3000甘遂\\u3000大戟' in book[656] and book[2218].startswith(book[656])")
    require("等分" in book[657] and "各等分" in book[2218], "未满足 '等分' in book[657] and '各等分' in book[2218]")
    require("若下後病不除者，明日更服加半錢" in book[657], "未满足 '若下後病不除者，明日更服加半錢' in book[657]")
    require("不下者，明日更加半錢。" in book[2219], "未满足 '不下者，明日更加半錢。' in book[2219]")
    # 依现有校读引句，成无己本的下少另读。
    require("若下少病不除者，明日更服，加半錢" in (ROOT / "formal/tools/global_books/sh_causes.py").read_text(encoding="utf-8"), "未满足 '若下少病不除者，明日更服，加半錢' in (ROOT / 'formal/tools/global_books/sh_causes.py').read_text(encoding='utf-8')")
    print("伤寒152、金匮12.22的等分主列和两处方后语，另取下少异文。")

def checks():
    words = tuple(s for s in product("01?", repeat=3) if s[0]+s[2]!="01")
    require(len(words) == 24, '未满足 len(words) == 24')
    worlds = tuple(s for s in words if "?" not in s)
    ans=[]
    completions=[]
    for w in words:
        possible=tuple((e,p,l) for e,p,l in worlds if all(t in ("?",a) for t,a in zip(w,(e,p,l))))
        require(possible, '未满足 possible')
        completions.append(possible)
        ans.append(frozenset((int(e)*int(p), 1-int(e), int(e)*int(p)*int(l)) for e,p,l in possible))
    broad=tuple(frozenset((s,j) for s,j,n in a) for a in ans)
    narrow=tuple(frozenset((n,j) for s,j,n in a) for a in ans)
    both=tuple(zip(broad,narrow))
    require([len(set(a)) for a in (completions,broad,narrow,both,ans)] == [18,7,6,12,13], '未满足 [len(set(a)) for a in (completions, broad, narrow, both, ans)] == [18, 7, 6, 12, 13]')
    print("原记24，补全集合18；下后7，下少6，分报12，同一补全联报13。")
    a,b=(words.index(tuple(w)) for w in ("1?1","1??"))
    require(both[a]==both[b] and ans[b]-ans[a]=={(1,0,0)}, '未满足 both[a] == both[b] and ans[b] - ans[a] == {(1, 0, 0)}')
    acts=tuple(tuple(words.index(x[:k]+("?",)+x[k+1:]) for x in words) for k in range(3))
    # 所有操作幂等、两两可交换，至多只需列八种撤项集合。
    for f,g in product(acts,repeat=2):
        require(all(f[f[i]]==f[i] and f[g[i]]==g[f[i]] for i in range(len(words))), '未满足 all((f[f[i]] == f[i] and f[g[i]] == g[f[i]] for i in range(len(words))))')
    shared=common(broad,narrow)
    status=lambda i:frozenset(s[0] for s in completions[i])
    require(shared==partition_keys(status(i) for i in range(len(words))), '未满足 shared == partition_keys((status(i) for i in range(len(words))))')
    # 即使要求同一个函数直接读两套标签，E的可能值集合也都从J恢复。
    for answers in (broad,narrow):
        require(all(status(i)==frozenset(str(1-j) for s,j in a) for i,a in enumerate(answers)), '未满足 all((status(i) == frozenset((str(1 - j) for (s, j) in a)) for (i, a) in enumerate(answers)))')
    joint,seq=stable(shared,acts,False)
    require(seq==[3,2] and joint==partition_keys(w[0]=="0" for w in words), "未满足 seq == [3, 2] and joint == partition_keys((w[0] == '0' for w in words))")
    first,second=(words.index(tuple(w)) for w in ("1?1","1??"))
    require(shared[first]==shared[second] and shared[acts[0][first]]!=shared[acts[0][second]], '未满足 shared[first] == shared[second] and shared[acts[0][first]] != shared[acts[0][second]]')
    require(Counter(shared)=={0:6,1:12,2:6} and Counter(joint)=={0:6,1:18}, '未满足 Counter(shared) == {0: 6, 1: 12, 2: 6} and Counter(joint) == {0: 6, 1: 18}')
    print("逐读可恢复的最细共同分类",Counter(shared),"操作相容的最细共同分类",Counter(joint))
    tests={}
    for n in range(4):
        for keep in combinations(range(3),n):
            ops=tuple(acts[i] for i in keep)
            _,counts=stable(partition_keys(ans),ops,True)
            tests[keep]=counts
    require(tests[(0,1,2)]==[13,23,24], '未满足 tests[0, 1, 2] == [13, 23, 24]')
    require([tests[k][-1] for k in ((1,2),(0,2),(0,1))]==[19,21,21], '未满足 [tests[k][-1] for k in ((1, 2), (0, 2), (0, 1))] == [19, 21, 21]')
    print("分类细化和各操作省去后的结果",tests)
    images={}
    for n in range(4):
        for chosen in combinations(range(3),n):
            idx=range(len(words))
            for op in chosen:
                idx=tuple(acts[op][i] for i in idx)
            images[chosen]=tuple(ans[i] for i in idx)
    misses={(''.join(words[i]),''.join(words[j])):tuple(k for k,a in images.items() if a[i]!=a[j])
            for i,j in combinations(range(len(words)),2)}
    hard={k:v for k,v in misses.items() if all(len(op)>1 for op in v)}
    require(hard=={("000","00?"):((0,1),)}, "未满足 hard == {('000', '00?'): ((0, 1),)}")
    covers=[ops for n in range(len(images)+1) for ops in combinations(images,n)
            if all(set(ops)&set(d) for d in misses.values())]
    require(len(images)==8 and len(misses)==276, '未满足 len(images) == 8 and len(misses) == 276')
    n=min(map(len,covers))
    minimal=[ops for ops in covers if len(ops)==n]
    require(set(minimal)=={
        ((0,), (2,), (0,1)), ((0,), (0,1), (1,2)),
        ((2,), (0,1), (0,2)), ((0,1), (0,2), (1,2))} and n==3, '未满足 set(minimal) == {((0,), (2,), (0, 1)), ((0,), (0, 1), (1, 2)), ((2,), (0, 1), (0, 2)), ((0, 1), (0, 2), (1, 2)')
    for i,j in combinations(range(len(words)),2):
        require(any(images[op][i]!=images[op][j] for op in ((0,1),(0,2),(1,2))), '未满足 any((images[op][i] != images[op][j] for op in ((0, 1), (0, 2), (1, 2))))')
    print("276对中必查两步的恰一对",hard,"固定读数最少3次，全部方案",minimal)
    # 限度对照。若不允许未下时冗记“非下少”，两步差异不再出现。
    allowed=[i for i,w in enumerate(words) if w[0]+w[2]!="00"]
    require(len(allowed)==21 and all(f[i] in allowed for f in acts for i in allowed), '未满足 len(allowed) == 21 and all((f[i] in allowed for f in acts for i in allowed))')
    reduced=[tuple(allowed.index(f[i]) for i in allowed) for f in acts]
    _,sizes=stable(partition_keys(ans[i] for i in allowed),reduced,True)
    require(sizes==[13,21], '未满足 sizes == [13, 21]')
    print("未下无程度记录的21种只需一步",sizes)

if __name__=="__main__":
    classical_text()
    checks()
