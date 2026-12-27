"""逐一比较相同的两份原输入、同标签的合取与各自答集的交。直接复用五书核查程序。"""
from pathlib import Path
from itertools import product
from functools import lru_cache
import unified_case_sensitivity as trials
from global_ledger import require
from global_named import joined
from lookup import read_document
from unified_reading import build

@lru_cache(None)
def project(bits,mask):
    out=0
    while bits:
        i=(bits&-bits).bit_length()-1
        out|=1<<(i&mask)
        bits&=bits-1
    return out

def run(g,reading,pages=None):
    evidence=trials.evidence(pages)
    require('脈浮。' in evidence[1040,173] and '風溫之邪' in evidence[1040,175] and
            '脈浮大' in evidence[990,248] and '大忌辛溫汗散' in evidence[990,231] and
            '溫病發出之途' in evidence[990,240] and '又不能下' in evidence[990,263],
            '比较的原文变化')
    s,f=trials.project(g,reading)
    labels={frozenset(xs):label for label,xs in trials.COLS.items()}
    def union(left,right):
        return labels[frozenset(trials.COLS[left]+trials.COLS[right])]
    def witness(left,right,n,mix):
        return bool(s[union(left,right)][n]) if mix else bool(s[left][n] and s[right][n])
    for n in range(64):
        require((34667 in f['浮'][n])==(n%4==0) and
                (33854 in f['脉浮大'][n]) and (33957 in f['吴风温'][n]) and
                (33957 in f['吴温病'][n])==(n<32),'六开关与全表传递不符')
    # 错把来源值等同于目标语境的值，只在取入原话时才给目标。未取不按明否。
    count=0
    print('原段、脉证、是否取原话、是否跨语境、是否错合、无解套数')
    for source,kind in [('陈173与175','吴风温'),('陈167或171与175','吴风温'),
                        ('邵248与228','吴风温'),('邵248与231','禁发'),('邵248与240','吴温病')]:
        choices=['浮'] if source=='陈173与175' else ['本','浮'] if source.startswith('陈') else [
            '本','浮','脉浮大','脉浮大另浮']
        for left in choices:
            for take,cross,mix in product((False,True),repeat=3):
                if kind=='吴风温' and not take:continue
                right=kind if take and cross else '本'
                lost=[]
                for n in range(64):
                    active=kind!='吴温病' or n<32
                    trigger=('脉浮大' in left or left=='浮' and n%4==0)
                    expect=take and cross and mix and active and trigger
                    impossible=not witness(left,right,n,mix)
                    require(impossible==expect,(source,left,take,cross,mix,n))
                    count+=1
                    if impossible:lost.append(n)
                print(source,left,int(take),int(cross),int(mix),len(lost),sep='\t')
    print('对照开关与读法逐项',count)
    # 只比较有原段定位的配对。各自能补全和各自投影可共取某值均须另验。
    pairs=[('浮','本'),('浮','自'),('浮','禁下'),('脉浮大','禁下')]
    pairs.extend(product(('浮','脉浮大','脉浮大另浮'),('禁汗','禁发','吴风温','吴温病')))
    print('左列、右列、同一完整见证可补数、三七九问各自有共同答值的套数、合并后答集严格缩小的套数')
    failed=[]
    for left,right in pairs:
        combined=union(left,right)
        require(all(s[left]) and all(s[right]),(left,right,'独立扩充失败'))
        common=[]
        strict=[]
        for width in [3,7,9]:
            both=loss=0
            for i in range(64):
                mask=(1<<width)-1
                outer=project(s[left][i],mask)&project(s[right][i],mask)
                inner=project(s[combined][i],mask)
                require((inner&outer)==inner,('共同模型不得增加答案',left,right,i,width))
                both+=bool(outer)
                loss+=outer!=inner
            common.append(both)
            strict.append(loss)
        fit=sum(map(bool,s[combined]))
        failed.append(common[0]-fit)
        print(left,right,fit,*common,*strict,sep='\t')
        require(strict[1:]==[0,0] and common[1:]==[fit,fit],('七问或九问不再精确',left,right))
        if (left,right)==('脉浮大','禁发'):
            require((fit,common)==(0,[64,0,0]),'短投影反例变化')
    require(sum(failed)==280 and len(pairs)==16 and count==5888,'控误分母变化')
    print('两侧三问有同答而全表无共同见证',sum(failed),'共',len(pairs)*64)
    # 逐一试九问子集。每个子集各验有没有共同答案，以及共同答案是否都能用同一见证恢复。
    # 同样的投影三元组仅比较一次，不合并病例。
    rows={(s[x][i],s[y][i],s[union(x,y)][i]) for x,y in pairs for i in range(64)}
    filters=[]
    for mask in range(512):
        tests=[(project(l,mask)&project(r,mask),project(u,mask))for l,r,u in rows]
        filters.append((all(bool(a)==bool(b)for a,b in tests),all(a==b for a,b in tests)))
    for j,criterion in enumerate(('只判有无','还原整组答案')):
        for required in (0,7):
            fits=[m for m in range(512) if m&required==required and filters[m][j]]
            least=min(bin(m).count('1')for m in fits)
            choices=[[x for k,x in enumerate(trials.Q) if (m&~required)&(1<<k)]
                     for m in fits if bin(m).count('1')==least]
            known=bin(required).count('1')
            print(criterion,'已有',known,'问，最少补',least-known,'项',choices)
    return s,f

if __name__=='__main__':
    import argparse
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--pages',type=Path,nargs=5,help='依次为邵、何、马、费、陈原页')
    args=ap.parse_args()
    g=joined(read_document()['global'])
    run(g,build(g),args.pages)
