"""读取并核验历史基础表，忽略当前统一导出。用法见 --help。"""
import argparse, gzip, json, sys
from pathlib import Path
from outline import ROOT
from global_replay import invoke

from global_solver_families import Index,_profile
from global_family_check import _erase,emit,identified
from global_math import CONFIGS
from global_conflicts import relevant
from global_closure import accepted
from global_solver_options import _options,_structure
from global_solver_trials import _solve,_audit
from global_ledger import require

DATA=ROOT/'data'/'historical-r-53365.json.gz'
EXPECTED={
 'original':(53276,36858,802618,22133,274689,21962,255773),
 'adopted':(53322,38897,847783,23533,292101,23365,272402),
 'joint':(53365,125972,2921683,72008,926465,23372,272455),
 'strict':(53400,905716,35726724,161768,2541496,57179,856369),
}
BEFORE_POLARITY={
 'original':(53296,136003,3521539,65004,898698,64792,841973),
 'adopted':(53340,145079,3753181,70315,973249,70089,913049),
 'joint':(53383,470825,12495927,227715,3201057,70163,913888),
 'strict':(53418,1743874,64435932,341351,5120230,118464,1679869),
}
VERSIONS={
 'historical-r-53365-v1':(71607,53760,2495,EXPECTED),
 'historical-t-53383-v1':(72019,53772,2504,BEFORE_POLARITY),
}

def _order(d,name,kind):
    # 旧 R 只留存前三个配置的整组及固定行。T 的整组原号就是图序号，
    # 再固定受诊者时，原号沿用固定输入行号，已被较小反证吸收的行留空。
    if d['format']=='historical-t-53383-v1' and kind=='groups':
        return range(BEFORE_POLARITY[name][1])
    return d['old_order'].get(name,{}).get(kind)

def read(path):
    with gzip.open(path,'rt',encoding='utf-8') as f:d=json.load(f)
    require(d['format'] in VERSIONS and set(d['profiles'])==set(CONFIGS),'历史程序不符')
    atoms,laws,where,_=VERSIONS[d['format']]
    early=d['format']=='historical-r-53365-v1'
    required=set(CONFIGS)-{'strict'} if early else set(CONFIGS)
    require(set(d['old_order'])==required and all(set(record)==(
        {'groups','fixed'} if early else {'fixed','patient'})
        for record in d['old_order'].values()),'历史编号目录不符')
    p=d['program']
    require(len(p['atoms'])==atoms and len(p['laws'])==laws and
            p['atoms'][where]==['scope','patient'],'原子、受诊者或规则数量不符')
    return d

def view(d,name):
    p=d['program']
    active=list(accepted(p['laws'],name))
    domain=sorted(relevant(p['laws'],active)[0])
    topic=VERSIONS[d['format']][2]
    require(topic in domain and -topic not in domain,'受诊者标记不符')
    return dict(citations={k:{'use':'parameter'}for k in d['parameters']},
        families=dict(profiles=d['profiles']),conflicts={name:dict(external=domain)},
        naming=dict(profiles={name:dict(active=active)}))

def diagram(d,name,kind):
    r=d['profiles'][name]
    if kind=='groups':return Index(r)
    return _erase(r,len(d['program']['atoms']),VERSIONS[d['format']][2] if kind=='patient' else None)

def origin(d,k):
    if k.startswith('link/'):return d['links'][k[5:]]
    if k.startswith('shared/'):return d['shared'][k[7:]]
    if k.startswith('chain/'):return k[6:].split('~')
    if k in ('norms','strict_order'):return []
    return [k.removeprefix('options/')]

def check(d,name):
    g=view(d,name)
    p=d['program']
    active=g['naming']['profiles'][name]['active']
    mask=1<<CONFIGS.index(name)
    for j in active:
        body,h,_,sites=p['laws'][j]
        require(body and all(0<abs(x)<len(p['atoms'])for x in body) and abs(h)<len(p['atoms']),'旧律编号越界')
        for k,b in sites.items():
            if b&mask:origin(d,k)
    # 本档只核原外给域，不附加跨列输入。
    choices,_,blocks=_options(p,name,active,None)
    _structure(dict(p,inputs=[]),active,choices,blocks)
    r=d['profiles'][name]
    require(_profile(g,p,name)==r,'重算的原始决策图与归档不符')
    totals=[len(active)]
    for kind in ('groups','fixed','patient'):
        index=diagram(d,name,kind)
        totals.extend((index.counts[index.root],index.deletions[index.root]))
        ids=_order(d,name,kind)
        if ids is not None and not isinstance(ids,range):
            require(sorted(i for i in ids if i is not None)==list(range(index.counts[index.root])),
                    '原编号映射非一一对应')
            if kind=='patient':
                fixed=diagram(d,name,'fixed')
                topic=VERSIONS[d['format']][2]
                ranks=_order(d,name,'fixed')
                require(len(ids)==len(ranks),'受诊者原号不齐')
                for i,r in enumerate(ids):
                    if r is not None:
                        require(index.rank([x for x in fixed.nth(ranks[i]) if x!=topic])==r,'受诊者原号错接')
        for n in (0,index.counts[index.root]-1):
            require(index.rank(index.nth(n))==n,'首尾查回失败')
            if kind=='groups':identified(g,p,name,index,n)
    require(tuple(totals)==VERSIONS[d['format']][3][name],(name,totals))
    print(name,'生效律、整组及撤项、固定及撤项、固定受诊者及撤项',*totals,flush=True)
    packet=emit(g,p,[name])
    log=invoke(['--run','ReplayFamilies.lean'],packet,1)
    require(f'已回放 {totals[1]} 组完整来源极小反证及 {totals[2]} 个逐删位置' in log,log)
    print(name,log,flush=True)

def inspect(d,name,kind,number,old,keys):
    g=view(d,name)
    p=d['program']
    index=diagram(d,name,kind)
    seq=_order(d,name,kind)
    if keys is not None:
        number=index.rank(keys)
        require(number is not None,'该集合不在此极小族中')
    if old:
        require(seq is not None,'该表未保留原行号，请按图的重算号检索')
        require(0<=number<len(seq),'原序号越界')
        number=seq[number]
        require(number is not None,'该固定输入在受诊者投影中已被吸收')
    row=index.nth(number)
    require(index.rank(row)==number,'图编号失配')
    result=dict(profile=name,kind=kind,rank=number,old_row=seq.index(number)if seq else None)
    if kind=='groups':
        result.update(identified(g,p,name,index,number))
        ids={j for _,js in result['selected']for j in js}
        enabled={k for k,js in result['selected']}
        labels={n:(ss,t)for n,js,ss,t in d['profiles'][name]['grouped']if n in enabled}
        result['group_sources']={}
        for k,js in result['selected']:
            if k in labels:result['group_sources'][k]=labels[k]
            else:
                j,=js
                names=[s.removeprefix('options/')for s,b in p['laws'][j][3].items()
                       if b&(1<<CONFIGS.index(name)) and s.removeprefix('options/')not in d['parameters']]
                others={s for n,jj,ss,t in d['profiles'][name]['grouped'] if j in jj for s in ss}
                names=[n for n in names if n not in others]
                require(len(names)==1,('单组来源不唯一',k,names))
                result['group_sources'][k]=[names,[]]
    else:
        if seq:row.sort(key=abs)
        given=[VERSIONS[d['format']][2]] if kind=='patient' else []
        cases=[row+given]+[row[:i]+row[i+1:]+given for i in range(len(row))]
        active=g['naming']['profiles'][name]['active']
        plan=_solve(p,active,cases,name)
        _audit(p,active,dict(plan,inputs=cases),name)
        require([z['input']for z in plan['bad']]==[0],'固定规则下撤项或反证失败')
        bad=plan['bad'][0]
        steps=bad['derivation']+[j for mode,j in bad['reason']if mode=='denial']
        result.update(keys=row,facts=cases[0],steps=steps,reasons=bad['reason'],
            releases=[dict(position=i,removed=x,input=cases[i+1],model=plan['model'][i+1])for i,x in enumerate(row)])
        ids=set(steps)
    mask=1<<CONFIGS.index(name)
    shown={abs(x)for x in result['facts']}
    result['laws']={}
    for j in sorted(ids):
        b,h,r,sites=p['laws'][j]
        result['laws'][j]=dict(body=b,head=h,role=r,active_sources={s:origin(d,s)for s,bits in sites.items()if bits&mask})
        shown.update(abs(x)for x in b+[h]if x)
    for release in result['releases']:shown.update(abs(x)for x in release['model'])
    result['atoms']={i:p['atoms'][i]for i in sorted(shown)}
    return result

def main():
    sys.setrecursionlimit(max(12000,sys.getrecursionlimit()))
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--data',type=Path,default=DATA,help='历史程序及决策图')
    parser.add_argument('--profile',choices=CONFIGS,help='配置，查询默认 joint，核验默认全部')
    parser.add_argument('--kind',choices=('groups','fixed','patient'),default='groups',help='整组、固定规则、再固定受诊者')
    which=parser.add_mutually_exclusive_group(required=True)
    which.add_argument('--check',action='store_true',help='重算决策图并调用 Lean 回放')
    which.add_argument('--rank',type=int,help='本图零基重算序号')
    which.add_argument('--old',type=int,help='原始零基行号，旧 R 只留原读、采用、联合的整组和固定输入')
    which.add_argument('--keys',nargs='+',type=int,help='按完整有符号开关集合反查')
    args=parser.parse_args()
    d=read(args.data)
    if args.check:
        for name in ([args.profile]if args.profile else CONFIGS):check(d,name)
    else:
        old=args.old is not None
        number=args.old if old else args.rank
        if number is not None and number<0:parser.error("位置必须是非负整数")
        if old and _order(d,args.profile or 'joint',args.kind) is None:
            parser.error("这类反例没有留存旧行号，可按归档图的 --rank 或 --keys 查询")
        if old:
            series=_order(d,args.profile or 'joint',args.kind)
            if number>=len(series) or series[number] is None:parser.error("旧行号不存在或已被较小反证吸收")
        report=inspect(d,args.profile or 'joint',args.kind,number,old,args.keys)
        print(json.dumps(report,ensure_ascii=False,indent=2))

if __name__=='__main__':main()
