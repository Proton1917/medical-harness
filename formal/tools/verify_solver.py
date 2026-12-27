"""将同一份病历分别交给 Rust 与独立原型，逐字段核对并交换证明证书。"""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT=Path(__file__).resolve().parents[2]
SOLVER=ROOT/"solver"
BINARY=SOLVER/"target/release/medical-harness"

def encode(v):
    return json.dumps(v,ensure_ascii=False,allow_nan=False,separators=(",",":")).encode()

def check(cond,*detail):
    if not cond:
        raise ValueError(detail)

def equal(a,b,at=""):
    if isinstance(a,tuple): a=list(a)
    if isinstance(b,tuple): b=list(b)
    check(type(a)==type(b),at,type(a),type(b))
    if isinstance(a,dict):
        check(a.keys()==b.keys(),at,'异键',a.keys()^b.keys())
        for k,v in a.items():
            equal(v,b[k],at+"/"+k)
    elif isinstance(a,list):
        check(len(a)==len(b),at,len(a),len(b))
        for i,(v,w) in enumerate(zip(a,b)):
            equal(v,w,at+"/"+str(i))
    elif a!=b:
        raise ValueError((at,str(a)[:120],str(b)[:120]))

def invoke(*args,data=None,reject=False):
    p=subprocess.run([str(BINARY),*args],cwd=ROOT,input=data,capture_output=True)
    if reject:
        check(p.returncode==1 and 'panicked' not in p.stderr.decode(),args[:2],p.returncode,p.stderr[:200])
        return
    check(p.returncode==0,args[:2],p.stderr.decode()[-800:])
    return json.loads(p.stdout)

class Pipe:
    def __enter__(self):
        self.proc=subprocess.Popen([str(BINARY),'--batch'],cwd=ROOT,stdin=subprocess.PIPE,stdout=subprocess.PIPE)
        return self
    def call(self,topic,q,**kwargs):
        self.proc.stdin.write(encode(dict(topic=topic,case=q,**kwargs))+b'\n')
        self.proc.stdin.flush()
        raw=self.proc.stdout.readline()
        check(raw,'批输入',topic,str(q)[:170])
        return json.loads(raw)
    def compare(self,topic,q,expected,*,verify=True,**opts):
        out=self.call(topic,q,**opts)
        expected=json.loads(encode(expected))
        equal(out,expected,topic)
        if verify:
            check(self.call(topic,q,verify=expected,**opts)=={'verified':True},topic)
        return out
    def __exit__(self,error,*_):
        self.proc.stdin.close()
        self.proc.stdout.close()
        code=self.proc.wait()
        if not error:
            check(code==0,code)


def primary():
    from application import engine,examples
    from apply_case import compact,trace
    examples_=examples.cases()
    check(invoke('--list')['设例']==list(examples_), '例表')
    with Pipe() as pipe:
        for k,q in examples_.items():
            equal(invoke('--input',k),q,k)
            expected=engine.solve(q)
            out=pipe.compare('application',q,expected)
            engine.verify(out)
            equal(invoke('--example',k,'--brief'),compact(expected),k)
            if k=='first':
                for target in ('Z13','W4G','头痛','SH05B.5@1'):
                    equal(invoke('--example',k,'--why',target),trace(expected,target),target)
            if k in ('switch-unsure','white-conflict'):
                check(invoke('--example',k,'--verify','-',data=encode(expected))['核对']=='通过',k)
                proc=subprocess.run([sys.executable,'-B','formal/tools/apply_case.py','--verify','-'],
                                    input=encode(out),cwd=ROOT,capture_output=True)
                check(proc.returncode==0 and json.loads(proc.stdout)['核对']=='通过',k)
            print(k, end=' ',flush=True)
        print('共',len(examples_),'例')
        for q in ({'facts':['头痛','!头痛']},{'facts':['头痛'],"options":['第七注须全证']},
                  {'facts':['恶风寒','!恶寒'],"options":['恶风寒含恶寒']},
                  {'facts':['渴甚','!口渴'],'compare':{'断开':['渴甚不接渴']}},
                  {'facts':[],"supplement":["noAction"]}):
            expected=engine.solve(q)
            out=pipe.compare('application',q,expected)
            engine.verify(out)
    last=invoke('--case',encode(q).decode(),'--why','noAction','--nth','627303')
    check(last['主读']['总组数']==627304,'大族按序')
    def mutate(data,path,value):
        node=data
        for t in path[:-1]:node=node[t]
        before=node[path[-1]]
        node[path[-1]]=value
        invoke('--verify','-',data=encode(data),reject=True)
        node[path[-1]]=before
    first=invoke('--example','first')
    base=['readings','主读']
    joint=base+['views','joint']
    for path,v in [(['record','facts'],[]),(base+['scheme','rules','Z13','any'],[['头痛']]),
            (joint+['certificate','roots',0],99999999),(joint+['models'],'1'),(joint+['common'],['SH195']),
            (joint+['answers','Z13','for'],[]),(joint+['supplements','Z13','family','root'],0),
            (joint+['supplements','W4G','count'],12)]:
        mutate(first,path,v)
    invoke('--case','{"facts":[],"facts":["头痛"]}',reject=True)
    invoke('application','--case','{"facts":["W4G"]}',reject=True)
    print('补全、冲突、极小补证及证书畸变拒绝通过',flush=True)

def inverse():
    from application import mapping, revision
    with Pipe() as pipe:
        for n,(q,answer) in enumerate(mapping.small(),1):
            pipe.compare('mapping',q,answer)
        for k,(q,answer) in enumerate(revision.cubes(),1):
            r=pipe.call('revision',q)
            equal(r['changes']['common']['minimal'],answer['common'])
            equal(r['changes']['possible']['minimal'],answer['possible'])
            for label,solutions in answer['by_world'].items():
                equal(r['changes']['by_world'][label]['minimal'],solutions)
            check(pipe.call('revision',q,verify=r)=={'verified':True},k)
        for by in ['whole','formula','method','signs']:
            q=dict(by=by,query=[])
            pipe.compare('mapping',q,mapping.query(q))
    print('反求映射',n,'个小表和四类全表，整方增删',k,'个真值问题',flush=True)


def patients():
    from application import examples
    import tempfile
    q=dict(facts=['头痛','腹痛','下利'],probe={'另见咳逆':['咳逆']},proposal=dict(members=['细辛']))
    with Pipe() as pipe:
        def solve(case):
            out=pipe.call('patient',case)
            check(pipe.call('patient',case,verify=out)=={'verified':True},case)
            return out
        r=solve(q)
        f=r['ingredients']['solutions']['exact']['answer']['common']
        check(f['all_count']=='60' and f['count']==4 and f['size']==2,'三项药组')
        check(r['scope']['selection']['common']['all_count']=='32','新增要求')
        check(r['scope']['selection']['common']['shortest']==[['细辛','黄连']],'跨状态共同最短组')
        check(r['proposal']['repair']['answer']['one']['added']==['黄连'],'修补')
        check(len(r['scope']['initial_classes']['answer']['classes'])==2,'追加读数不能合并')
        r['proposal']['repair']['answer']['one']['added']=[]
        invoke('patient','--verify','-',data=encode(r),reject=True)
        for i in range(60):
            out=pipe.call('synthesis',dict(facts=q['facts'],inspect=dict(index=i)))
            check(out['inspection']['accepted'] and int(out['inspection']['index'])==i,'按号回读')
        w=dict(facts=['舌白脘闷','寒起四末','渴喜热饮'])
        d=solve(w)
        check(d['plans']['versions']['WB/884']['status']=='有据','湿蕴')
        check(not solve(dict(w,transfer=[]))['plans']['versions'],'撤对应')
        for t in w['facts']:
            check(not solve(dict(facts=[u for u in w['facts'] if u!=t]))['plans']['versions'],'撤观察')
        c=solve(dict(facts=['太阳病','下后','脉促','胸满','微寒']))
        check(len(c['plans']['versions'])==2 and c['plans']['combination'] is None,'原方与变方误合')
        mix=solve(dict(facts=w['facts']+['太阳病','下后','脉促','胸满']))
        check(len(mix['plans']['combination']['answer']['choices'])==1,'并见试合')
        s=solve(dict(facts=['小脉','络脉赤','病势微']))
        check(len(s['ingredients']['direct']['joint'])==87 and len(s['ingredients']['principles']['joint'])==16,'性味')
        cold=solve(dict(facts=['口渴'],preparations={'竹叶的根':['作汤']}))
        check(cold['ingredients']['solutions']['exact']['single']==['竹叶的根'],'主附')
        check(solve(dict(facts=['头痛','!头痛']))['status']=='相抵','相抵')
        solve(dict(facts=['咳'],direction={'sources':['history']}))
        for name,case in examples.cases().items():
            row=solve(case)
            if name=='first':equal(row['record']['facts'],['头痛','身热','汗出'])
            if name=='switch-unsure':
                check('改用银翘散' in row['transition']['result']['robust'] and
                      '减银翘散之制' not in row['transition']['result']['robust'],'未定减制')
    with tempfile.TemporaryDirectory(dir=os.environ['TMPDIR']) as work:
        location=Path(work)/'patient.json'
        table=json.loads((SOLVER/'data/patient.json').read_text(encoding='utf8'))
        table['transfer']=[]
        location.write_bytes(encode(table))
        changed=invoke('patient','--config',work,'--case',encode(w).decode(),'--brief')
        check(not changed['制本'],'未按运行目录读入')
    print('同一病历推导、作用替代、补证、改方、审查、全解索引、复察及换表通过',flush=True)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--skip-build',action='store_true')
    p.add_argument('--group',choices=['all','primary','relations','inverse','patients','catalog'],default='all')
    p.add_argument('--replay',action='store_true',help='另走逐题遮蔽及完整方向统计')
    args=p.parse_args()
    work=ROOT/'formal/.lake/application'
    work.mkdir(exist_ok=True,parents=True)
    os.environ.update(TMPDIR=str(work),TMPPREFIX=str(work/'zsh'),PYTHONDONTWRITEBYTECODE='1')
    if not args.skip_build:
        for cmd in (['test','--locked'],['build','--release','--locked']):
            subprocess.run([str(SOLVER/'cargo.sh'),*cmd],cwd=ROOT,check=True)
    for group in ('primary','inverse','patients','relations','catalog'):
        if args.group not in ('all',group):continue
        if group=='primary':primary()
        elif group=='patients':patients()
        elif group=='inverse':inverse()
        else:subprocess.run([sys.executable,'-B','-m','application.cross_'+group],
                            cwd=ROOT,check=True,env={**os.environ,'PYTHONPATH':'formal/tools'})
    if args.replay:
        for name,op in [('interaction','--cross'),('optimum','--check'),('directions','--rust'),
                        ('projection_test','--replay'),('revision','--replay'),('angle_cases','--replay'),
                        ('angles','--replay'),('extrapolate','--replay')]:
            subprocess.run([sys.executable,'-B',str(ROOT/'formal/tools/application'/(name+'.py')),op],
                           cwd=ROOT,check=True)


if __name__=='__main__':
    main()
