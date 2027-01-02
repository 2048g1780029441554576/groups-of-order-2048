#!/usr/bin/env python3
"""Count the groups of order 2048 from source, one number per profile."""
import argparse,os,shutil,sys,time
from collections import defaultdict
from pathlib import Path
sys.dont_write_bytecode=True
os.chdir(Path(__file__).resolve().parent)
sys.path.insert(0,str(Path('src').resolve()))
from engine import write,Scheduler,W,L,B,WINDOWS
from plan import read_checks,profile,route,code,name,initialise,second

KERNELS={'orbits':'parents/orbits','graph':'core/k3_eltern','sym':'pc/sym','pc':'pc/anbau'}

CXX=os.environ.get('CXX','g++')

def binary(k):return B/(k+('.exe' if WINDOWS else ''))

def compile_cmd(k):
    opt='-Og' if k=='sym' else '-O1'
    # On Windows, GCC does not align the stack for AVX. A static program needs no extra DLLs.
    extra=['-mno-avx','-static','-Wl,--stack,67108864'] if WINDOWS else []
    return [CXX,'-std=c++20',opt,'-fno-exceptions','-march=native','-fopenmp',
            '-fno-strict-aliasing',*extra,f'src/{KERNELS[k]}.cpp','-o',binary(k)]

def parent_counts(s,key,threads,d):
    # Keep only the number of orbits before filtering for prolongations.
    # In check mode we can compare this with an independent Burnside sum.
    _,err=s.call(key,[binary('orbits'),d],threads)
    counts={}
    for line in err.read_text().splitlines():
        if line.startswith('polar '):continue
        dim,e,_,number,retained,mass,_=line.split()
        assert int(dim)==d and e not in counts and 0<int(retained)<=int(number)<=int(mass)
        counts[e]=int(number)
    assert set(map(int,counts))==set(range(2,min(d*(d+1)//2,9-d)+1))
    return counts

def prepare(s,rows):
    """Compile, generate parent orbits and compress stabilizer sums."""
    py=[sys.executable,'-B']
    def cmd(key,argv,deps=(),*,out=None,pri=50):
        s.register(key,lambda k,t:s.call(k,argv,t,out=out) and None,deps,1,pri)
    for k in KERNELS:
        cmd('cc-'+k,compile_cmd(k),pri=99 if k=='orbits' else 80 if k in ('pc','graph') else 60)
    s.register('plans',lambda k,t:initialise(rows),(),1,95)
    cmd('gl10',py+['src/gl.py','10'],out=W/'e_gl')
    cmd('gl8',py+['src/gl.py','8'],out=W/'gl')
    for d in range(2,8):
        k=f'parents-{d}'
        s.register(k,lambda k,t,d=d:parent_counts(s,k,t,d),
                   ['cc-orbits'],4 if d in (5,6) and s.threads>=8 else 1,98 if d==5 else 97)
        cmd(f'classes-{d}',[binary('orbits'),d,'classes'],[k,'plans'],out=W/f'c{d}',pri=98)

def count(s,rows,route=route,stage='count-'):
    """Register the counting jobs. Return {profile: job}."""
    groups=defaultdict(list);where={}
    for p in rows:
        m=route(p)
        groups[m,'' if m=='base' else name(p).replace(',','_') if m in ('line','sym') else code(p)[:2]].append(p)
    def one(err,tag):
        a=[x.split() for x in err.read_text().splitlines() if x.startswith(tag+' ')]
        assert len(a)==1,(err,tag)
        return a[0]
    for (m,g),pp in groups.items():
        key=stage+m+('-'+g if g else '')
        p=pp[0];env={};need=['plans']
        if m=='base':args=[sys.executable,'-B','src/simple.py',min(map(sum,pp)),max(map(sum,pp))]
        else:
            exe={'fast':'pc','symbolic':'pc','four':'pc','line':'sym'}.get(m,m)
            need.append('cc-'+exe);d,e=p[:2]
            if m=='line':args=[binary(exe),f'{d},{e}',1];need.append('gl10')
            elif m=='sym':
                args=[binary(exe),d,e,1];need.append('gl8')
            else:
                need.append(f'classes-{d}')
                env['DIMS']=g
                args=[binary(exe),{'graph':'k3_graph_','four':'four_'}.get(m,'hoch_'+m+'_'),' '.join(map(code,pp))]
        # The contribution from a cyclic third term of the series is
        # independent of the number of trailing ones, from two onwards.
        cyclic=m=='fast' and stage=='count-'
        if cyclic:env['CHAINS']='1'
        mod=None
        if cyclic or m=='sym':
            assert all(p[0]>=3 and p[1]>=2 and max(p[2:])==1 for p in pp)
            mod=f'module-{d}{e}';need.append(mod)
            def module(k,t,d=d,e=e):
                a=one(s.call(k,[binary('sym'),d,e,1,'module'])[1],'Modul')
                assert list(map(int,a[1:3]))==[d,e]
                return int(a[3])
            if mod not in s.jobs:s.register(mod,module,['cc-sym','gl8'],priority=83)
        def run(k,t,m=m,pp=pp,args=args,env=env,mod=mod):
            out,err=s.call(k,args,t,env);z=[l.split() for l in out.read_text().splitlines() if l]
            if m=='base':r={tuple(map(int,a.split(','))):int(v) for a,v in z}
            elif m in ('line','sym'):
                a=one(err,'Summe' if m=='line' else 'Symp')
                assert tuple(map(int,a[1:3]))==pp[0][:2]
                r={pp[0]:int(a[3])+(s.result['module-'+code(pp[0])[:2]] if m=='sym' else 0)}
            else:
                r={tuple(map(int,a[0])):int(a[1]) for a in z}
                assert len(r)==len(z)
                if m in ('fast','symbolic'):assert all(a[3]==a[4] for a in z)   # all parents visited
                if m=='four':
                    for a in z:
                        with (W/f'four_{a[0]}.parents').open() as f:assert sum(int(l.split()[1]) for l in f)==int(a[1])
            if mod and m=='fast':
                r={p:x+s.result[mod] for p,x in r.items()}
            assert set(r)==set(pp) and min(r.values())>=0,(k,set(pp)^set(r))
            return {name(p):v for p,v in r.items()}
        nt=3 if m in ('graph','four','fast','symbolic') and g in ('43','53','44','54','45','34','33') else 1
        # Start the longest individual jobs early on parallel runs.
        heavy=(m,g) in {('graph','54'),('four','44'),('four','53'),('symbolic','34'),
                        ('symbolic','43'),('fast','42'),('fast','52')}
        priority=85 if heavy else 70 if g in ('53','44','43') else 45
        s.register(key,run,need,nt if s.threads>=8 else 1,priority)
        for p in pp:where[p]=key
    return where

def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('-j','--threads',type=int,default=min(8,os.cpu_count() or 1))
    a.add_argument('--check',action='store_true',help='also count the orders 2 to 1024 and compare with the known numbers')
    a.add_argument('--cross',action='store_true',help='count the longer profiles by a second method as well')
    a=a.parse_args()
    if a.threads<1:sys.exit('need at least one thread')
    if not shutil.which(CXX):sys.exit('No C++ compiler found. Install g++ (see README.md) or set CXX to its name.')
    # Every run starts from nothing.
    for p in (B,W,L):shutil.rmtree(p,ignore_errors=True);p.mkdir()
    rows=[p for n in (range(1,12) if a.check else [11]) for p in profile(n)]
    s=Scheduler(a.threads);prepare(s,rows);where=count(s,rows)
    again=count(s,[p for p in rows if second(p)],second,'cross-') if a.cross else {}
    need=set();todo=[*where.values(),*again.values()]
    while todo:
        k=todo.pop()
        if k not in need:need.add(k);todo+=s.jobs[k][1]
    s.jobs={k:v for k,v in s.jobs.items() if k in need}
    s.run()
    val={p:s.result[k][name(p)] for p,k in where.items()}
    if a.check:
        pairs={(d,int(e)):v for d in range(2,8) for e,v in s.result[f'parents-{d}'].items()}
        for p,v in pairs.items():assert val[p]==v,('parent census disagrees with Burnside',p)
        print(len(pairs),'parent orbit counts agree with Burnside')
    for p,k in again.items():assert s.result[k][name(p)]==val[p],('methods disagree',p)
    if again:print(len(again),'profiles counted by two methods, no difference')
    # Read the reference table only after both computations are finished.
    ref=read_checks()
    for n in sorted({sum(p) for p in rows}):
        q=[p for p in rows if sum(p)==n];bad=[p for p in q if val[p]!=ref[p]]
        print(f'order {2**n}: {sum(val[p] for p in q):,} groups, {len(q)} profiles,','all agree with checks.csv' if not bad else f'DIFFERENT {bad}')
        if bad:sys.exit(1)
    write(Path('profiles.csv'),'profile;groups;method\n'+''.join(f'{name(p)};{val[p]};{route(p)}\n' for p in rows if sum(p)==11))
    print('seconds',round(time.monotonic()-s.started,1))
if __name__=='__main__':main()
