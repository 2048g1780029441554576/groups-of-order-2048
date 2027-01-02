"""Generate positive compositions, then assign a solver to each survivor."""
from pathlib import Path
from profiles import profile
import csv
def name(p):return ','.join(map(str,p))
def code(p):
    assert max(p)<10
    return ''.join(map(str,p))
def read_checks():
    with open('checks.csv') as f:
        assert next(f).strip()=='profile;count'
        out={}
        for k,v in csv.reader(f,delimiter=';'):
            p=tuple(map(int,k.split(',')))
            assert p not in out and sum(p)<12 and int(v)>=0
            out[p]=int(v)
    assert set(out)=={p for i in range(1,12) for p in profile(i)}
    return out

def route(p):
    """Every profile has exactly one main method, chosen from the dimensions only."""
    if len(p)<=2 or p[1]==1:return 'base'
    d,e,h=p[:3]
    if len(p)==3:return 'line' if h==1 else 'graph'
    if d>2 and len(p)==4:return 'sym' if h==1 else 'four'
    return 'fast' if d>2 and h==1 else 'symbolic'

def second(p):
    """An alternative method, used by --cross."""
    if len(p)<5 or p[0]==2 or p[1]==1:return None
    return 'symbolic' if p[2]==1 else 'fast'

def initialise(rows):
    """Write the work lists read by the C++ programs. '-' means: no expected value."""
    from klasse2_birkhoff import types,centralizer
    from math import prod
    import zentral
    p=Path('work')
    for filename,test,fmt in [
        ('plan',lambda x:len(x)>=4 and x[1]>=2,code),
        ('k3_plan',lambda x:len(x)==3 and min(x[1:3])>=2,lambda x:' '.join(map(str,x))),
        ('eins_plan',lambda x:route(x)=='line',lambda x:' '.join(map(str,x[:2])))]:
        with (p/filename).open('w') as f:
            for x in rows:
                if test(x):print(fmt(x),'-',file=f)
    with (p/'module').open('w') as f:
        for h in range(1,8):
            for t in types(h):
                print(h,centralizer(t),len(t),*(x for pol,lam in t for x in (pol,len(lam),*lam)),file=f)
    with (p/'k3_gl').open('w') as f:
        for d in range(9):
            g=prod(2**d-2**i for i in range(d))
            mass=0
            for t in zentral.types(d):
                o=zentral.centralizer(t)
                assert g%o==0
                print(d,g//o,*zentral.matrix(t)[0],file=f)
                mass+=g//o
            assert mass==g
