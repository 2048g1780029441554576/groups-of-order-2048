"""Uniform sampling of isomorphism classes with exactly three layers."""
from functools import cache, lru_cache
from collections import defaultdict
from itertools import combinations, groupby
from .setup import cache as folder, run
from .two_layers import b, Choice, check, div, embeddings, targets, subspace, kernel, pc


@cache
def lines():
    buckets = defaultdict(lambda:defaultdict(list))
    for line in (folder()/"tables/line").read_text().splitlines():
        d,e,r,tag,order,w,g,a,v = line.split()
        bucket = buckets[int(d),int(e),1][int(r),tag,int(order)]
        bucket.append(((int(r),tag,int(g),int(a),int(v)),int(v)*int(w)))
    def build(group):
        for (_,_,order),pairs in group.items():
            choices = Choice(pairs)
            yield choices,div(choices.total,order)
    return {p:Choice(build(group)) for p,group in buckets.items()}


def parent_groups(path,h):
    with path.open() as f:
        rows = (tuple(map(int,line.split())) for line in f)
        for (k,i,order),part in groupby(rows,lambda row:row[:3]):
            if k!=h:
                continue
            cl = Choice(((i,mat,v),w*v) for _,_,_,mat,v,w in part)
            yield cl,div(cl.total,order)


@lru_cache(maxsize=3)
def choices(d,e,h):
    if h==1:
        return lines()[d,e,h]
    return Choice(parent_groups(folder()/f"tables/g{d}{e}",h))


def cols(num,d):
    return tuple((num>>(d*i)) & ((1<<d)-1) for i in range(d))


def transpose(mat,n):
    return tuple(sum(((v>>i)&1)<<j for j,v in enumerate(mat)) for i in range(n))


def solve(mat,target):
    """One solution for the given columns and a basis of the homogeneous kernel."""
    pivots,ker={},[]
    for i, v in enumerate(mat):
        x=1<<i
        while v:
            j=v.bit_length()
            if j not in pivots:
                pivots[j]=v,x
                break
            w,y=pivots[j]
            v^=w
            x^=y
        else:
            ker.append(x)
    sol=0
    while target:
        j=target.bit_length()
        if j not in pivots:
            return None
        w,y=pivots[j]
        target^=w
        sol^=y
    return sol,ker


def uniform(solution,rng):
    x,ker=solution
    return x^b.act(ker,rng.getrandbits(len(ker)))


def quotient(mat,space):
    """Standard complement and matrix on the quotient by an invariant space."""
    pivots={}
    for x in space:
        while x:
            j=x.bit_length()-1
            if j not in pivots:
                pivots[j]=x
                break
            x^=pivots[j]
    axes=[i for i in range(len(mat)) if i not in pivots]
    lift=tuple(1<<j for j in axes)
    def proj(x):
        for j in sorted(pivots,reverse=True):
            if (x>>j)&1:
                x^=pivots[j]
        return sum(((x>>j)&1)<<i for i,j in enumerate(axes))
    check(not any(proj(b.act(mat,x)) for x in space))
    return lift, tuple(proj(mat[j]) for j in axes)


@lru_cache(maxsize=4096)
def invariant(mat,k):
    shapes={f:b.shape(mat,f,k) for f in b.irreducibles(k)}
    return Choice((u,div(embeddings(shapes,u),aut)) for u,aut in targets(k))


# ----- Last layer of dimension one -----
@cache
def support(d,r,tag):
    bdim=r-int(tag=="P")
    index={(i,i):i for i in range(d)}
    for t,(i,j) in enumerate(combinations(range(d),2),d):
        index[i,j]=index[j,i]=t
    jspace=[]
    coupling=0
    for l in range(r):
        eps=int((tag=="P" and l==bdim) or (tag=="G" and l==0))
        u=(1<<l) if l<bdim else 0
        coupling|=(u|(eps<<d))<<(l*(d+1))
        for i in range(d):
            jspace.append(((1<<index[l,i]) if u else 0)^(eps<<i))
    return coupling,tuple(jspace)


@lru_cache(maxsize=4096)
def line_action(d,r,tag,g):
    mat=b.symmetric(transpose(cols(g,d),d))
    coupling,jspace=support(d,r,tag)
    diff=tuple(v^(1<<i) for i,v in enumerate(mat))
    H=jspace+diff
    return mat,coupling,jspace,diff,H,b.rank(H)


# For small orders, remember the intervals of weighted solutions already visited.
leaves={}
def leaf(key,count,rng):
    index=rng.randrange(count)
    if (key,index) in leaves:
        return leaves[key,index]
    size,rem,*forms=map(int,run("three_line",*key,index).split())
    check(0<=rem<size<=count and 0<=index-rem<=count-size)
    if sum(key[:2])<=6 and size<=4096:
        for i in range(index-rem,index-rem+size):
            leaves[key,i]=forms
    return forms


def line(d,e,rep,rng):
    r,tag,g,a,count=rep
    first=leaf((d,e,r,tag,g,a),count,rng)
    mat,coupling,J,diff,H,rankH=line_action(d,r,tag,g)
    check(b.rank(first)==r and b.rank([*first,*J])==b.rank(J))
    lift,ind=quotient(mat,first)
    extensions=invariant(ind,e-r)
    check(extensions.total>0)
    while True:
        u=subspace(ind,extensions.draw(rng),rng)
        forms=first+[b.act(lift,v) for v in u]
        excess=b.rank([*H,*forms])-rankH
        if not rng.getrandbits(excess):
            break
    # Fixed point in the quotient itself, not in the dual annihilator.
    ell=uniform((0,kernel((*diff,*J,*forms))),rng)&((1<<len(mat))-1)
    check(b.rank([*J,*forms,b.act(diff,ell)])==b.rank([*J,*forms]))
    if tag=="G":
        # The central carry of (x_1 x_j)^2 for j > b.
        ell^=first[0] & ((1<<d)-(1<<r))
    return forms,[coupling],[ell]


# ----- Last layer of larger dimension -----
@lru_cache(maxsize=3)
def parent_lines(d,e):
    return (folder()/f"tables/p{d}{e}").read_bytes().splitlines()


def parent(d,e,number):
    """The quadratic forms of a parent. Each line is: number, kernel dimension, group order, forms."""
    row=tuple(map(int,parent_lines(d,e)[number-1].split()))
    check(row[0]==number and len(row)==e+3)
    return row[3:]


def spaces(t,h):
    """Reduced bases, the pivot is the lowest bit that is set."""
    for piv in combinations(range(t),h):
        free=[(i,1<<j) for i,l in enumerate(piv) for j in range(l+1,t) if j not in piv]
        for x in range(1<<len(free)):
            rows=[1<<l for l in piv]
            for k in b.bits(x):
                i,mask=free[k]
                rows[i]|=mask
            yield rows


class Graph:
    def __init__(self,d,e,h,forms,g,count):
        self.d,self.e,self.h=d,e,h
        self.forms=forms
        lines=run("three_coupled",d,h,g,*forms).splitlines()
        self.K,self.sel,self.A,self.T,self.C,*self.J=[tuple(map(int,s.split())) for s in lines]
        self.f,self.t=len(self.A),len(self.T)
        check(len(self.K)==self.t==len(self.J) and len(self.sel)==self.f)
        self.options=None
        self.direct=False
        if b.gaussian(self.t,h,2)<=4096:
            self.options=Choice((data,data[0]) for u in spaces(self.t,h)
                              if (data:=self.fibre(u)) is not None)
            check(self.options.total==count,(d,e,h),forms,g,count,self.options.total)
        else:
            self.types=invariant(self.T,h)
            # For a fixed coupling there are at most 2^(hf) fixed classes in the fibre.
            upper=self.types.total << (h*self.f)
            check(0<count<=upper)
            if upper>1024*count:
                self.direct=True
                self.g,self.count=g,count

    def select(self,index):
        u=list(map(int,run("three_coupled",self.d,self.h,self.g,"select",
                           index,self.count,*self.forms).split()))
        check(len(u)==b.rank(u)==self.h)
        data=self.fibre(u)
        check(data is not None)
        return data

    def fibre(self,u):
        """Fixed point equation on F^h, with d*e shared variables for changes of generators."""
        h,f=self.h,self.f
        tu=b.compose(self.T,u)
        action=[]
        for x in tu:
            sol=solve(u,x)
            if sol is None:
                return None
            action.append(sol[0])
        tr=transpose(action,h)
        def pack(row):
            return sum(x<<(i*f) for i,x in enumerate(row))
        rhs=pack(b.compose(self.C,u))
        mat=[(self.A[j]<<(i*f)) ^ pack((1<<j if (tr[i]>>k)&1 else 0)
                                        for k in range(h))
             for i in range(h) for j in range(f)]
        for col in zip(*self.J):
            mat.append(pack(b.compose(col,tu)))
        sol=solve(mat,rhs)
        if sol is None:
            return None
        return 1<<(len(sol[1])-self.d*self.e),u,sol

    def draw(self,rng):
        if self.options is not None:
            _,u,sol=self.options.draw(rng)
        elif self.direct:
            _,u,sol=self.select(rng.randrange(self.count))
        else:
            while True:
                u=subspace(self.T,self.types.draw(rng),rng)
                data=self.fibre(u)
                if data and rng.getrandbits(self.h*self.f)<data[0]:
                    _,u,sol=data
                    break
        value=uniform(sol,rng)
        lift=tuple(1<<i for i in self.sel)
        ell=[b.act(lift,(value>>(i*self.f))&((1<<self.f)-1)) for i in range(self.h)]
        return self.forms,list(b.compose(self.K,u)),ell


@lru_cache(maxsize=512)
def graph(d,e,h,rep):
    i,g,count=rep
    return Graph(d,e,h,parent(d,e,i),g,count)


def sample(profile,rng):
    d,e,h=profile
    table=choices(d,e,h)
    rep=table.draw(rng).draw(rng)
    result=line(d,e,rep,rng) if h==1 else graph(d,e,h,rep).draw(rng)
    return presentation(profile,result)


def presentation(profile,result):
    d,e,h=profile
    forms,couplings,ell=result
    check(len(forms)==b.rank(forms)==e and len(ell)==h==len(couplings)==b.rank(couplings))
    rel=pc(d,forms)
    # Extra bits in the powers and commutators of the first layer.
    for j,v in enumerate(ell):
        for i in b.bits(v):
            rel[i]|=1<<(e+j)
    # For each w: [w,x_1],...,[w,x_d], w^2.
    extra=transpose(couplings,(d+1)*e)
    return [d,e,h,rel,list(extra)]
