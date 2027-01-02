// Complete descendant tree of the 2-groups above a parent [d,e].
// Node: a group as a PC presentation with generators of its automorphism group.
// Children: orbits of the automorphism group on the allowable subspaces of the
// dual of the 2-multiplicator. All computations are exact, over F_2 and the integers.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <map>
#include <random>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>
#include "bits.hpp"
#include <omp.h>
using namespace std;
static inline uint64_t scatter(uint64_t x,uint64_t mask){
#if defined(__BMI2__) && defined(__x86_64__)
    return __builtin_ia32_pdep_di(x,mask);
#else
    uint64_t z=0;for(;mask;mask&=mask-1,x>>=1)if(x&1)z|=mask&-mask;
    return z;
#endif
}
using u16=uint16_t; using u32=uint32_t; using u64=uint64_t; using U=unsigned __int128;
#define CHECK(x) do{if(!(x)){fprintf(stderr,"error in line %d: %s\n",__LINE__,#x);abort();}}while(0)
static inline int low(u64 x){return __builtin_ctzll(x);}
static inline int par(u64 x){return __builtin_parityll(x);}
const int MAXN=11;

// ---------- PC groups ----------
// Bits 0..m-1: generators in normal form, higher bits: central tails of order 2.
struct Grp{
    int d=0,m=0,c=0;                 // number of generators, log2 of the order, number of layers
    int st[MAXN+2]{};                // layer l (1..c) occupies st[l-1]..st[l]-1
    int lay[MAXN+1]{};
    u64 pw[MAXN+1]{},cm[MAXN+1][MAXN+1]{}; // x_i^2, [x_j,x_i] for j>i with x_j x_i = x_i x_j c
    u32 nc[MAXN+1]{};
    unsigned char dj[MAXN+1]{},di[MAXN+1]{}; // definition of the k-th generator (j==i: square)
    u64 H=0;
    void finish(){
        H=(1ULL<<m)-1;
        for(int i=0;i<m;i++){nc[i]=0;for(int j=i+1;j<m;j++)if(cm[j][i])nc[i]|=1u<<j;}
    }
    u64 mg(u64 x,int i)const{
        u64 hi=(x&H)>>(i+1)<<(i+1);
        bool has=x>>i&1;
        if(!(hi&nc[i])){
            if(!has)return x|1ULL<<i;
            x^=1ULL<<i;
            if(!pw[i])return x;
            return (x^hi)^mul(pw[i],hi);
        }
        u64 acc=has?pw[i]:0;
        x^=hi;x^=1ULL<<i;
        for(;hi;hi&=hi-1){int j=low(hi);acc=mg(acc,j);if(cm[j][i])acc=mul(acc,cm[j][i]);}
        return x^acc;
    }
    u64 mul(u64 a,u64 b)const{
        u64 h=b&H;a^=b^h;
        for(;h;h&=h-1)a=mg(a,low(h));
        return a;
    }
    u64 ldiv(u64 a,u64 b)const{      // c with a*c=b
        u64 c=0,z;
        while((z=(a^b)&H)){int i=low(z);a=mg(a,i);c|=1ULL<<i;}
        return c^a^b;
    }
};
struct Auto{u16 im[MAXN];};           // images of all PC generators
template<class T> void complete(const Grp& G,T* y){ // images of the later generators from their definitions
    for(int k=G.d;k<G.m;k++){
        int j=G.dj[k],i=G.di[k];
        y[k]=i==j?G.mul(y[j],y[j]):G.ldiv(G.mul(y[i],y[j]),G.mul(y[j],y[i]));
    }
}
u64 ap(const Grp& G,const Auto& a,u64 x){
    u64 r=0;for(;x;x&=x-1)r=G.mul(r,a.im[low(x)]);return r;
}
Auto ident(const Grp& G){Auto a{};for(int i=0;i<G.m;i++)a.im[i]=1<<i;return a;}
Auto comp(const Grp& G,const Auto& a,const Auto& b){ // x -> a(b(x))
    Auto r{};
    for(int i=0;i<G.d;i++)r.im[i]=ap(G,a,b.im[i]);
    complete(G,r.im);return r;
}
Auto inverse(const Grp& G,const Auto& a){
    u64 y[MAXN]{},im[MAXN]{};bool has[MAXN]{};
    for(int k=0;k<G.m;k++){
        u64 p=1ULL<<k,v=a.im[k];
        for(;;){
            CHECK(v);int b=low(v);
            if(!has[b]){has[b]=true;y[b]=p;im[b]=v;break;}
            v=G.ldiv(im[b],v);p=G.ldiv(y[b],p);
        }
    }
    Auto r{};
    for(int i=0;i<G.d;i++){
        u64 v=1ULL<<i,p=0;
        while(v){int b=low(v);p=G.mul(p,y[b]);v=G.ldiv(im[b],v);}
        r.im[i]=p;
    }
    complete(G,r.im);return r;
}

// ---------- Automorphism groups ----------
// Strong generators: S acts on V (level = number of fixed basis vectors),
// K is trivial on V, in echelon form by layers. Hom(V, last layer) is
// always fully contained and is not stored.
struct Aut{
    vector<Auto> S,K;vector<int> lev;
    u64 sord=1;int kdim=0;           // order on V, log2 of the kernel without the last layer
};
struct Chain{
    const Grp& G;int d,N;
    vector<Auto> S;vector<int> lev;
    struct Level{vector<int> idx;vector<Auto> t,ti;};
    vector<Level> L;
    vector<Auto> K,Ki;vector<pair<int,int>> piv; // (layer, position)
    map<pair<int,int>,int> kp;
    Chain(const Grp& g):G(g),d(g.d),N(1<<g.d),L(g.d){for(int i=0;i<d;i++)orbit(i);}
    void orbit(int i){
        auto& l=L[i];
        if(l.idx.empty()){l.idx.assign(N,-1);l.t={ident(G)};l.ti=l.t;l.idx[1<<i]=0;}
        // The transversal so far stays valid, only extend it.
        for(size_t a=0;a<l.t.size();a++)for(size_t s=0;s<S.size();s++)if(lev[s]>=i){
            int v=l.t[a].im[i]&(N-1),w=0;
            for(int x=v;x;x&=x-1)w^=S[s].im[low(x)]&(N-1);
            if(l.idx[w]<0){
                l.idx[w]=l.t.size();
                Auto n=comp(G,S[s],l.t[a]);
                l.ti.push_back(inverse(G,n));l.t.push_back(n);
            }
        }
    }
    bool isId(const Auto& a)const{for(int i=0;i<d;i++)if(a.im[i]!=(1<<i))return false;return true;}
    bool lead(const Auto& a,int& l,int& p)const{
        l=99;
        for(int i=0;i<d;i++){int k=a.im[i]^(1<<i);if(k)l=min(l,G.lay[low(k)]);}
        if(l==99)return false;
        int s=G.st[l-1],w=G.st[l]-s;
        for(int i=0;i<d;i++){int k=(a.im[i]^(1<<i))>>s&((1<<w)-1);if(k){p=i*w+low(k);return true;}}
        CHECK(false);return false;
    }
    bool has(const Auto& a,int l,int p)const{
        int s=G.st[l-1],w=G.st[l]-s;return a.im[p/w]>>(s+p%w)&1;
    }
    bool insert(Auto a){
        for(int i=0;i<d;i++){
            int v=a.im[i]&(N-1),k=L[i].idx[v];
            if(k<0){
                S.push_back(a);lev.push_back(i);
                for(int j=0;j<=i;j++)orbit(j);
                return true;
            }
            if(k)a=comp(G,L[i].ti[k],a);
        }
        int l,p;
        while(lead(a,l,p)){
            auto it=kp.find({l,p});
            if(it==kp.end()){kp[{l,p}]=K.size();K.push_back(a);Ki.push_back(inverse(G,a));piv.push_back({l,p});return true;}
            a=comp(G,Ki[it->second],a);
        }
        return false;
    }
    u64 sord()const{u64 o=1;for(auto& l:L)o*=l.t.size();return o;}
    U order()const{return U(sord())<<K.size();}
    Auto random(mt19937_64& r)const{
        Auto a=ident(G);
        for(int i=0;i<d;i++)if(L[i].t.size()>1)a=comp(G,a,L[i].t[r()%L[i].t.size()]);
        for(auto& k:K)if(r()&1)a=comp(G,a,k);
        return a;
    }
};
Chain chainOf(const Grp& G,const Aut& A){ // without the last layer
    Chain C(G);C.S=A.S;C.lev=A.lev;
    for(int i=0;i<G.d;i++)C.orbit(i);
    for(auto& k:A.K)CHECK(C.insert(k));
    CHECK(C.sord()==A.sord&&int(C.K.size())==A.kdim);
    return C;
}

// ---------- Covering group ----------
struct Cover{
    Grp W;int T=0,q=0,nu=0;
    unsigned char tj[64],ti[64];
    u64 f[64];int pos[64];           // basis of the dual, first nu elements with columns in N
};
void cover(const Grp& G,Cover& C){
    Grp& W=C.W;W=G;int m=G.m,T=0;u64 isN=0;
    bool isdef[MAXN+1][MAXN+1]{};
    for(int k=G.d;k<m;k++)isdef[G.dj[k]][G.di[k]]=true;
    for(int j=0;j<m;j++)for(int i=0;i<=j;i++){
        if(isdef[j][i])continue;
        int w=i==j?G.lay[j]+1:G.lay[j]+G.lay[i];
        if(w>G.c+1)continue;         // [P_i,P_j] <= P_{i+j}
        CHECK(m+T<64);
        (i==j?W.pw[j]:W.cm[j][i])|=1ULL<<(m+T);
        C.tj[T]=j;C.ti[T]=i;
        if(G.lay[j]==G.c&&(i==j||i<G.d))isN|=1ULL<<T;
        T++;
    }
    W.finish();C.T=T;
    // Consistency. Pivots outside the columns of N are preferred.
    u64 row[64]{};
    auto add=[&](u64 a,u64 b){
        u64 x=a^b;CHECK(!(x&W.H));x>>=m;
        while(x){
            u64 y=x&~isN;int p=low(y?y:x);
            if(!row[p]){row[p]=x;return;}
            x^=row[p];
        }
    };
    for(int k=0;k<m;k++){
        add(W.mg(W.pw[k],k),W.mul(1ULL<<k,W.pw[k]));
        for(int j=0;j<k;j++){
            u64 kj=W.mg(1ULL<<k,j);
            if(G.lay[k]+G.lay[j]<=G.c+1){
                add(W.mg(W.pw[k],j),W.mul(1ULL<<k,kj));
                add(W.mg(kj,j),W.mul(1ULL<<k,W.pw[j]));
            }
            for(int i=0;i<j;i++)if(G.lay[k]+G.lay[j]+G.lay[i]<=G.c+1)
                add(W.mg(kj,i),W.mul(1ULL<<k,W.mg(1ULL<<j,i)));
        }
    }
    int ord[64],np=0;
    for(int s=0;s<2;s++)for(int i=0;i<T;i++)if(int(isN>>i&1)==s&&row[i])ord[np++]=i;
    for(int a=0;a<np;a++)for(int b=0;b<np;b++)if(a!=b&&(row[ord[b]]>>ord[a]&1))row[ord[b]]^=row[ord[a]];
    for(int a=0;a<np;a++)for(int b=0;b<np;b++)CHECK(a==b||!(row[ord[b]]>>ord[a]&1));
    C.q=0;
    for(int s=1;s>=0;s--){
        for(int i=0;i<T;i++)if(int(isN>>i&1)==s&&!row[i]){
            u64 g=1ULL<<i;
            for(int a=0;a<np;a++)if(row[ord[a]]>>i&1)g|=1ULL<<ord[a];
            if(!s)CHECK(!(g&isN));
            C.f[C.q]=g;C.pos[C.q++]=i;
        }
        if(s)C.nu=C.q;
    }
}
struct Mat{u64 r[40];};               // rows: images of the basis functionals
void action(const Cover& C,const u16* im,Mat& A){
    const Grp& W=C.W;u64 y[MAXN+1];
    for(int i=0;i<W.d;i++)y[i]=im[i];
    complete(W,y);
    for(int a=0;a<C.q;a++)A.r[a]=0;
    for(int b=0;b<C.q;b++){
        int t=C.pos[b],j=C.tj[t],i=C.ti[t];
        u64 rhs=(i==j?W.pw[j]:W.cm[j][i])&W.H;
        u64 l=i==j?0:W.mul(y[i],y[j]),r=W.mul(y[j],y[i]);
        for(;rhs;rhs&=rhs-1)l=W.mul(l,y[low(rhs)]);
        l^=r;CHECK(!(l&W.H));l>>=W.m;
        for(int a=0;a<C.q;a++)A.r[a]|=u64(par(C.f[a]&l))<<b;
    }
}
inline u64 act(const Mat& A,u64 v){u64 r=0;for(;v;v&=v-1)r^=A.r[low(v)];return r;}

// Child for an allowable subspace (rows u in coordinates of f, reduced on N).
Grp child(const Cover& C,const u64* u,int k){
    const Grp& W=C.W;Grp G;
    G.d=W.d;G.m=W.m+k;G.c=W.c+1;
    memcpy(G.st,W.st,sizeof G.st);memcpy(G.lay,W.lay,sizeof G.lay);
    memcpy(G.dj,W.dj,sizeof G.dj);memcpy(G.di,W.di,sizeof G.di);
    G.st[G.c]=G.m;
    u64 v[MAXN]{};
    for(int a=0;a<k;a++){
        for(u64 x=u[a];x;x&=x-1)v[a]^=C.f[low(x)];
        int t=C.pos[low(u[a])];
        CHECK(low(u[a])<C.nu);
        G.lay[W.m+a]=G.c;G.dj[W.m+a]=C.tj[t];G.di[W.m+a]=C.ti[t];
    }
    auto val=[&](u64 x){
        u64 t=x>>W.m,y=x&W.H;
        for(int a=0;a<k;a++)y|=u64(par(t&v[a]))<<(W.m+a);
        return y;
    };
    for(int i=0;i<W.m;i++){G.pw[i]=val(W.pw[i]);for(int j=i+1;j<W.m;j++)G.cm[j][i]=val(W.cm[j][i]);}
    G.finish();
    for(int a=0;a<k;a++){int k0=W.m+a,i=G.di[k0],j=G.dj[k0];CHECK((i==j?G.pw[j]:G.cm[j][i])==1ULL<<k0);}
    return G;
}

// ---------- Affine maps ----------
struct Aff{
    int n=0;u64 col[64]{},c=0;
    u64 operator()(u64 x)const{u64 r=c;for(;x;x&=x-1)r^=col[low(x)];return r;}
    bool linId()const{for(int i=0;i<n;i++)if(col[i]!=1ULL<<i)return false;return true;}
};
struct Fast{                          // up to 32 bits, tabulated by bytes
    u32 t[4][256];
    explicit Fast(const Aff& a){
        for(int b=0;b<4;b++)for(int x=0;x<256;x++){
            u32 r=b?0:u32(a.c);
            for(int j=0;j<8;j++)if((x>>j&1)&&8*b+j<a.n)r^=u32(a.col[8*b+j]);
            t[b][x]=r;
        }
    }
    u32 operator()(u32 x)const{return t[0][x&255]^t[1][x>>8&255]^t[2][x>>16&255]^t[3][x>>24];}
};
// Quotient of an F_2-space, cosets represented in the standard complement.
struct Quot{
    int n;u64 row[64]{},comb[64]{},full,rest;int rk=0;
    explicit Quot(int N):n(N),full(N==64?~0ULL:(1ULL<<N)-1),rest(full){}
    bool add(u64 x,u64 tag=0,u64* ker=nullptr){
        while(x){
            int p=low(x);
            if(!row[p]){row[p]=x;comb[p]=tag;rest&=~(1ULL<<p);rk++;return true;}
            x^=row[p];tag^=comb[p];
        }
        if(ker)*ker=tag;
        return false;
    }
    u64 reduce(u64 x,u64* tag=nullptr)const{
        for(u64 y=x&~rest&full;y;y=x&~rest&full){int p=low(y);x^=row[p];if(tag)*tag^=comb[p];}
        return x;
    }
    u64 down(u64 x)const{return extract(reduce(x),rest);}
    u64 up(u64 x)const{return scatter(x,rest);}
    int dim()const{return n-rk;}
    Aff induce(const Aff& a)const{
        Aff b;b.n=dim();b.c=down(a.c);int k=0;
        for(u64 r=rest;r;r&=r-1)b.col[k++]=down(a.col[low(r)]);
        return b;
    }
};
struct Bits{
    vector<u64> w;explicit Bits(u64 n):w((n+63)/64){}
    bool get(u64 i)const{return w[i>>6]>>(i&63)&1;}
    bool set(u64 i){u64& x=w[i>>6],b=1ULL<<(i&63);if(x&b)return false;x|=b;return true;}
};

// ---------- Nodes ----------
struct Node{Grp G;Aut A;Cover C;};
struct PRep{u64 p[MAXN];Aut A;};      // stage A: restriction to the nucleus N with its stabilizer
struct Step{                          // children of a node with k new dimensions
    Node& X;int k,q,nu,r;
    vector<Auto> gens;vector<Mat> mats;
    vector<vector<u64>> lam;          // for each central automorphism: rows for the N coordinates
    Step(Node& x,int K):X(x),k(K),q(x.C.q),nu(x.C.nu),r(q-nu){
        const Grp& G=X.G;int s=G.st[G.c-1];
        for(int i=0;i<G.d;i++)for(int z=s;z<G.m;z++){
            Auto a=ident(G);a.im[i]|=1<<z;
            Mat A;action(X.C,a.im,A);
            vector<u64> v(nu);
            for(int b=0;b<nu;b++){v[b]=A.r[b]^(1ULL<<b);CHECK(!(v[b]&((1ULL<<nu)-1)));}
            for(int b=nu;b<q;b++)CHECK(A.r[b]==1ULL<<b);
            lam.push_back(v);
        }
    }
    // Canonical basis: N part reduced, pivots ascending. comb records the row combination.
    static void canon(u64* u,int k,u32 mask,u32* comb=nullptr){
        int a=0;
        for(u32 col=1;col&mask;col<<=1){
            int b=a;while(b<k&&!(u[b]&col))b++;
            if(b==k)continue;
            swap(u[a],u[b]);if(comb)swap(comb[a],comb[b]);
            for(int j=0;j<k;j++)if(j!=a&&(u[j]&col)){u[j]^=u[a];if(comb)comb[j]^=comb[a];}
            if(++a==k)return;
        }
        CHECK(false);
    }
    vector<PRep> prep(){              // orbits on the k-spaces in N*
        vector<PRep> out;u32 mask=(1u<<nu)-1;
        vector<Mat> ms;bool triv=true;
        for(auto& g:X.A.S){Mat A;action(X.C,g.im,A);for(int b=0;b<nu;b++)if((A.r[b]&mask)!=1u<<b)triv=false;ms.push_back(A);}
        // All reduced bases in a fixed order.
        vector<array<u64,6>> all;CHECK(k<=6&&k<=nu);
        for(u32 pv=1;pv<=mask;pv++)if(__builtin_popcount(pv)==k){
            vector<pair<int,u32>> fr;int i=0;array<u64,6> base{};
            for(u32 z=pv;z;z&=z-1,i++){base[i]=z&-z;for(u32 y=mask&~pv&~((z&-z)*2-1);y;y&=y-1)fr.push_back({i,y&-y});}
            for(u64 x=0;x<(1ULL<<fr.size());x++){auto a=base;for(u64 y=x;y;y&=y-1)a[fr[low(y)].first]|=fr[low(y)].second;all.push_back(a);}
        }
        if(triv||all.size()==1){
            for(auto& a:all){PRep R;copy(a.begin(),a.begin()+k,R.p);R.A=X.A;out.push_back(move(R));}
            return out;
        }
        map<array<u64,6>,int> index;
        for(size_t i=0;i<all.size();i++)index[all[i]]=i;
        auto image=[&](const Mat& A,int i){auto a=all[i];for(int j=0;j<k;j++)a[j]=act(A,a[j])&mask;canon(a.data(),k,mask);return index.at(a);};
        vector<Auto> inv;for(auto& g:X.A.S)inv.push_back(inverse(X.G,g));
        vector<char> seen(all.size());vector<int> from(all.size()),by(all.size());
        Chain C=chainOf(X.G,X.A);
        for(size_t i=0;i<all.size();i++)if(!seen[i]){
            vector<int> orb{int(i)};seen[i]=1;
            for(size_t a=0;a<orb.size();a++)for(size_t g=0;g<ms.size();g++){
                int y=image(ms[g],orb[a]);
                if(!seen[y]){seen[y]=1;from[y]=orb[a];by[y]=g;orb.push_back(y);}
            }
            PRep R;copy(all[i].begin(),all[i].begin()+k,R.p);
            if(orb.size()==1)R.A=X.A;
            else{
                CHECK(X.A.sord%orb.size()==0);
                u64 want=X.A.sord/orb.size();
                Chain D(X.G);for(auto& g:X.A.K)CHECK(D.insert(g));   // K acts trivially on N
                mt19937_64 rng(1);
                for(int z=0;D.sord()!=want;z++){
                    CHECK(z<100000&&D.sord()<want);
                    Auto g=C.random(rng);Mat A;action(X.C,g.im,A);
                    int y=image(A,i);
                    while(y!=int(i)){g=comp(X.G,g,inv[by[y]]);y=from[y];}
                    D.insert(g);
                }
                int nk=0;R.A.K.clear();for(size_t z=0;z<D.K.size();z++)if(D.piv[z].first<X.G.c){nk++;R.A.K.push_back(D.K[z]);}
                CHECK(nk==X.A.kdim);
                R.A.S=D.S;R.A.lev=D.lev;R.A.sord=want;R.A.kdim=X.A.kdim;
            }
            out.push_back(move(R));
        }
        return out;
    }
};
struct Pick{u64 index=0,value=0;bool found=false;
    u64 direct(const Quot& T,int dim){if(index<(1ULL<<dim)){value=T.up(index);found=true;}return 1ULL<<dim;}
};
struct Fibre{                          // stage B above a fixed N part
    Step& S;PRep& R;int k,r,n;Quot J;vector<u64> ker;
    vector<Auto> gens;vector<Aff> maps;int ns=0;
    Fibre(Step& s,PRep& p):S(s),R(p),k(s.k),r(s.r),n(s.k*s.r),J(n){
        CHECK(n<=64&&S.lam.size()<=64);
        for(size_t z=0;z<S.lam.size();z++){
            u64 v=0;
            for(int i=0;i<k;i++){u64 w=0;for(u64 x=R.p[i];x;x&=x-1)w^=S.lam[z][low(x)];v|=u64(w>>S.nu)<<(i*r);}
            u64 t=0;if(!J.add(v,1ULL<<z,&t))ker.push_back(t);
        }
        for(auto& g:R.A.S){gens.push_back(g);maps.push_back(affine(g));}
        ns=gens.size();
        for(auto& g:R.A.K){gens.push_back(g);maps.push_back(affine(g));}
    }
    Aff affine(const Auto& g){        // on all n coordinates
        Mat A;action(S.X.C,g.im,A);
        u64 u[MAXN];u32 cb[MAXN];
        for(int i=0;i<k;i++){u[i]=act(A,R.p[i]);cb[i]=1u<<i;}
        u32 mask=(1u<<S.nu)-1;
        S.canon(u,k,mask,cb);
        Aff f;f.n=n;
        for(int i=0;i<k;i++){
            CHECK((u[i]&mask)==R.p[i]);
            f.c|=u64(u[i]>>S.nu)<<(i*r);
            for(int j=0;j<k;j++)if(cb[i]>>j&1)for(int b=0;b<r;b++){
                u64 w=A.r[S.nu+b];CHECK(!(w&mask));
                f.col[j*r+b]^=u64(w>>S.nu)<<(i*r);
            }
        }
        return f;
    }
    void rows(u64 L,u64* u)const{for(int i=0;i<k;i++)u[i]=R.p[i]|(L>>(i*r)&((1ULL<<r)-1))<<S.nu;}
    Auto central(u64 t)const{         // product of the central automorphisms in t
        const Grp& G=S.X.G;Auto a=ident(G);int s=G.st[G.c-1],w=G.m-s;
        for(;t;t&=t-1){int z=low(t);a.im[z/w]^=1<<(s+z%w);}
        complete(G,a.im);return a;
    }
    // Orbits without stabilizers: divide out all translations.
    u64 staged(Pick* pick);
    u64 count(Pick* pick){
        Quot T=J;vector<Aff> m;
        for(;;){
            m.clear();bool more=false;
            vector<Aff> id;for(auto& a:maps){Aff b=T.induce(a);if(b.linId()){if(b.c)id.push_back(b);}else m.push_back(b);}
            if(id.empty())break;
            vector<u64> todo;for(auto& b:id)todo.push_back(T.up(b.c));
            while(!todo.empty()){
                u64 v=todo.back();todo.pop_back();
                if(!T.add(v))continue;
                more=true;
                for(auto& a:maps)todo.push_back(a(v)^a.c);
            }
            CHECK(more);
        }
        int dim=T.dim();CHECK(dim<=32);
        if(m.empty()){if(pick)return pick->direct(T,dim);return 1ULL<<dim;}
        if(dim>16)return staged(pick);
        vector<Fast> g;for(auto& a:m)g.emplace_back(a);
        Bits seen(1ULL<<dim);vector<u32> orb;u64 num=0;
        for(u64 x=0;x<(1ULL<<dim);x++)if(seen.set(x)){
            if(pick&&pick->index==num){pick->value=T.up(x);pick->found=true;return num+1;}
            num++;orb.assign(1,x);
            for(size_t a=0;a<orb.size();a++)for(auto& f:g){u32 y=f(orb[a]);if(seen.set(y))orb.push_back(y);}
        }
        return num;
    }
};
// Chain of invariant subspaces J = T_0 < T_1 < ... < T_s = everything for the staged orbit search.
struct Stage{Quot low;vector<u64> basis;u64 piv=0;
    explicit Stage(const Quot& q):low(q){}
    u32 coord(u64 v)const{return extract(low.reduce(v),piv);}
    u64 point(u64 y)const{u64 v=0;for(;y;y&=y-1)v^=basis[::low(y)];return v;}
};
int GAPMAX=14;
vector<Stage> stages(const Fibre& F){
    vector<Stage> out;Quot T=F.J;
    auto close=[&](Quot& Q,u64 v){vector<u64> todo{v};while(!todo.empty()){u64 x=todo.back();todo.pop_back();if(Q.add(x))for(auto& a:F.maps)todo.push_back(a(x)^a.c);}};
    while(T.dim()>0||out.empty()){
        Quot N=T;
        if(T.dim()>GAPMAX&&!F.maps.empty()){
            vector<pair<int,u64>> c;
            for(u64 r=T.rest;r;r&=r-1){Quot Q=T;close(Q,r&-r);c.push_back({Q.rk-T.rk,r&-r});}
            sort(c.begin(),c.end());
            for(auto& z:c){Quot Q=N;close(Q,z.second);if(N.rk==T.rk||Q.rk-T.rk<=GAPMAX)N=Q;}
        }else for(u64 r=T.rest;r;r&=r-1)N.add(r&-r);
        // Reduced basis of N modulo T, coordinates are the pivot bits.
        Stage S(T);vector<u64> b;
        for(u64 p=T.rest&~N.rest;p;p&=p-1)b.push_back(T.reduce(N.row[low(p)]));
        for(size_t i=0;i<b.size();i++){
            CHECK(b[i]);u64 p=b[i]&-b[i];S.piv|=p;
            for(size_t j=0;j<b.size();j++)if(j!=i&&(b[j]&p))b[j]^=b[i];
        }
        sort(b.begin(),b.end(),[&](u64 x,u64 y){return (x&S.piv)<(y&S.piv);});
        for(u64 x:b)CHECK(__builtin_popcountll(x&S.piv)==1);
        S.basis=b;out.push_back(S);T=N;
    }
    return out;
}
struct Orbits{                         // orbits on base + T_i modulo T_{i-1}, stabilizers on demand
    Fibre& F;const Stage& Z;const Aut& A;const vector<Aff>& maps;u64 base;bool final;
    int dim;vector<Fast> g;vector<char> fixed;vector<Aff> red;vector<int> mov;
    vector<Auto> inv;Chain* ch=nullptr;
    vector<u32> orb,from;vector<unsigned char> by;
    Orbits(Fibre& f,const Stage& z,const Aut& a,const vector<Aff>& m,u64 b,bool fin):F(f),Z(z),A(a),maps(m),base(b),final(fin),dim(z.basis.size()){
        CHECK(dim<=32);
        for(size_t i=0;i<maps.size();i++){
            Aff r;r.n=dim;u64 c=maps[i](base)^base;r.c=Z.coord(c);
            CHECK(Z.low.reduce(c)==Z.low.reduce(Z.point(r.c)));
            for(int j=0;j<dim;j++)r.col[j]=Z.coord(maps[i](Z.basis[j])^maps[i].c);
            red.push_back(r);
            if(!(r.linId()&&!r.c)){mov.push_back(i);g.emplace_back(r);}
        }
        CHECK(mov.size()<256);
    }
    Orbits(const Orbits&)=delete;
    ~Orbits(){delete ch;}
    void build(u32 x,Bits* seen){
        orb.assign(1,x);from.assign(1,0);by.assign(1,0);hash.clear();
        if(seen){
            for(size_t a=0;a<orb.size();a++)for(size_t i=0;i<g.size();i++){
                u32 y=g[i](orb[a]);if(seen->set(y)){orb.push_back(y);from.push_back(a);by.push_back(i);}
            }
            return;
        }
        put(x,0);
        for(size_t a=0;a<orb.size();a++)for(size_t i=0;i<g.size();i++){
            u32 y=g[i](orb[a]);if(find(y)<0){put(y,orb.size());orb.push_back(y);from.push_back(a);by.push_back(i);}
        }
    }
    vector<pair<u32,int>> hash;size_t used=0;
    void put(u32 x,int v){
        if(hash.empty()){hash.assign(64,{0,-1});used=0;}
        if(2*used>=hash.size()){auto o=move(hash);hash.assign(2*o.size(),{0,-1});used=0;for(auto& e:o)if(e.second>=0)put(e.first,e.second);}
        size_t i=(x*0x9E3779B97F4A7C15ULL>>32)&(hash.size()-1);
        while(hash[i].second>=0)i=(i+1)&(hash.size()-1);
        hash[i]={x,v};used++;
    }
    int find(u32 x)const{
        if(hash.empty())return -1;
        size_t i=(x*0x9E3779B97F4A7C15ULL>>32)&(hash.size()-1);
        while(hash[i].second>=0){if(hash[i].first==x)return hash[i].second;i=(i+1)&(hash.size()-1);}
        return -1;
    }
    u64 point()const{u64 L=base^Z.point(orb[0]);return final?F.J.reduce(L):L;}
    // Stabilizer of the representative orb[0] as automorphisms of the current group.
    // Last stage: corrected by central automorphisms, and the kernel of the translations is added.
    void stabiliser(Aut& out,vector<Aff>* om){
        const Grp& G=F.S.X.G;u64 L=point(),len=orb.size();
        auto fix=[&](const Auto& a,const Aff& f){
            if(!final)return a;
            u64 t=0,y=F.J.reduce(f(L)^L,&t);CHECK(!y);
            return t?comp(G,a,F.central(t)):a;
        };
        vector<Auto> S,K;vector<int> lev;
        if(len==1){
            if(!final){out=A;*om=maps;return;}
            for(size_t i=0;i<maps.size();i++){
                bool s=i<A.S.size();Auto a=fix(s?A.S[i]:A.K[i-A.S.size()],maps[i]);
                if(s){S.push_back(a);lev.push_back(A.lev[i]);}else K.push_back(a);
            }
            for(u64 t:F.ker)K.push_back(F.central(t));
            out.sord=A.sord;
        }else{
            auto gen=[&](int i)->const Auto&{return i<int(A.S.size())?A.S[i]:A.K[i-A.S.size()];};
            if(hash.empty())for(size_t i=0;i<len;i++)put(orb[i],i);
            if(inv.empty())for(int i:mov)inv.push_back(inverse(G,gen(i)));
            if(!ch)ch=new Chain(chainOf(G,A));
            U all=U(A.sord)<<A.kdim;CHECK(all%len==0);
            U want=all/len;if(final)want<<=F.ker.size();
            Chain D(G);
            auto order=[&]{int k=0;for(auto& p:D.piv)k+=final||p.first<G.c;return U(D.sord())<<k;};
            if(final)for(u64 t:F.ker)CHECK(D.insert(F.central(t)));
            mt19937_64 rng(1);
            // First the generators that already fix the point, then random Schreier elements.
            // The randomness affects the running time only. The loop ends when the known order is reached.
            for(size_t i=0;i<maps.size();i++)if(red[i](orb[0])==orb[0])D.insert(fix(gen(i),maps[i]));
            for(int z=0;order()!=want;z++){
                CHECK(z<100000&&order()<want);
                Auto a=ch->random(rng);
                Aff f=F.affine(a);
                int y=find(Z.coord(f(L)^base));CHECK(y>=0);
                while(y){a=comp(G,a,inv[by[y]]);y=from[y];}
                D.insert(final?fix(a,F.affine(a)):a);
            }
            S=D.S;lev=D.lev;out.sord=D.sord();
            for(size_t i=0;i<D.K.size();i++)if(final||D.piv[i].first<G.c)K.push_back(D.K[i]);
        }
        out.S=S;out.K=K;out.lev=lev;out.kdim=K.size();
        if(om){om->clear();for(auto& a:S)om->push_back(F.affine(a));for(auto& a:K)om->push_back(F.affine(a));}
    }
};
Aut lift(const Aut& A,const Grp& G,const Grp& Ch){ // lift automorphisms of the parent to the child
    Aut B=A;
    auto f=[&](Auto& a){for(int i=G.d;i<MAXN;i++)a.im[i]=0;complete(Ch,a.im);};
    for(auto& a:B.S)f(a);
    for(auto& a:B.K)f(a);
    return B;
}
// Calls cb(L, O) for every orbit. The stabilizer is available through O.stabiliser.
template<class CB> void descend(Fibre& F,const vector<Stage>& st,int i,const Aut& A,const vector<Aff>& maps,u64 base,CB& cb){
    Orbits O(F,st[i],A,maps,base,i==0);
    Bits seen(1ULL<<O.dim);
    for(u64 x=0;x<(1ULL<<O.dim);x++)if(seen.set(x)){
        O.build(x,&seen);
        if(!i){cb(O.point(),O);continue;}
        Aut B;vector<Aff> m;O.stabiliser(B,&m);
        descend(F,st,i-1,B,m,O.point(),cb);
    }
}
template<class CB> void orbits(Fibre& F,CB cb){auto st=stages(F);descend(F,st,st.size()-1,F.R.A,F.maps,0,cb);}
// Number of orbits in large spaces, in stages, without stabilizers on the last one.
u64 Fibre::staged(Pick* pick){
    u64 num=0;
    orbits(*this,[&](u64 L,Orbits&){if(pick&&!pick->found&&pick->index==num){pick->value=L;pick->found=true;}num++;});
    return num;
}
// Stabilizer of a stored orbit representative.
Aut stabOf(Fibre& F,const vector<Stage>& st,u64 L){
    Aut A=F.R.A;vector<Aff> m=F.maps;u64 base=0;
    for(int i=st.size()-1;;i--){
        Orbits O(F,st[i],A,m,base,i==0);
        O.build(st[i].coord(L^base),nullptr);
        Aut B;vector<Aff> n;O.stabiliser(B,&n);
        if(!i){CHECK(O.point()==L);return B;}
        base=O.point();A=B;m=n;
    }
}

// Necessary condition for a fourth layer above [d,e,1] (Hall-Witt identity, METHOD.md).
bool mayGrow(const Cover& C,u64 p){
    const Grp& W=C.W;int d=W.d,e=W.m-d;u64 f=0;
    for(u64 x=p;x;x&=x-1)f^=C.f[low(x)];
    int uw[8]{},sq=0;
    for(int t=0;t<C.T;t++)if(f>>t&1){int j=C.tj[t],i=C.ti[t];if(j>=d){if(i==j)sq|=1<<(j-d);else if(i<d)uw[j-d]|=1<<i;}}
    bool zero=true;for(int w=0;w<e;w++)zero&=!uw[w];
    if(zero)return true;
    // Unknowns: c (d bits), then the alternating form on W.
    u64 row[64]{};int id[8][8]{},n=d;
    for(int a=0;a<e;a++)for(int b=a+1;b<e;b++)id[a][b]=id[b][a]=n++;
    for(int w=0;w<e;w++)for(int x=0;x<d;x++)for(int y=x+1;y<d;y++){
        u64 v=0;if(uw[w]>>x&1)v^=1ULL<<y;if(uw[w]>>y&1)v^=1ULL<<x;
        u64 B=W.cm[y][x]>>d&((1<<e)-1);
        for(;B;B&=B-1)if(low(B)!=w)v^=1ULL<<id[w][low(B)];
        while(v){int h=63-__builtin_clzll(v);if(!row[h]){row[h]=v;break;}v^=row[h];}
    }
    for(int i=0;i<d;i++)if(!row[i])return true;  // c is not forced to be zero
    return false;
}

// ---------- Walk through the tree ----------
using Prof=vector<int>;
struct Result{map<Prof,u64> cnt;u64 work=0;};
void visit(Node& X,Prof& p,Result& R,int top){
    R.work++;
    for(int k=1;k<=min(X.C.nu,top-X.G.m);k++){
        Step S(X,k);p.push_back(k);
        u64 num=0;
        for(auto& P:S.prep()){
            Fibre F(S,P);
            if(X.G.m+k==top){num+=F.count(nullptr);continue;}
            orbits(F,[&](u64 L,Orbits& O){
                num++;u64 u[MAXN];F.rows(L,u);
                Node Y;Y.G=child(X.C,u,k);cover(Y.G,Y.C);
                if(!Y.C.nu)return;
                Aut B;O.stabiliser(B,nullptr);Y.A=lift(B,X.G,Y.G);
                visit(Y,p,R,top);
            });
        }
        if(num)R.cnt[p]+=num;
        p.pop_back();
    }
}
// The i-th leaf with the given remaining profile. Returns the number of leaves if not found.
struct Found{Grp G;bool ok=false;};
u64 locate(Node& X,const Prof& rest,size_t at,u64 index,Found& out){
    int k=rest[at];if(k>X.C.nu)return 0;
    Step S(X,k);u64 num=0;bool last=at+1==rest.size();
    for(auto& P:S.prep()){
        Fibre F(S,P);
        if(last){
            Pick pk;pk.index=index-num;
            u64 n=F.count(&pk);
            if(pk.found){u64 u[MAXN];F.rows(pk.value,u);out.G=child(X.C,u,k);out.ok=true;return 0;}
            num+=n;continue;
        }
        orbits(F,[&](u64 L,Orbits& O){
            if(out.ok)return;
            u64 u[MAXN];F.rows(L,u);
            Node Y;Y.G=child(X.C,u,k);cover(Y.G,Y.C);
            if(!Y.C.nu)return;
            Aut B;O.stabiliser(B,nullptr);Y.A=lift(B,X.G,Y.G);
            num+=locate(Y,rest,at+1,index-num,out);
        });
        if(out.ok)return 0;
    }
    return num;
}

// ---------- Parents [d,e] ----------
struct Base{u64 order;vector<u32> q;};
struct Search{                         // automorphisms of the quadratic map q: V -> W
    int d,e,N;vector<int> Q,B,col;
    int dst[8],spx[256],spy[256];
    Search(int D,const vector<u32>& form):d(D),e(form.size()),N(1<<D),Q(N),B(N*N),col(N){
        int b[8][8]{},s[8]{},k=d;
        for(int a=0;a<e;a++)for(int i=0;i<d;i++)s[i]|=(form[a]>>i&1)<<a;
        for(int i=0;i<d;i++)for(int j=i+1;j<d;j++,k++)for(int a=0;a<e;a++)if(form[a]>>k&1){b[i][j]|=1<<a;b[j][i]|=1<<a;}
        for(int x=0;x<N;x++)for(int y=0;y<N;y++){int v=0;for(int i=0;i<d;i++)if(x>>i&1)for(int j=0;j<d;j++)if(y>>j&1)v^=b[i][j];B[x*N+y]=v;}
        for(int x=1;x<N;x++){int l=x&-x;Q[x]=Q[x^l]^s[low(l)]^B[(x^l)*N+l];}
        for(int x=0;x<N;x++){int z=0;for(int y=0;y<N;y++)z+=!B[x*N+y];col[x]=2*z+(Q[x]!=0);}
        for(int r=0;r<2;r++){vector<int> c(N);map<vector<int>,int> id;
            vector<vector<int>> key(N);
            for(int x=0;x<N;x++){vector<int> h;for(int y=0;y<N;y++)h.push_back(4*col[y]+2*(B[x*N+y]!=0)+(Q[x^y]!=0));sort(h.begin(),h.end());h.push_back(col[x]);key[x]=h;id[h]=0;}
            int t=0;for(auto& z:id)z.second=t++;
            for(int x=0;x<N;x++)c[x]=id[key[x]];
            col=c;if(d>=7)break;}
        spx[0]=spy[0]=0;
    }
    struct Dep{int a[10]{},b[10]{},ra[10]{},rb[10]{};
        // Graph of the linear map W->W, in echelon form on both sides.
        bool add(int x,int y){
            int x0=x,y0=y;
            while(x){int p=low(x);if(!a[p]){a[p]=x;b[p]=y;goto other;}x^=a[p];y^=b[p];}
            return y==0;
            other:
            x=x0;y=y0;
            while(y){int p=low(y);if(!rb[p]){rb[p]=y;ra[p]=x;return true;}y^=rb[p];x^=ra[p];}
            return false;
        }
    };
    bool assign(int i,int y,Dep& D){
        for(int j=0;j<(1<<i);j++){
            int b=spy[j]^y;
            if(!b||col[spx[j]^(1<<i)]!=col[b])return false;
        }
        if(!D.add(Q[1<<i],Q[y]))return false;
        for(int j=0;j<i;j++)if(!D.add(B[(1<<i)*N+(1<<j)],B[y*N+dst[j]]))return false;
        dst[i]=y;
        for(int j=0;j<(1<<i);j++){spx[j+(1<<i)]=spx[j]^(1<<i);spy[j+(1<<i)]=spy[j]^y;}
        return true;
    }
    bool go(int i,const Dep& D){
        if(i==d)return true;
        for(int y=1;y<N;y++)if(col[y]==col[1<<i]){
            bool in=false;for(int j=0;j<(1<<i)&&!in;j++)in=spy[j]==y;
            if(in)continue;
            Dep E=D;if(assign(i,y,E)&&go(i+1,E))return true;
        }
        return false;
    }
    void run(const Grp& G,Aut& A,u64 want){
        A=Aut();
        for(int i=d-1;i>=0;i--){
            vector<char> in(N);vector<int> orb{1<<i};in[1<<i]=1;
            for(int y=1;y<N;y++)if(!in[y]&&col[y]==col[1<<i]){
                Dep D;bool ok=true;
                for(int j=0;j<i&&ok;j++)ok=assign(j,1<<j,D);
                CHECK(ok);
                bool used=false;for(int j=0;j<(1<<i);j++)used|=spy[j]==y;
                if(used||!assign(i,y,D)||!go(i+1,D))continue;
                Auto g{};for(int j=0;j<d;j++)g.im[j]=dst[j];
                complete(G,g.im);
                A.S.push_back(g);A.lev.push_back(i);
                for(size_t a=0;a<orb.size();a++)for(auto& s:A.S){
                    int w=0;for(int x=orb[a];x;x&=x-1)w^=s.im[low(x)]&(N-1);
                    if(!in[w]){in[w]=1;orb.push_back(w);}
                }
                CHECK(in[y]);
            }
            A.sord*=orb.size();
        }
        CHECK(!want||A.sord==want);
    }
};
vector<Base> bases(int d,int e,int only=-1){ // only: read this line, leave the others empty
    vector<Base> v;
    if(e==1){                          // normal forms of the quadratic forms
        for(int h=0;2*h<=d;h++){
            u64 hy=0;CHECK(d*(d+1)/2<=36);
            auto bit=[&](int i,int j){int k=d;for(int a=0;a<d;a++)for(int b=a+1;b<d;b++,k++)if(a==i&&b==j)return 1ULL<<k;return 0ULL;};
            for(int i=0;i<h;i++)hy|=bit(2*i,2*i+1);
            CHECK(hy<1ULL<<32||d==8);
            if(h)v.push_back({0,{u32(hy),u32(hy>>32)}});
            if(h)v.push_back({0,{u32(hy|3),u32(hy>>32)}});
            if(2*h<d)v.push_back({0,{u32(hy|1ULL<<(2*h)),u32(hy>>32)}});
        }
        return v;
    }
    ifstream in("p"+to_string(d)+to_string(e));CHECK(in);
    string s;
    while(getline(in,s)){if(only>=0&&int(v.size())!=only){v.emplace_back();continue;}istringstream z(s);int id,t;Base b;z>>id>>t>>b.order;u32 x;while(z>>x)b.q.push_back(x);CHECK(int(b.q.size())==e);v.push_back(b);}
    CHECK(!v.empty());return v;
}
void root(int d,int e,const Base& b,Node& X){
    vector<u64> f;
    if(e==1)f={u64(b.q[0])|u64(b.q.size()>1?b.q[1]:0)<<32};
    else f.assign(b.q.begin(),b.q.end());
    int D=d*(d+1)/2,a=0;
    for(int c=0;c<D&&a<e;c++){         // the reduced basis provides the definitions
        int i=a;while(i<e&&!(f[i]>>c&1))i++;
        if(i==e)continue;
        swap(f[a],f[i]);for(int j=0;j<e;j++)if(j!=a&&(f[j]>>c&1))f[j]^=f[a];
        a++;
    }
    CHECK(a==e);
    Grp G;G.d=d;G.m=d+e;G.c=2;G.st[1]=d;G.st[2]=d+e;
    for(int i=0;i<d+e;i++)G.lay[i]=i<d?1:2;
    int k=d;
    for(int i=0;i<d;i++)for(int l=0;l<e;l++)G.pw[i]|=(f[l]>>i&1)<<(d+l);
    for(int i=0;i<d;i++)for(int j=i+1;j<d;j++,k++)for(int l=0;l<e;l++)G.cm[j][i]|=(f[l]>>k&1)<<(d+l);
    for(int l=0;l<e;l++){
        int c=low(f[l]);
        if(c<d)G.dj[d+l]=G.di[d+l]=c;
        else{k=d;for(int i=0;i<d;i++)for(int j=i+1;j<d;j++,k++)if(k==c){G.dj[d+l]=j;G.di[d+l]=i;}}
    }
    G.finish();X.G=G;cover(G,X.C);
    // Forms for the search, for d=8 read back from the presentation.
    vector<u64> ff=f;
    if(D<=32){vector<u32> g(f.begin(),f.end());Search(d,g).run(G,X.A,b.order);}
    else{                              // d=8, e=1: 36 coordinates do not fit in 32 bits
        struct S8:Search{S8(int d,const vector<u32>& q):Search(d,q){}};
        // Tabulate the form directly.
        vector<u32> none(1,0);S8 s(d,none);int N=1<<d;
        for(int x=0;x<N;x++)for(int y=0;y<N;y++){int v=0;for(int i=0;i<d;i++)if(x>>i&1)for(int j=0;j<d;j++)if((y>>j&1)&&i!=j)v^=G.cm[max(i,j)][min(i,j)]!=0;s.B[x*N+y]=v;}
        for(int x=1;x<N;x++){int l=x&-x;s.Q[x]=s.Q[x^l]^(G.pw[low(l)]!=0)^s.B[(x^l)*N+l];}
        for(int x=0;x<N;x++){int z=0;for(int y=0;y<N;y++)z+=!s.B[x*N+y];s.col[x]=2*z+(s.Q[x]!=0);}
        s.run(G,X.A,0);
    }
}
U glorder(int d){U v=1;for(int i=0;i<d;i++)v*=(1u<<d)-(1u<<i);return v;}

// ---------- Main program ----------
string str(const Prof& p){string s;for(int x:p)s+=(s.empty()?"":",")+to_string(x);return s;}
struct Chunk{int h,pi;vector<u32> reps;map<Prof,u64> cnt;u64 work=0;};
struct Out{vector<Chunk> chunks;map<Prof,u64> cnt;u64 nodes=0;double sec=0;u64 maxorb=0;int maxdim=0;};
void emitNode(Node& Y,Prof& p,Chunk& c,int top){Result R;R.work=0;visit(Y,p,R,top);for(auto& z:R.cnt)c.cnt[z.first]+=z.second;c.work+=R.work;}
void process(int d,int e,const Base& b,Out& o,int top,u64 limit,bool filter){
    double t0=omp_get_wtime();
    Node X;root(d,e,b,X);Prof p{d,e};
    for(int h=1;h<=min(X.C.nu,top-1-d-e);h++){
        Step S(X,h);p.push_back(h);auto PP=S.prep();
        for(size_t pi=0;pi<PP.size();pi++){
            Fibre F(S,PP[pi]);
            if(filter&&h==1&&!mayGrow(X.C,PP[pi].p[0])){o.cnt[p]+=F.count(nullptr);continue;}
            o.maxdim=max(o.maxdim,F.J.dim());CHECK(F.J.dim()<=32);
            Chunk c;c.h=h;c.pi=pi;
            auto flush=[&]{if(!c.reps.empty()){for(auto& z:c.cnt)o.cnt[z.first]+=z.second;o.chunks.push_back(c);}c.reps.clear();c.cnt.clear();c.work=0;};
            u64 num=0;
            orbits(F,[&](u64 L,Orbits& O){
                num++;o.maxorb=max<u64>(o.maxorb,O.orb.size());
                u64 u[MAXN];F.rows(L,u);
                Node Y;Y.G=child(X.C,u,h);cover(Y.G,Y.C);
                if(!Y.C.nu)return;
                Aut B;O.stabiliser(B,nullptr);Y.A=lift(B,X.G,Y.G);
                o.nodes++;emitNode(Y,p,c,top);c.reps.push_back(F.J.down(L));
                c.work+=O.orb.size()/2000;   // rebuilding the stabilizer costs time as well
                if(c.work>=limit)flush();
            });
            flush();o.cnt[p]+=num;
        }
        p.pop_back();
    }
    o.sec=omp_get_wtime()-t0;
}
Prof parse(const string& s){Prof p;stringstream z(s);string t;while(getline(z,t,','))p.push_back(stoi(t));return p;}
void print(const Grp& G){
    // Layer dimensions, powers and commutators (j>i, row by row in i) as bit masks.
    printf("[[");for(int l=1;l<=G.c;l++)printf("%s%d",l>1?",":"",G.st[l]-G.st[l-1]);
    printf("],[");for(int i=0;i<G.m;i++)printf("%s%llu",i?",":"",(unsigned long long)G.pw[i]);
    printf("],[");bool f=true;
    for(int i=0;i<G.m;i++)for(int j=i+1;j<G.m;j++){printf("%s%llu",f?"":",",(unsigned long long)G.cm[j][i]);f=false;}
    printf("]]\n");
}
int main(int argc,char** argv){
    CHECK(argc>=4);string mode=argv[1];int d=atoi(argv[2]),e=atoi(argv[3]);
    if(mode=="count"){                 // d e from to output [top] [limit] [filter]
        int from=atoi(argv[4]),to=atoi(argv[5]);string out=argv[6];
        int top=argc>7?atoi(argv[7]):MAXN;u64 limit=argc>8?atoll(argv[8]):500;bool filter=argc>9?atoi(argv[9]):true;
        auto v=bases(d,e);to=min<int>(to,v.size());
        vector<Out> res(max(0,to-from));
        #pragma omp parallel for schedule(dynamic)
        for(int i=from;i<to;i++)process(d,e,v[i],res[i-from],top,limit,filter);
        map<Prof,U> sum;u64 off=0,nodes=0,mo=0;int md=0;double mx=0;int mi=0;
        ofstream R(out+".reps",ios::binary),T(out+".parts");
        for(int i=from;i<to;i++){
            auto& o=res[i-from];nodes+=o.nodes;mo=max(mo,o.maxorb);md=max(md,o.maxdim);if(o.sec>mx){mx=o.sec;mi=i;}
            for(auto& z:o.cnt)sum[z.first]+=z.second;
            for(auto& c:o.chunks){
                R.write((char*)c.reps.data(),4*c.reps.size());
                for(auto& z:c.cnt)T<<str(z.first)<<' '<<i<<' '<<c.h<<' '<<c.pi<<' '<<off<<' '<<c.reps.size()<<' '<<z.second<<'\n';
                off+=c.reps.size();
            }
        }
        R.close();T.close();CHECK(R&&T);
        ofstream Z(out+".sums");for(auto& z:sum)Z<<str(z.first)<<' '<<(unsigned long long)z.second<<'\n';
        fprintf(stderr,"parents %d,%d: %d-%d of %zu, nodes %llu, largest orbit %llu, largest dimension %d, slowest %.2f s (number %d)\n",d,e,from,to,v.size(),(unsigned long long)nodes,(unsigned long long)mo,md,mx,mi);
    }else if(mode=="sample"){            // d e parent h pi representatives offset number profile index
        int nr=atoi(argv[4]),h=atoi(argv[5]),pi=atoi(argv[6]);string file=argv[7];u64 off=atoll(argv[8]);int n=atoi(argv[9]);
        Prof p=parse(argv[10]);u64 index=strtoull(argv[11],0,10);
        CHECK(p[0]==d&&p[1]==e&&p[2]==h);
        vector<u32> reps(n);ifstream f(file,ios::binary);f.seekg(4*off);f.read((char*)reps.data(),4*n);CHECK(f);
        auto v=bases(d,e,nr);Node X;root(d,e,v.at(nr),X);
        Step S(X,h);auto PP=S.prep();Fibre F(S,PP.at(pi));auto st=stages(F);
        Prof rest(p.begin()+3,p.end());
        for(u32 x:reps){
            u64 L=F.J.up(x),u[MAXN];F.rows(L,u);
            Node Y;Y.G=child(X.C,u,h);cover(Y.G,Y.C);CHECK(Y.C.nu);
            Y.A=lift(stabOf(F,st,L),X.G,Y.G);
            Found g;u64 k=locate(Y,rest,0,index,g);
            if(g.ok){print(g.G);return 0;}
            CHECK(k<=index);index-=k;
        }
        CHECK(false);
    }else if(mode=="parents"){           // check the stabilizer orders
        auto v=bases(d,e);U mass=0;
        for(auto& b:v){Node X;root(d,e,b,X);CHECK(glorder(d)%X.A.sord==0);mass+=glorder(d)/X.A.sord;}
        printf("%d %d %zu %llu\n",d,e,v.size(),(unsigned long long)mass);
    }else CHECK(false);
}
