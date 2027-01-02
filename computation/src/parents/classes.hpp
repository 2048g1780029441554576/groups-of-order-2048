// Weighted conjugacy representatives of the stabilizer of a quadratic space.
#include "quadrics.hpp"
#include "aut_list.hpp"
#include <fstream>
#include <unordered_set>
#include <omp.h>
using V=vector<int>;
using Matrix=array<unsigned char,8>;
using Class=pair<u64,Matrix>;
using List=vector<Class>;
List rational[8];
int act(const Matrix& g,int x){
    int y=0;
    for(;x;x&=x-1)y^=g[bit(x)];
    return y;
}
Matrix mul(const Matrix& a,const Matrix& b,int n){
    Matrix z{};
    for(int i=0;i<n;i++)z[i]=act(a,b[i]);
    return z;
}
Matrix eye(int n){
    Matrix z{};for(int i=0;i<n;i++)z[i]=1<<i;
    return z;
}
Matrix inverse(const Matrix& g,int n){
    Matrix v{};
    for(int i=1;i<(1<<n);i++){
        int y=act(g,i);assert(y);
        if(!(y&(y-1)))v[bit(y)]=i;
    }
    assert(mul(g,v,n)==eye(n));return v;
}
struct Hash {
    size_t operator()(const Matrix& m) const{
        u64 x;__builtin_memcpy(&x,m.data(),8);
        return (x*0x9e3779b97f4a7c15ULL)>>16;
    }
};
List conjugacy(const vector<V>& all,int n){
    vector<Matrix> group;
    for(auto& col:all){
        Matrix m{};copy(col.begin(),col.end(),m.begin());group.push_back(m);
    }
    // A transversal for the images of one basis vector at a time,
    // built from the last point stabilizer upwards.
    vector<Matrix> gens,inv;
    u64 order=1;
    for(int i=n-1;i>=0;i--){
        bool seen[128]{};seen[1<<i]=true;V orbit{1<<i};
        for(auto& m:group){
            if(seen[m[i]])continue;
            int k=0;while(k<i&&m[k]==(1<<k))k++;
            if(k!=i)continue;
            gens.push_back(m);inv.push_back(inverse(m,n));
            for(size_t j=0;j<orbit.size();j++)for(auto& g:gens){
                int y=act(g,orbit[j]);
                if(!seen[y]){seen[y]=true;orbit.push_back(y);}
            }
        }
        order*=orbit.size();
    }
    assert(order==all.size());
    unordered_set<Matrix,Hash> seen;seen.reserve(order);
    List out;
    for(auto& m:group)if(seen.insert(m).second){
        vector<Matrix> q{m};
        for(size_t j=0;j<q.size();j++)for(size_t k=0;k<gens.size();k++){
            Matrix z=mul(gens[k],mul(q[j],inv[k],n),n);
            if(seen.insert(z).second)q.push_back(z);
        }
        assert(order%q.size()==0);
        out.emplace_back(q.size(),m);
    }
    assert(seen.size()==order);
    return out;
}
List classes(int d,const V& q,u64 order){
    // Split off R = { x : Q(x)=0 and B(x,-)=0 }. This leaves a small
    // group on V/R even when the stabilizer has billions of elements.
    int Q[128]{},N=1<<d;
    for(int x=1;x<N;x++){
        int i=bit(x),y=x&(x-1),f=1<<i;
        for(int z=y;z;z&=z-1)f^=1<<mon[i][bit(z)];
        Q[x]=Q[y];
        for(int j=0;j<int(q.size());j++)Q[x]^=__builtin_parity(f&q[j])<<j;
    }
    Span s;Matrix basis{};
    for(int x=1;x<N;x++)if(!Q[x]){
        int i=0;while(i<d&&Q[x^(1<<i)]==Q[1<<i])i++;
        if(i==d){
            int k=s.rank;s.add(x);
            if(s.rank>k)basis[d-k-1]=x;
        }
    }
    int r=s.rank,b=d-r;assert(b>=2&&r<=5);
    for(int i=0;i<d;i++){
        int k=s.rank;s.add(1<<i);if(s.rank>k)basis[k-r]=1<<i;
    }
    Matrix inv=inverse(basis,d);
    V a(q.size());int pos=0;
    auto put=[&](int x){
        for(int y=x;y;y&=y-1)a[bit(y)]|=1<<pos;
        pos++;
    };
    for(int i=0;i<b;i++)put(Q[basis[i]]);
    for(int i=0;i<b;i++)for(int j=i+1;j<b;j++)
        put(Q[basis[i]^basis[j]]^Q[basis[i]]^Q[basis[j]]);
    auto all=aut_matrices(b,a);
    assert(order==all.size()*gl(r)*(1ULL<<(r*b)));
    List out;u64 mass=0;
    for(auto [w,g]:conjugacy(all,b))for(auto [v,h]:rational[r]){
        // In [g 0; X h], conjugation by a shear adds Yg+hY to X.
        auto right=[&](int x,const Matrix& u){
            int z=0;
            for(int j=0;j<b;j++)for(int l=u[j];l;l&=l-1)
                z^=((x>>(r*bit(l)))&((1<<r)-1))<<(r*j);
            return z;
        };
        auto left=[&](int x,const Matrix& u){
            int z=0;for(int j=0;j<b;j++)z|=act(u,(x>>(r*j))&((1<<r)-1))<<(r*j);
            return z;
        };
        Span span;
        for(int i=0;i<b*r;i++)span.add(right(1<<i,g)^left(1<<i,h));
        // Any subgroup of the diagonal centralizer gives valid weights.
        vector<Matrix> L,D;
        for(int i=0;i<r;i++)for(int j=0;j<r;j++)if(i!=j){
            Matrix u=eye(r);u[i]^=1<<j;
            if(mul(u,h,r)==mul(h,u,r))L.push_back(u);
        }
        if(r)for(auto& x:all){
            Matrix u{};copy(x.begin(),x.end(),u.begin());
            if(mul(u,g,b)==mul(g,u,b))D.push_back(u);
        }
        bool used[4096]{};assert(b*r<=12);
        for(int x=0;x<(1<<(b*r));x++)if(!used[x]&&span.project(x)==unsigned(x)){
            used[x]=true;V todo{x};
            auto insert=[&](int y){
                int z=span.project(y);
                if(!used[z]){used[z]=true;todo.push_back(z);}
            };
            for(size_t i=0;i<todo.size();i++)if(todo[i]){
                for(auto& l:L)insert(left(todo[i],l));
                for(auto& z:D)insert(right(todo[i],z));
            }
            Matrix m=g;
            for(int i=0;i<b;i++)m[i]|=((x>>(i*r))&((1<<r)-1))<<b;
            for(int i=0;i<r;i++)m[b+i]=h[i]<<b;
            U value=(U(w)*v*todo.size())<<span.rank;assert(value<=order);
            u64 weight=value;
            assert(weight&&weight<=order-mass);mass+=weight;
            out.emplace_back(weight,mul(basis,mul(m,inv,d),d));
        }
    }
    assert(mass==order);return out;
}
void writeClasses(int d){
    prepare(d);
    ifstream f("work/k3_gl");int n;u64 w;
    while(f>>n>>w&&n<=5){
        Matrix g{};int x;
        for(int i=0;i<n;i++){f>>x;assert(f&&x>0&&x<(1<<n));g[i]=x;}
        rational[n].emplace_back(w,g);
    }
    for(int i=0;i<=5;i++){
        u64 z=0;for(auto [m,g]:rational[i])z+=m;assert(z==gl(i));
    }
    for(int e=2;e<=min(d*(d+1)/2,9-d);e++){
        ifstream rows("work/p"+to_string(d)+to_string(e));assert(rows);
        int id,t,last=0;n=d+e;u64 order;
        while(rows>>id>>t>>order){
            V q(e);for(auto& x:q){rows>>x;assert(rows&&x>0);}
            assert(order&&id==++last&&t>0&&t<=15);
            if(order<=192)continue;
            assert(order==aut_order(d,q));
            auto list=classes(d,q,order);
            cout<<n<<" "<<id<<" "<<d<<" "<<order<<" "<<list.size()<<"\n";
            for(auto& [size,g]:list){
                cout<<size;for(int i=0;i<d;i++)cout<<" "<<int(g[i]);
                cout<<"\n";
            }
        }
        assert(last&&rows.eof());
    }
}
