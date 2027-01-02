#ifdef NDEBUG
#error assertions required
#endif
#include "hoch_pc.hpp"
#include <numeric>

string decimal(U v){
    if(!v)return "0";
    string s;
    while(v){s.push_back(char('0'+v%10));v/=10;}
    reverse(s.begin(),s.end());return s;
}
void increment(U& s,U x,u64 w=1){
    U z; assert(!__builtin_mul_overflow(x,U(w),&z));
    assert(!__builtin_add_overflow(s,z,&s));
}
// One echelon matrix per subspace. For each pivot set the bits of a
// consecutive run of integers encode all possible free entries.
template<class Callback> inline void subspaces(int t,int h,u64 start,u64 end,u64 stride,Callback visit){
    assert(t<32&&h<=6&&stride);
    u32 row[6],pivot[6],mask[6];int shift[6];
    u64 offset=0,next=start;
    for(u32 p=unit(h)-1;p<unit(t)&&next<end;){
        int i=0,bits=0;
        BITS(a,p){
            pivot[i]=a&-a;mask[i]=(unit(t)-2*pivot[i])&~p;
            shift[i]=bits;bits+=__builtin_popcount(mask[i]);i++;
        }
        assert(i==h&&bits<63);
        u64 stop=offset+one(bits);
        for(;next<min(stop,end);next+=stride){
            u64 z=next-offset;
            for(i=0;i<h;i++)row[i]=pivot[i]|deposit(z>>shift[i],mask[i]);
            visit(row);
        }
        offset=stop;
        u32 u=p&-p,v=p+u;
        p=v|(((p^v)>>2)>>loBit(u));
    }
    assert(next>=end);
}

inline u64 two(int i){return one(i);}
#define LOOP(i,s) BITS(i,s)
#include "polynom.hpp"
#include "bool.hpp"
#include "compress.hpp"
#include "vier.hpp"
struct ProfileRun{
    u64 frames=0,acts=0,nodes[14]{};
    int mx[14]{};
    U total=0;
    void plus(const ProfileRun& b){
        frames+=b.frames;acts+=b.acts;
        for(int i=1;i<14;i++){
            mx[i]=max(mx[i],b.mx[i]);nodes[i]+=b.nodes[i];
        }
    }
    void show(ostream& f,int c)const{
        f<<frames<<" "<<acts;
        for(int i=1;i<=c-2;i++)f<<" "<<nodes[i]<<"/"<<mx[i];
    }
};
struct Engine:PC{
    ProfileRun stats;
    bool symbolic,chains=getenv("CHAINS")!=nullptr;
    using Group=vector<Map>;
    Engine(const Profile& a,bool sym):PC(a),symbolic(sym){}
    // For the identity, the last translation matrix is affine in the
    // penultimate tail. Each image change raises weight by at least one.
    U finish(int t,int s,const U* forms,const Group& h){
        const auto& cols=X[t];int a=h.size(),q=a+shift[t+1].size(),m=X[t+1].size();
        assert(q<64&&m<64&&s<63&&2*t>t+1);
        images(id);
        for(int i=0;i<a;i++)for(int j=0;j<n;j++)
            BITS(b,u32(h[i][j]^id[j]))im[j][low(b)]|=big(i);
        for(int i=a;i<q;i++){auto [j,r]=shift[t+1][i-a];im[j][r]|=big(i);}
        u64 val[64][64],curr[64],prev=0;U total=0;
        for(int bit=0;bit<=s;bit++){
            U v=1|(bit?big(bit):0);
            for(size_t i=0;i<cols.size();i++)at(cols[i])=-U(parity(forms[i]&v));
            int j=0;
            errors(t+1,[&](U x,int){
                assert(!(x>>q));
                if(bit)val[bit-1][j]=u64(x)^curr[j];
                else curr[j]=x;
                j++;
            });
            assert(j==m);
        }
        clear(t);
        for(u64 x=0;x<one(s);x++){
            if(x){auto& row=val[low(x)];for(int j=0;j<m;j++)curr[j]^=row[j];}
            u64 piv[64]{};int rank=0;
            for(int j=0;j<m;j++){
                u64 y=curr[j];
                while(y){
                    int k=high(y);
                    if(!piv[k]){piv[k]=y;rank++;break;}
                    y^=piv[k];
                }
            }
            stats.mx[t+1]=max(stats.mx[t+1],m-rank);
            increment(total,big(m-rank));
        }
        stats.nodes[t+1]+=one(s);
        return total;
    }
    struct Lift{
        u64 left[64]{},piv=0;U right[64]{};
        void put(u64 y,U v,Aff& eq){
            while(y){
                int j=high(y);
                if(!left[j]){left[j]=y;right[j]=v;piv|=one(j);return;}
                y^=left[j];v^=right[j];
            }
            eq.put(v);
        }
        u64 back(u64 a,U x)const{
            BITS(b,piv){
                int i=low(b);
                if(parity(x&right[i])^par(a&left[i]))a|=one(i);
            }
            return a;
        }
    };
    U solve(int t,const Map& g,const Map& diag,const Group& h){
        stats.nodes[t]++;
        const auto& cols=X[t];
        int m=cols.size(),a=h.size(),q=a+shift[t].size();
        assert(q<64);
        Aff eq;
        for(int i=0;i<m;i++)at(cols[i])=big(i);
        if(t==1)eq=initial;
        else for(int w=3;w<=c-t;w++){
            triple(w,w+t,[&](U x){eq.put(Aff::form(x));});
            if(eq.bad){clear(t);return 0;}
        }
        // Lift the unipotent generators and the new elementary changes.
        images(id);
        for(int i=0;i<a;i++)for(int j=0;j<n;j++)
            BITS(b,u32(h[i][j]^id[j]))im[j][low(b)]|=big(i);
        for(int i=a;i<q;i++){
            auto [j,s]=shift[t][i-a];im[j][s]|=big(i);
        }
        u64 rows[128],via[128]{},pivot[64]{};
        int r=0,rank=0;
        errors(t,[&](U x,int j){assert(!(x>>q));rows[r++]=x;});
        assert(r==m);
        for(int j=0;j<m;j++){
            u64 y=rows[j];
            while(y){
                int l=high(y);
                if(!pivot[l]){pivot[l]=y;eq.put(big(j));rank++;break;}
                y^=pivot[l];
            }
        }
        if(eq.bad){clear(t);return 0;}
        bool trivial=diag==id;
        Lift lift;
        if(trivial&&t==c-2){
            clear(t);
            stats.mx[t]=max(stats.mx[t],m-rank);
            return big(m-rank);
        }
        if(!trivial){
            for(int i=0;i<m;i++){
                int j=cols[i].s;BITS(b,u32(diag[j]))via[i+low(b)-j]^=rows[i];
            }
            images(g);r=0;
            errors(t,[&](U x,int j){lift.put(via[r++],Aff::form(x),eq);});
        }else{
            for(int i=0;i<m;i++)lift.put(rows[i],0,eq);
        }
        clear(t);
        if(eq.bad)return 0;
        U forms[128];
        int dim0=eq.solution(forms,m);
        stats.mx[t]=max(stats.mx[t],dim0);
        if(t==c-2)return big(dim0);
        assert(__builtin_popcountll(lift.piv)==rank&&dim0<63);
        auto apply=[&](Map u,u64 code,bool outer=false){
            BITS(b,code){
                int i=low(b);
                if(i<a)u=prod(u,h[i],t);
                else{auto [j,s]=shift[t][i-a];u[j]^=outer?diag[s]:unit(s);}
            }
            return u;
        };
        Group next;next.reserve(q-rank);
        BITS(b,(one(q)-1)^lift.piv)next.push_back(apply(id,lift.back(b&-b,0)));
        if(trivial&&t==c-3&&t>=2&&dim0>=3&&X[t+1].size()<64)return finish(t,dim0,forms,next);
        U ans=0;
        for(u64 val=0;val<one(dim0);val++){
            U z=0;
            for(int i=0;i<m;i++){
                bool bit=parity(forms[i]&((U(val)<<1)|1));
                at(cols[i])=-U(bit);
                if(bit)z|=big(i);
            }
            Map up=trivial?id:apply(g,lift.back(0,z|Aff::C),true);
            increment(ans,solve(t+1,up,diag,next));
        }
        clear(t);
        return ans;
    }
    #include "anbau.hpp"
    Aff initial;
    bool full=false;
    void frame(int w,const vector<Diag>& gs){
        if(w>c){
            stats.frames++;
            Aff eq;
            for(int i=0;i<int(X[1].size());i++)at(X[1][i])=big(i);
            for(int v=3;v<c&&!eq.bad;v++)triple(v,v+1,[&](U x){eq.put(Aff::form(x));});
            clear(1);
            if(eq.bad)return;
            initial=eq;
            auto visit=[&](const Diag& g,u64 weight){
                stats.acts++;
                auto count=symbolic?anbau(g.g):solve(1,g.g,g.g,{});
                increment(stats.total,count,weight);
            };
            if(full)byClass(gs.size(),d,[&](int i){
                Matrix m;copy_n(gs[i].g.begin(),d,m.col);return m;
            },[&](int i,u64 w){
                assert(gs[i].w==gs[0].w&&w<=UINT64_MAX/gs[0].w);
                visit(gs[i],gs[0].w*w);
            });
            else for(auto& g:gs)visit(g,g.w);
            return;
        }
        auto kernel=lines(w);
        // For noncyclic chains, all leading squares vanish. Intersect
        // before enumerating lines. This is an invariant subspace.
        if(chains){
            assert(dim[w]==1);
            u32 mask=0;
            for(int i=0;i<int(R[w].size());i++)if(R[w][i].j==R[w][i].i)mask|=unit(i);
            u32 piv[32]={};vector<u32> keep;
            for(u32 v:kernel){
                while(v&mask){
                    auto j=low(v&mask);
                    if(!piv[j]){piv[j]=v;break;}
                    v^=piv[j];
                }
                if(!(v&mask))keep.push_back(v);
            }
            kernel.swap(keep);
        }
        int k=dim[w],t=kernel.size();
        if(t<k)return;
        assert(t<32);
        U limit=1;
        for(int i=1;i<=k;i++){
            limit*=one(t-k+i)-1;
            assert(!(limit%(one(i)-1)));limit/=one(i)-1;
        }
        assert(!(limit>>64));
        Piv<u32> co;for(int i=0;i<t;i++)co.add(kernel[i],unit(i));
        subspaces(t,k,0,u64(limit),1,[&](auto v){
            u32 row[6];Piv<u32> sub;
            for(int i=0;i<k;i++){row[i]=app(kernel.data(),v[i]);sub.add(row[i],unit(i));}
            if(chains&&w==3){
                Piv<u32> span;
                for(int j=d;j<start[3];j++){
                    u32 x=0;
                    for(int i=0;i<d;i++)if(row[0]&unit(pos[j][i]))x|=unit(i);
                    span.add(x);
                }
                if(span.rank!=2)return;
            }
            for(int i=0;i<(int)R[w].size();i++){
                auto [j,u]=R[w][i];
                for(int s=0;s<k;s++)rel[j][u][start[w]+s]=-U((row[s]>>i)&1);
            }
            vector<Diag> ng;ng.reserve(gs.size());
            for(auto& g:gs){
                Diag z=g;bool ok=true;u32 out[6];
                for(int i=0;i<k;i++){
                    u32 x=out[i]=g.id?row[i]:transform(w,g.g,row[i]);u32 y=sub.project(x);
                    if(x){ok=false;if(!full)break;}
                    BITS(a,y)z.g[start[w]+low(a)]|=unit(start[w]+i);
                }
                if(ok)ng.push_back(z);
                else if(full){
                    for(int i=0;i<k;i++)out[i]=co.coords(out[i]);
                    for(int i=0;i<k;i++){
                        int j=i;
                        for(int l=i+1;l<k;l++)if(low(out[l])<low(out[j]))j=l;
                        swap(out[i],out[j]);u32 pivot=out[i]&-out[i];
                        for(int l=0;l<k;l++)if(l!=i&&(out[l]&pivot))out[l]^=out[i];
                    }
                    if(lexicographical_compare(out,out+k,v,v+k))return;
                }
            }
            if(!full&&ng.empty())return;
            assert(!ng.empty());
            if(full){
                assert(gs.size()%ng.size()==0);
                for(auto& a:ng)a.w*=gs.size()/ng.size();
            }
            frame(w+1,ng);
        });
    }
    void run(const Parent& p){
        if(chains){
            // A nonzero C must have at least a plane of linear multiples
            // inside E. This implies at least two independent syzygies.
            if(p.t<2)return;
            Piv<u32> E;for(auto u:p.q)E.add(u);
            bool ok=false;
            for(u32 C=1;C<unit(d)&&!ok;C++){
                Piv<u32> factors;
                for(int i=0;i<d;i++){
                    u32 x=0;BITS(b,C)x^=unit(mon[i][low(b)]);
                    factors.add(E.rem(x));
                }
                ok=factors.rank<=d-2;
            }
            if(!ok)return;
        }
        Key key={p.order,p.id};
        vector<Diag> gs;
        Base b{};b.init(p,dim[3]);
        for(auto [j,i]:R[2]){
            BITS(s,b.q[mon[i][j]])rel[j][i][d+low(s)]=~U(0);
        }
        auto insert=[&](const vector<int>& u,u64 w){
            auto a=b.make(u,w);Diag g{};g.w=w;g.id=a.identity;
            for(int i=0;i<d;i++)g.g[i]=a.G.col[i];
            for(int i=0;i<b.e;i++)g.g[d+i]=a.H.col[i]<<d;
            gs.push_back(g);
        };
        full=p.orderGL<=1536||!table.contains(key);
        if(!full){
            assert(ord.at(key)==p.orderGL);
            for(auto& [w,u]:table.at(key))insert(u,w);
        }else{
            assert(p.orderGL<=1600);
            for(auto& u:aut_matrices(d,p.q))insert(u,1);
            assert(gs.size()==p.orderGL);
        }
        frame(3,gs);

        if(stats.total%p.orderGL){cerr<<"Rest "<<p.id<<" "<<decimal(stats.total)<<" / "<<p.orderGL<<"\n";abort();}
    }
};
void run(const Profile& a,bool symbolic){
    prepare(a.d);
    vector<const Parent*> ps;
    for(auto& p:lists.at({a.d,a.e}))if(p.t>=a.name[2]-'0')ps.push_back(&p);
    int z=ps.size();
    vector<ProfileRun> st(z);
    #pragma omp parallel for schedule(dynamic,1)
    for(int i=0;i<z;i++){
        Engine engine(a,symbolic);
        engine.run(*ps[i]);
        st[i]=engine.stats;
    }
    ProfileRun all;
    for(int i=0;i<z;i++){
        all.plus(st[i]);
        assert(st[i].total%ps[i]->orderGL==0);
        increment(all.total,st[i].total/ps[i]->orderGL);
    }
    if(a.ref!="-")assert(a.ref==decimal(all.total));
    cout<<a.name<<" "<<decimal(all.total)<<" "<<a.ref<<" "<<ps.size()<<" "<<st.size()<<" ";
    all.show(cout,a.c);cout<<endl;
}
int main(int argc,char** argv){
    assert(argc==3);
    read_data();
    string prefix=argv[1];
    assert(prefix=="hoch_symbolic_"||prefix=="hoch_fast_"||prefix=="four_");
    istringstream in(argv[2]);string s;
    while(in>>s){
        auto it=find_if(plan.begin(),plan.end(),[&](auto& a){return a.name==s;});
        assert(it!=plan.end());
        if(prefix=="four_"){assert(s.size()==4);four(*it,prefix);}
        else run(*it,prefix=="hoch_symbolic_");
    }
}
