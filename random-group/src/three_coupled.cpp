// Three layers, last one of dimension h>=2. Without arguments: print the positive fixed point
// weights of every parent. With arguments: print the matrices of one chosen action.
#include "core/graph.hpp"
#include "core/planes.hpp"

// Same fixed point equation as in Action::direct. Used when rejection would be too slow:
// choose an interval by its exact length and print the corresponding basis.
void select_space(const Action& a,U index,U expected){
    const int h=a.h,t=a.t,f=a.f;
    assert(h*f<128&&t<=15&&index<expected);
    vector<u32> tu(b1(t)),cu(b1(t));
    vector<array<u32,32>> ju(b1(t));
    for(u32 i=1;i<b1(t);i++){
        int j=lo(i);u32 v=i&(i-1);
        tu[i]=tu[v]^a.T[j];cu[i]=cu[v]^a.C[j];
        for(int m=0;m<a.d*a.e;m++)ju[i][m]=ju[v][m]^a.p.lift[j][m];
    }
    U total=0;vector<u32> chosen;u64 seen=0;
    spaces(t,h,[&](const u32* row){
        seen++;
        U mat[8]{},rhs=0;
        for(int i=0;i<h;i++){
            u32 x=tu[row[i]];
            for(int j=0;j<h;j++)if(x&(row[j]&-row[j])){
                x^=row[j];mat[j]|=b3(i*f);
            }
            if(x)return;
            rhs|=U(cu[row[i]])<<(i*f);
        }
        SpanK<U> s;
        for(int i=0;i<h;i++)for(int l=0;l<f;l++)
            s.add((U(a.A[l])<<(i*f))^(mat[i]<<l));
        for(int m=0;m<a.d*a.e&&s.r<f*h;m++){
            U x=0;
            for(int i=0;i<h;i++)x|=U(ju[tu[row[i]]][m])<<(i*f);
            s.add(x);
        }
        if(s.add(rhs))return;
        U w=b3(h*f-s.r);
        if(index>=total&&index-total<w)chosen.assign(row,row+h);
        inc(total,w);
    });
    assert(seen==gaussian(t,h)&&total==expected&&int(chosen.size())==h);
    for(u32 x:chosen)cout<<x<<" ";
    cout<<"\n";
}

void census(const Parent& p,int h){
    Data b(p);
    U total=0;u64 mass=0;
    auto visit=[&](const vector<int>& g,u64 w){
        bool id=true;for(int i=0;i<b.d;i++)id&=g[i]==(1<<i);
        U v;
        if(id&&h==2&&b.f<=6&&b.t>=6)v=identityPlanes(b);
        else v=Action(b,h,g).solve();
        inc(total,v,w);
        assert(w<=p.orderGL-mass);mass+=w;
        if(v){
            u64 mat=0;
            for(int i=0;i<p.d;i++)mat|=u64(g[i])<<(p.d*i);
            cout<<h<<" "<<p.id<<" "<<p.orderGL<<" "<<mat<<" "<<decimal(v)<<" "<<w<<"\n";
        }
    };
    Key key={p.order,p.id};
    aut_list::Solver solver(p.d,p.q);
    if(table.count(key)){for(auto& [w,g]:table.at(key))visit(g,w);}
    else if(p.orderGL==1){
        vector<int> g(p.d);for(int i=0;i<p.d;i++)g[i]=1<<i;
        visit(g,1);
    }else for(auto& g:solver.collect())visit(g,1);
    assert(mass==p.orderGL&&mass==solver.order()&&total%mass==0);
}
int main(int argc,char**argv){
    if(argc==1){
        read_data();read_modules();
        for(int h=1;h<=4;h++)classes[h]=glclasses(h);
        for(auto& [key,ps]:lists)for(auto a:plan)if(key==Key(a.d,a.e)){
            for(auto& p:ps)if(p.t>=a.h)census(p,a.h);
        }
    }else{
        assert(argc>=6);
        Parent p{};int d=stoi(argv[1]),h=stoi(argv[2]);
        u64 mat=stoull(argv[3]);
        p.d=d;assert(2<=d&&d<=7&&2<=h&&h<=5);
        bool select=string(argv[4])=="select";
        for(int i=select?7:4;i<argc;i++)p.q.push_back(stoi(argv[i]));
        p.kernel=pc_kernel(p);p.t=p.kernel.size();
        vector<int> g(d);
        for(int i=0;i<d;i++)g[i]=(mat>>(i*d))&((1<<d)-1);
        Data b(p);Action a(b,h,g);
        if(select){select_space(a,parse(argv[5]),parse(argv[6]));return 0;}
        auto dump=[](auto data,int n){for(int i=0;i<n;i++)cout<<data[i]<<" ";cout<<"\n";};
        dump(b.ker,b.t);dump(b.sel,b.f);dump(a.A,b.f);dump(a.T,b.t);dump(a.C,b.t);
        for(int i=0;i<b.t;i++)dump(b.lift[i],b.d*b.e);
    }
}
