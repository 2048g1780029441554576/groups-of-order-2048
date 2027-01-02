#include "graph.hpp"
#include "planes.hpp"
struct Row{u64 o=0,n=0;U z=0;};
Row solve(const Parent& p,int h){
    Data b(p);Row out;
    auto visit=[&](const vector<int>& g,u64 w){
        bool id=true;for(int i=0;i<b.d;i++)id&=g[i]==(1<<i);
        if(id&&b.t==h&&h*b.f<64){
            assert(w==1);
            SpanK<u64> image;
            for(int j=0;j<b.d*b.e;j++){
                u64 v=0;
                for(int i=0;i<h;i++)v|=u64(b.lift[i][j])<<(i*b.f);
                image.add(v);
            }
            inc(out.z,b3(h*b.f-image.r));out.o++;out.n++;return;
        }
        if(id&&h==2&&b.f<=6&&b.t>=6){
            assert(w==1);inc(out.z,identityPlanes(b));out.o++;out.n++;return;
        }
        Action a(b,h,g);U v=a.solve();
        if(getenv("QUER") && b.t>=2 && b.d*b.e<=16 && b.t<=8 && gaussian(b.t,h)<200000 && b.f<=10) assert(v==a.sockel());
        inc(out.z,v,w);
        out.o+=w;out.n++;
    };
    Key key={p.order,p.id};
    gruppen2048_aut_list::Solver solver(p.d,p.q);
    if(table.count(key)){for(auto& [w,g]:table.at(key))visit(g,w);}
    else if(p.orderGL==1){
        vector<int> g(p.d);for(int i=0;i<p.d;i++)g[i]=1<<i;
        visit(g,1);
    }else for(auto& g:solver.collect())visit(g,1);
    assert(out.o==p.orderGL&&out.o==solver.order()&&out.z%out.o==0);
    return out;
}
void run(const Profile& a){
    auto start=omp_get_wtime();clock_t before=clock();
    vector<const Parent*> ps;
    for(auto& p:lists.at({a.d,a.e}))if(p.t>=a.h)ps.push_back(&p);
    int n=ps.size();assert(n>0 || (a.d==3&&a.e==3&&a.h==7));
    vector<Row> r(n);
    #pragma omp parallel for schedule(dynamic,16)
    for(int i=0;i<n;i++)r[i]=solve(*ps[i],a.h);
    U ans=0;u64 ng=0;
    for(auto x:r){assert(x.o&&x.z%x.o==0);inc(ans,x.z/x.o);ng+=x.n;}
    ostringstream s;
    s<<a.name()<<" "<<decimal(ans)<<" "<<a.ref<<" "<<n<<" "<<ng<<" "<<fixed<<setprecision(5)<<(clock()-before)/double(CLOCKS_PER_SEC)<<" "<<omp_get_wtime()-start<<" "<<mem()<<endl;
    cout<<s.str()<<flush;if(a.ref!="-")assert(parse(a.ref)==ans);

}
int main(int argc,char** argv){
    assert(argc>=3);read_data(); read_modules();
    for(int h=1;h<=4;h++)classes[h]=glclasses(h);
    string sel=argv[2];
    for(auto& a:plan)if((getenv("WEIT")?a.d+a.e>9:a.d+a.e<=9)&&(sel=="all"||(sel=="eich"&&a.ref!="-")||(sel=="ziel"&&a.ref=="-")||sel.find(a.name())!=string::npos))
        run(a);
}
