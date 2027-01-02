// All solvers consume the same orbit and class records for one pair (d,e).
struct Parent : Input {int t;u64 orderGL;
#ifdef GRAPH
    vector<u64> kernel;
#endif
};
using Key=pair<int,int>;
using Cl=pair<u64,vector<int>>;
map<Key,vector<Cl>> table;
map<Key,u64> ord;
map<Key,vector<Parent>> lists;
vector<Profile> plan;
void parents(){
    const char* dims=getenv("DIMS");assert(dims&&strlen(dims)==2);
    int d=dims[0]-'0',e=dims[1]-'0',n=d+e;
    assert(2<=d&&d<=7&&2<=e&&e<=6&&n<=9&&e*(d+1)<32);
    ifstream classes("work/c"+to_string(d)),rows("work/p"+string(dims));
    assert(rows&&classes);
    int m,id,k,z;u64 o;
    while(classes>>m>>id>>k>>o>>z){
        assert(k==d&&z>0&&o>192&&o<=1ULL<<48);
        u64 mass=0;Key key{m,id};
        assert(!table.contains(key));
        ord[key]=o;auto& v=table[key];
        for(int i=0;i<z;i++){
            u64 w;classes>>w;vector<int> g(d);
            for(int& x:g){classes>>x;assert(classes&&x>0&&x<(1<<d));}
            assert(w&&w<=o-mass);mass+=w;v.emplace_back(w,move(g));
        }
        assert(mass==o);
    }
    assert(classes.eof());
    int last=0;
    while(rows>>id){
        Parent p;p.order=n;p.id=id;p.d=d;p.q.resize(e);
        rows>>p.t>>p.orderGL;
        for(int& x:p.q){rows>>x;assert(rows&&x>0&&x<(1<<(d*(d+1)/2)));}
        assert(id==++last&&p.orderGL&&p.t>=1&&p.t<=15);
        Key key{n,id};
        if(p.orderGL>192)assert(ord.at(key)==p.orderGL);
        else assert(!table.contains(key));
#ifdef GRAPH
        p.kernel=pc_kernel(p);assert(int(p.kernel.size())==p.t);
#else
        assert(int(syzygies(d,p.q).size())==p.t);
        assert(aut_order(d,p.q)==p.orderGL);
#endif
        lists[{d,e}].push_back(move(p));
    }
    assert(rows.eof()&&last);
}
