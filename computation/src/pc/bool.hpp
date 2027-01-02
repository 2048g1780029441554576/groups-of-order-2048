#include <unordered_map>
#pragma once
// ANF im booleschen Polynomring. Eine Maske je Monom, 0 bezeichnet die Eins.
#include "terms.hpp"
struct BWord{
    BP v[14];
    BP& operator[](int i){return v[i];}
    const BP& operator[](int i)const{return v[i];}
};
struct Algebra{
    static int deg(u64 x){return __builtin_popcountll(x);}
    static U solve(vector<BP> eq,u64 vars,int lim=0){
        vector<BP> piv;
        for(;;){
            piv.clear();
            unordered_map<u64,int> basis;
            u64 bit=0;BP repl;
            for(auto& row:eq){
                while(row){
                    u64 m=0;int d=0;
                    for(u64 x:row.m)if(deg(x)>=d){m=x;d=deg(x);}
                    if(!d)return 0;
                    if(d==1){bit=m;repl=row^BP(m);break;}
                    auto [it,ok]=basis.emplace(m,piv.size());
                    if(ok){piv.push_back(row);break;}
                    row^=piv[it->second];
                }
                if(bit)break;
            }
            if(!bit)break;
            assert(vars&bit);vars^=bit;
            for(auto& row:eq)row.sub(bit,repl);
        }
        int n=deg(vars);
        if(piv.empty())return big(n);
        int score[64]{},degree=0;
        for(auto& v:piv)for(u64 x:v.m){
            int d=deg(x);degree=max(degree,d);
            if(d>1){BITS(a,x)score[low(a)]+=d>2?1000:1;}
        }
        if(degree==2&&piv.size()<=63){
            Poly q(n,0);
            for(auto& row:piv){
                u64 bit=one(q.m++);
                for(u64 x:row.m){
                    if(!x){q.constant^=bit;continue;}
                    u64 y=extract(x,vars);int i=low(y);y&=y-1;
                    if(!y){q.single[i]^=bit;continue;}
                    int j=low(y);
                    if(!(q.near[i]&one(j)))q.edge[i][j]=q.edge[j][i]=0;
                    q.near[i]|=one(j);q.near[j]|=one(i);
                    q.edge[i][j]^=bit;q.edge[j][i]^=bit;
                }
            }
            u64 cover=0;
            for(;;){
                int best=0,i0=-1;
                for(int i=0;i<n;i++)if(!(cover&one(i))){
                    int d=deg(q.near[i]&~cover);
                    if(d>best){best=d;i0=i;}
                }
                if(i0<0)break;
                cover|=one(i0);
            }
            if(getenv("MON")&&!lim)cerr<<"ANF "<<n<<" "<<q.m<<" "<<deg(cover)<<endl;
            if(min(deg(cover),q.m)<=17)return deg(cover)<=q.m?q.split(cover):q.fourier();
        }
        u64 b=one(max_element(score,score+64)-score);
        assert(b&vars);
        auto p=piv;
        for(auto& v:p)v.sub(b,BP());
        for(auto& v:piv)v.sub(b,BP(0));
        return solve(move(p),vars^b,lim+1)+solve(move(piv),vars^b,lim+1);
    }
};
