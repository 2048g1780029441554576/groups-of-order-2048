#pragma once
#include "../arithmetic.hpp"
// Matrices: n consecutive columns of n bits, acting on column vectors.
inline z eye(int n){z x=0;for(int i=0;i<n;i++)x|=z(1)<<(i*(n+1));return x;}
inline u col(z a,int n,int i){return (a>>(n*i))&((1u<<n)-1);}
inline u act(z a,int n,u x){
    u y=0;for(;x;x&=x-1)y^=col(a,n,bit0(x));return y;
}
inline z times(z a,z b,int n){
    z c=0;for(int i=0;i<n;i++)c|=z(act(a,n,col(b,n,i)))<<(n*i);
    return c;
}
inline z transpose(z a,int n){
    z b=0;
    for(int i=0;i<n;i++)for(u x=col(a,n,i);x;x&=x-1)b|=z(1)<<(bit0(x)*n+i);
    return b;
}
inline z inv(z a,int n){
    u m[10]={};
    for(int i=0;i<n;i++){
        u x=col(a,n,i)|(1u<<(n+i));
        while((x&((1u<<n)-1))&&m[bit0(x)])x^=m[bit0(x)];
        if(!(x&((1u<<n)-1)))return 0;
        m[bit0(x)]=x;
    }
    z b=0;
    for(int i=n-1;i>=0;i--){
        u y=m[i]^(1u<<i);
        while(y&((1u<<n)-1))y^=m[bit0(y)];
        m[i]=y^(1u<<i);b|=z(y>>n)<<(n*i);
    }
    return b;
}
// Adapted from block.hpp for general linear groups up to degree ten.
z parse128(const string& s){
    assert(!s.empty());z v=0;
    for(char c:s){
        assert(c>='0'&&c<='9');
        v=product(v,10);plusEq(v,c-'0');
    }
    return v;
}
struct Cls{z mat,size;vector<z> commute;};
vector<Cls> glclasses[11];
void readgl(){
    ifstream f("work/e_gl");
    int n,k;string a,s;
    while(f>>n>>s>>a>>k){
        assert(n>=0 && n<=10 && k>=0);
        Cls c{parse128(a),parse128(s),{}};
        for(int i=0;i<k;i++){
            string v;f>>v;z m=parse128(v);
            assert(inv(m,n)&&times(m,c.mat,n)==times(c.mat,m,n));c.commute.push_back(m);
        }
        assert(n==0||inv(c.mat,n));
        glclasses[n].push_back(move(c));
    }
    assert(f.eof());
    for(int i=0;i<=10;i++){z tot=0;for(auto&c:glclasses[i])plusEq(tot,c.size);assert(tot==gl(i));}
}
struct Representative{z mat,weight;};
z blockOrder(int n,int b){return product(gl(n-b),z(1)<<(b*(n-b)));}
vector<Representative> lower(int n,int b,z a){
    assert(n>=b&&n<=10&&(!b||inv(a,b)));
    if(n==b)return {{a,1}};
    int l=n-b;
    vector<Representative> out;
    z tot=0;
    for(auto& c:glclasses[l]){
        assert(l*b<=20); Gauss<u,20> G;
        for(int i=0;i<b;i++)for(int j=0;j<l;j++){
            u x=col(c.mat,l,j)<<(l*i);
            for(int k=0;k<b;k++)if(col(a,b,k)>>i&1)x^=1u<<(k*l+j);
            G.add(x);
        }
        vector<u> reps={0};
        for(int i=0;i<l*b;i++)if(!G.b[i]){
            int k=reps.size();
            for(int j=0;j<k;j++)reps.push_back(reps[j]^(1u<<i));
        }
        vector<bool> seen(1u<<(l*b));
        for(auto x:reps)if(!seen[x]){
            vector<u> o={x};seen[x]=true;
            for(u i=0;i<o.size();i++)for(z m:c.commute){
                u y=0;
                for(int j=0;j<b;j++)y|=act(m,l,col(o[i],l,j))<<(l*j);
                y=G.rem(y);
                if(!seen[y]){o.push_back(y);seen[y]=true;}
            }
            z g=0;
            for(int j=0;j<b;j++)g|=z(col(a,b,j)|(col(x,l,j)<<b))<<(n*j);
            for(int j=0;j<l;j++)g|=z(col(c.mat,l,j))<<(n*(b+j)+b);
            z size=product(product(c.size,o.size()),1u<<G.rank);
            plusEq(tot,size);out.push_back({g,size});
        }
    }
    assert(tot==blockOrder(n,b));
    return out;
}
struct Extra{z K;u pi;z size;};
vector<Extra> extra[7];
void prepare(){
    readgl();
    for(int k=0;k<=6;k++){
        z tot=0;
        for(auto& c:glclasses[k]){
            Gauss<u,8> m;
            z kt=transpose(c.mat,k);
            for(int i=0;i<k;i++)m.add(col(kt,k,i)^(1u<<i));
            bool seen[64]={};
            for(u x=0;x<(1u<<k);x++)if(!seen[x]&&m.rem(x)==x){
                vector<u> orbit={x};seen[x]=true;
                for(u i=0;i<orbit.size();i++)for(z a:c.commute){
                    u y=m.rem(act(transpose(a,k),k,orbit[i]));
                    if(!seen[y]){orbit.push_back(y);seen[y]=true;}
                }
                z size=product(c.size,orbit.size()<<m.rank);
                extra[k].push_back({c.mat,x,size});plusEq(tot,size);
            }
        }
        assert(tot==(gl(k)<<k));
    }
}
