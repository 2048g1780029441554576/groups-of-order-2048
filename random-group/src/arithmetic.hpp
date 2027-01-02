#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <tuple>
#include <vector>
#include <unordered_map>
#include <omp.h>
using namespace std;
using u=unsigned;
using w=uint64_t;
using z=__uint128_t;
inline int bit0(z x){return w(x)?__builtin_ctzll(x):64+__builtin_ctzll(x>>64);}
inline int topbit(z x){return (x>>64)?127-__builtin_clzll(x>>64):63-__builtin_clzll(x);}
inline int parity(z x){return __builtin_parityll(x^(x>>64));}
inline string str(z x){return x<10?string(1,'0'+x):str(x/10)+char('0'+x%10);}
inline z product(z a,z b){z p;if(__builtin_mul_overflow(a,b,&p))abort();return p;}
inline void plusEq(z &a,z b){if(__builtin_add_overflow(a,b,&a))abort();}
inline z exact(z a,z b){assert(b&&a%b==0);return a/b;}
inline z frame(int n,int r){if(n<r)return 0;z a=1;for(int i=0;i<r;i++)a=product(a,(z(1)<<n)-(z(1)<<i));return a;}
inline z gl(int n){return frame(n,n);}
inline z gr(int n,int r){return exact(frame(n,r),gl(r));}
template<class T,class I> T applyCols(const T *v,I mask){
    T a=0;
    for(;mask;mask&=mask-1)a^=v[bit0(mask)];
    return a;
}
template<class T,int N>struct Gauss{
    T b[N]={};
    int rank=0;
    bool add(T x){
        while(x){
            int i=bit0(x);assert(i<N);
            if(!b[i]){b[i]=x;rank++;return true;}
            x^=b[i];
        }
        return false;
    }
    T rem(T x)const{
        T y=0;
        while(x){
            int i=bit0(x);
            if(b[i])x^=b[i];
            else {y^=T(1)<<i;x&=x-1;}
        }
        return y;
    }
    T solve(T x,int n)const{
        for(int i=n-1;i>=0;i--)if(b[i]&&parity(x&b[i]))x^=T(1)<<i;
        return x;
    }
    vector<T> kernel(int n)const{
        vector<T> f; f.reserve(n-rank);
        for(int i=0;i<n;i++)if(!b[i])f.push_back(solve(T(1)<<i,n));
        return f;
    }
};
template<class T> void rref(int n,int k,auto f){
    if(n<k)return;
    T out[16];
    auto rec=[&](auto&& self,int m,int l,T free)->void{
        if(!l){f(out);return;}
        if(m>l)self(self,m-1,l,free|(T(1)<<(m-1)));
        for(T a=free;;a=(a-1)&free){
            out[k-l]=(T(1)<<(m-1))|a;
            self(self,m-1,l-1,free);
            if(!a)break;
        }
    };
    rec(rec,n,k,0);
}
