#pragma once
#include "system.hpp"
u64 gaussian(int t,int h){
    if(t<h)return 0;
    U z=1;
    for(int i=1;i<=h;i++){
        z*=one(t-h+i)-1;
        assert(z%(one(i)-1)==0);z/=one(i)-1;
    }
    assert(!(z>>64));return u64(z);
}
struct Slice{const Parent* in;u64 start,end;};
vector<Slice> slices(const Profile& a,u64 step){
    vector<Slice> tasks;
    for(auto& p:lists.at({a.d,a.e})){
        u64 count=gaussian(p.t,(a.name[2]-'0'));
        for(u64 i=0;i<count;i+=step)tasks.push_back({&p,i,min(count,i+step)});
    }
    return tasks;
}
