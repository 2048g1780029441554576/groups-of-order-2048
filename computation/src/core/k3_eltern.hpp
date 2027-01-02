#pragma once
#include "zentral.hpp"
#include <omp.h>
#include <sys/resource.h>
struct Profile{
    int d,e,h;string ref;
    string name()const{return to_string(d)+to_string(e)+to_string(h);}
};
#define GRAPH
#include "../parents/read.hpp"
void read_data(){
    ifstream f("work/k3_plan"); Profile a;
    while(f>>a.d>>a.e>>a.h>>a.ref)plan.push_back(a);
    parents();
}
u64 gaussian(int t,int h){
    if(t<h)return 0;
    U z=1;
    for(int i=1;i<=h;i++){
        z*=one(t-h+i)-1;
        assert(z%(one(i)-1)==0);z/=one(i)-1;
    }
    assert(!(z>>64));return u64(z);
}
