#pragma once
#include "modell.hpp"
#include <omp.h>
#include <sys/resource.h>
struct Profile{
    string name,ref;
    int d,e,c,n;
    Profile(string s,string v):name(s),ref(v),d(s[0]-'0'),e(s[1]-'0'),c(s.size()),n(0){
        for(char x:s)n+=x-'0';
        assert(n<=13&&c>=4);
    }
};
#include "../parents/read.hpp"
void read_data(){
    ifstream f("work/plan");string s0,r0;
    while(f>>s0>>r0)plan.emplace_back(s0,r0);
    parents();
}
