#pragma once
#include <cstdint>
// Use hardware bit packing where available. The iteration order in both
// implementations is the order of the set bits, least significant first.
inline unsigned deposit(unsigned x,unsigned mask){
#ifdef __BMI2__
    return __builtin_ia32_pdep_si(x,mask);
#else
    unsigned z=0;
    for(;mask;mask&=mask-1,x>>=1)if(x&1)z|=mask&-mask;
    return z;
#endif
}
inline uint64_t extract(uint64_t x,uint64_t mask){
#if defined(__BMI2__) && defined(__x86_64__)
    return __builtin_ia32_pext_di(x,mask);
#else
    uint64_t z=0,b=1;
    for(;mask;mask&=mask-1,b<<=1)if(x&(mask&-mask))z|=b;
    return z;
#endif
}
