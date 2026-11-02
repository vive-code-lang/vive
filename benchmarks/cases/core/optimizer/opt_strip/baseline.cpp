#include "multi.hpp"
extern "C" bool cpp_opt_strip(const uint8_t *a,size_t n,const uint8_t *b,size_t m,uint64_t first,uint64_t cap,uint64_t seed,
    uint64_t *status,uint64_t *result,uint64_t *next,uint64_t *last) {
    if (!opt::multi<2,4>({{{a,n},{b,m}}},{{status,result,next,last}})) return false;
    uint64_t i=first,x=0,sum=seed;
    while (i<=cap) {
        if (i>n || n-i<2) break;
        x=a[i] | (uint64_t(a[i+1])<<8);
        if (i>m || m-i<2) break;
        sum+=x*((uint64_t(b[i])<<8)|b[i+1]);
        i+=2;
    }
    *status=i>cap;*next=i;*last=x;*result=uint64_t(int64_t(int32_t(sum)));return true;
}
