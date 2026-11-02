#include "multi.hpp"
extern "C" bool cpp_opt_stores(uint8_t *dst,size_t n,uint64_t i,uint64_t left,uint64_t v,
    uint64_t *status,uint64_t *cursor,uint64_t *rest) {
    if (!opt::multi<1,3>({{{dst,n}}},{{status,cursor,rest}})) return false;
    do {
        if (v>65535 || i>n || n-i<2) {*status=0;*cursor=i;*rest=left;return true;}
        dst[i]=uint8_t(v);dst[i+1]=uint8_t(v>>8);i+=2;
    } while(--left);
    *status=1;*cursor=i;*rest=0;return true;
}
