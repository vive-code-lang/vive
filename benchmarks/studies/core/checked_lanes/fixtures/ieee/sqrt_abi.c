#include "values.h"
#include "ieee.h"
typedef void kernel(const uint8_t *,uint8_t *,size_t);
extern kernel cpp_sqrt,packed_sqrt,avx_sqrt,rust_sqrt;
static inline bool checked(kernel *fn,const uint8_t *src,size_t n,uint8_t *dst,size_t m,uint64_t *out) {
    if(!vv_ieee_admitted()||!vv_byte_range_valid(out,sizeof *out)||
       !vv_byte_range_valid(src,n)||vv_byte_ranges_overlap(src,n,out,sizeof *out)||
       vv_byte_ranges_overlap(src,n,dst,m)||!vv_byte_range_valid(dst,m)||
       vv_byte_ranges_overlap(dst,m,out,sizeof *out)||n%4||n>m)return false;
    if(n)fn(src,dst,n);
    *out=n;return true;
}
bool cpp_roots32(const uint8_t *s,size_t n,uint8_t *d,size_t m,uint64_t *o){return checked(cpp_sqrt,s,n,d,m,o);}
bool simd_roots32(const uint8_t *s,size_t n,uint8_t *d,size_t m,uint64_t *o){return checked(packed_sqrt,s,n,d,m,o);}
bool avx_roots32(const uint8_t *s,size_t n,uint8_t *d,size_t m,uint64_t *o){return checked(avx_sqrt,s,n,d,m,o);}
bool rust_roots32(const uint8_t *s,size_t n,uint8_t *d,size_t m,uint64_t *o){return checked(rust_sqrt,s,n,d,m,o);}
