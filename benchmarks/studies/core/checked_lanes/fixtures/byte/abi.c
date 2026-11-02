#include "values.h"
typedef void xorf(const uint8_t *,const uint8_t *,uint8_t *,size_t);
typedef bool sumf(const uint8_t *,const uint8_t *,uint8_t *,size_t,uint64_t);
extern xorf cpp_xor,rust_xor,stock_c_xor,stock_avx_xor,stock_sse_xor;
extern sumf cpp_sum,rust_sum;
#define FORMALS const uint8_t *a,size_t na,const uint8_t *b,size_t nb,uint8_t *d,size_t nd,uint64_t x,uint64_t y,uint64_t pos,uint64_t stop,uint64_t reject
#define ACTUALS a,na,b,nb,d,nd,x,y,pos,stop,reject
static inline bool admit(FORMALS){
    return vv_byte_range_valid(a,na) && vv_byte_range_valid(b,nb) && vv_byte_range_valid(d,nd) &&
           !vv_byte_ranges_overlap(a,na,d,nd) && !vv_byte_ranges_overlap(b,nb,d,nd);
}
static inline size_t available(uint64_t i,size_t n){return i<n?n-i:0;}
static inline size_t span(size_t n,size_t m){return n<m?n:m;}
#define XOR(name,tail) bool checked_##name(FORMALS){ \
    if(!admit(ACTUALS))return false; if(stop<=pos)return true; \
    size_t n=span(stop-pos,span(available(x,na),span(available(y,nb),available(pos,nd)))); \
    if(n){size_t bulk=n/(tail)*(tail);if(bulk)name(a+x,b+y,d+pos,bulk); \
          if(bulk<n)cpp_xor(a+x+bulk,b+y+bulk,d+pos+bulk,n-bulk);}return n==stop-pos;}
XOR(cpp_xor,1)
XOR(rust_xor,1)
XOR(stock_c_xor,1)
XOR(stock_avx_xor,32)
XOR(stock_sse_xor,16)
#define SUM(name) bool checked_##name(FORMALS){if(!admit(ACTUALS))return false;if(stop<=pos)return true; \
    size_t n=span(stop-pos,span(available(x,na),span(available(y,nb),available(pos,nd)))); \
    return (!n||name(a+x,b+y,d+pos,n,reject))&&n==stop-pos;}
SUM(cpp_sum)
SUM(rust_sum)
