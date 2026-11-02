#include "view.hpp"
extern "C" bool cpp_opt_fill(uint8_t *p,size_t n,uint64_t at,uint64_t value,uint64_t *out) {
    if (!opt::admitted(p,n,out) || at>n) return false;
    const size_t count=(n-at)/2;
    if (count && value>UINT16_MAX) return false;
    for (size_t i=0;i<count;++i) {p[at+2*i]=static_cast<uint8_t>(value>>8);p[at+2*i+1]=static_cast<uint8_t>(value);}
    *out=2*count;return true;
}
