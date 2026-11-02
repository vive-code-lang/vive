#include "view.hpp"
#include <cstring>
extern "C" bool cpp_opt_copy(const uint8_t *src,size_t n,uint8_t *dst,size_t m,uint64_t *out) {
    if(!opt::admitted(src,n,out)||!opt::admitted(dst,m,out)||!opt::disjoint(src,n,dst,m)||n>m) return false;
    if(n) std::memcpy(dst,src,n);
    *out=n;return true;
}
