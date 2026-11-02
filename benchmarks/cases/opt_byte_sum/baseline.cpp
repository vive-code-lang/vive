#include "view.hpp"
extern "C" bool cpp_opt_byte_sum(const std::uint8_t *p,size_t n,uint64_t start,uint64_t stop,uint64_t *out) {
    if (!opt::admitted(p,n,out)) return false;
    if (start<stop && stop>n) return false;
    uint64_t sum=0;
    for (uint64_t i=start;i<stop;++i) sum+=p[i];
    *out=sum; return true;
}
