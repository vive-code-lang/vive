#include "view.hpp"
extern "C" bool cpp_opt_narrow(const std::uint8_t *p,size_t n,uint64_t seed,uint64_t count,uint64_t *out) {
    if (!opt::admitted(p,n,out)) return false;
    if (count>n) return false;
    uint32_t state=static_cast<uint32_t>(seed);
    for (size_t i=0;i<count;++i) {
        state^=p[i]; state=(state & 1 ? state ^ UINT32_C(0xedb88320) : state >> 1) >> 8;
    }
    *out=state; return true;
}
