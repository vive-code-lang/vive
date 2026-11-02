#include "view.hpp"
extern "C" bool cpp_opt_fold(std::uint8_t *p,size_t n,uint64_t stop,uint64_t seed,uint64_t *out) {
    if (!opt::admitted(p,n,out)) return false;
    uint64_t state=seed,octet=0,key=0;
    for (size_t i=0;i<stop;++i) {
        if (i>=n) {if(n) p[0]=static_cast<uint8_t>(state);return false;}
        octet=p[i];key=(state^octet)&255;key^=key<<13;state=(state>>8)^key;
    }
    *out=state^octet^key;return true;
}
