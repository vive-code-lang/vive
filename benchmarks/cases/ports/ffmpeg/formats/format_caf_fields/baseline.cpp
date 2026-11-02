#include "views.hpp"
using namespace format;
extern "C" bool cpp_format_caf_fields(const Byte *k,std::size_t kn,const Byte *v,std::size_t vn,Word *ks,Word *vs) {
    if(!admit(read(k,kn),read(v,vn),out(ks),out(vs)) || !kn || k[kn-1] || !vn || v[vn-1]) return false;
    *ks=kn;*vs=vn;return true;
}
