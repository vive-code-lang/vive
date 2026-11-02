#include "views.hpp"
using namespace format;
extern "C" bool cpp_format_gif(const Byte *src,std::size_t n,Word *used,Word *pending,Word *ended) {
    if (!admit(read(src,n),out(used),out(pending),out(ended))) return false;
    std::size_t pos=0; Word split=0, terminated=0;
    while (pos<n) {
        const auto size=src[pos++];
        if (size==0) { terminated=1; break; }
        if (size>n-pos) { split=size; break; }
        pos+=size;
    }
    *used=pos; *pending=split; *ended=terminated; return true;
}
