#include "views.hpp"
#include <algorithm>
using namespace format;
extern "C" bool cpp_format_caf_info(const Byte *p,std::size_t n,Byte *d,std::size_t cap,Word stored,Word *consumed,Word *next,Word *ended) {
    if(!admit(read(p,n),write(d,cap),out(consumed),out(next),out(ended)) || stored>=cap) return false;
    const Byte *zero=n ? static_cast<const Byte *>(std::memchr(p,0,n)) : nullptr;
    const std::size_t text=zero ? std::size_t(zero-p) : n, count=std::min(text,cap-1-std::size_t(stored));
    if(count) std::memcpy(d+stored,p,count);
    if(zero) d[stored+count]=0;
    *consumed=text+bool(zero);*next=stored+count;*ended=bool(zero);return true;
}
