#include "views.hpp"
using namespace format;
extern "C" bool cpp_format_raw_probe_chunk(const Byte *p,std::size_t n,Word pos,Word batch,Word align,Word *next,Word *pts,Word *duration){
    if(!admit(read(p,n),out(next),out(pts),out(duration)) || !n || n>batch || pos+n<=pos || !align || pos%align)return false;
    *next=pos+n;*duration=n/align;*pts=*duration?pos/align:(Word(1)<<63);return true;
}
