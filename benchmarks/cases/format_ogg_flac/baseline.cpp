#include "views.hpp"
#include <algorithm>
using namespace format;
extern "C" bool cpp_format_ogg_flac(const Byte *p,std::size_t n,Word *action,Word *offset,Word *length){
    if(!admit(read(p,n),out(action),out(offset),out(length)))return false;
    Word kind=0,at=0,size=0;
    if(n>5 && !std::memcmp(p,"\x7f" "FLAC",5))kind=1;
    else if(n && (p[0]&127)==4){kind=2;at=std::min<std::size_t>(n,4);size=n-at;}
    *action=kind;*offset=at;*length=size;return true;
}
