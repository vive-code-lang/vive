#include "subviewer_clock.hpp"
using namespace format;
extern "C" bool cpp_format_subviewer_probe(const Byte *p,std::size_t n,Word max,Word *score,Word *effect){
    if(!admit(read(p,n),out(score),out(effect)))return false;std::string_view text(n?reinterpret_cast<const char *>(p):"",n);
    if(text.substr(0,3)=="\xef\xbb\xbf")text.remove_prefix(3);
    Word begin=0,duration=0,e=0;std::size_t at=0;
    if(subtitle::clock(text,max,true,at,begin,duration,e) && at<text.size() && text[at])*score=50;
    else *score=text.substr(0,13)=="[INFORMATION]"?33:0;
    *effect=e;return true;
}
