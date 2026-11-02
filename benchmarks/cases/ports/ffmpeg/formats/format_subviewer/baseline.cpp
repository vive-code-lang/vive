#include "views.hpp"
#include "subviewer_clock.hpp"
using namespace format;
using Text=std::string_view;
extern "C" bool cpp_format_subviewer(const Byte *p,std::size_t n,Word max,Word *count,Word *kind,Word *pts,Word *span,Word *effect){
    if(!admit(read(p,n),out(count),out(kind),out(pts),out(span),out(effect)))return false;
    Text s(n?reinterpret_cast<const char *>(p):"",n);if(!s.empty() && (s.back()=='\r'||s.back()=='\n'))s.remove_suffix(1);
    Word k=s.empty()?0:1,t=0,d=0,e=0;std::size_t at=0;
    if(!s.empty() && s.front()=='[' && s.substr(0,4)!="[br]"){
        if(s.find("[COLF]")!=Text::npos || s.find("[SIZE]")!=Text::npos || s.find("[FONT]")!=Text::npos || s.find("[STYLE]")!=Text::npos)k=3;
        else if(s.substr(0,17)=="[END INFORMATION]" || s.substr(0,10)=="[SUBTITLE]")k=6;
        else k=s.substr(0,13)=="[INFORMATION]"?5:4;
    } else if(subtitle::clock(s,max,false,at,t,d,e))k=2;
    *count=s.size();*kind=k;*pts=t;*span=d;*effect=e;return true;
}
