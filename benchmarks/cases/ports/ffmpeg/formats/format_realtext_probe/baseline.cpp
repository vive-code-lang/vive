#include "views.hpp"
using namespace format;
extern "C" bool cpp_format_realtext_probe(const Byte *p,std::size_t n,Word *score){
    if(!admit(read(p,n),out(score)))return false;constexpr char prefix[]="<window";bool match=n>=7;
    for(unsigned i=0;match&&i<7;++i){Byte b=p[i];if(b>='A'&&b<='Z')b+=32;match=b==Byte(prefix[i]);}
    *score=match?50:0;return true;
}
