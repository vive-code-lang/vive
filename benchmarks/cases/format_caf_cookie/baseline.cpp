#include "views.hpp"
using namespace format;
extern "C" bool cpp_format_caf_cookie(const Byte *p,std::size_t n,Byte *d,std::size_t cap,Word *used){
    if(!admit(read(p,n),write(d,cap),out(used)) || n<12)return false;
    const bool legacy=!std::memcmp(p+4,"frmaalac",8);std::size_t at=legacy?12:0,to=legacy?0:12,count=legacy?36:24;
    if(!legacy){const Byte prefix[]={0,0,0,36,'a','l','a','c',0,0,0,0};
        for(unsigned i=0;i<12;i+=4){if(cap-i<4)return false;std::memcpy(d+i,prefix+i,4);}}
    for(unsigned i=0;i<count;++i){if(at+i>=n || to+i>=cap)return false;d[to+i]=p[at+i];}
    *used=36;return true;
}
