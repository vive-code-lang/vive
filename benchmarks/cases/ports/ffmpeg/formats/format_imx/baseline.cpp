#include "views.hpp"
using namespace format;
extern "C" bool cpp_format_imx(const Byte *p,std::size_t n,Byte *d,std::size_t cap){
    if(!admit(read(p,n),write(d,cap)) || cap<20 || n>cap-20)return false;
    constexpr Byte key[]={6,14,43,52,1,2,1,1,13,1,3,1,5,1,1,0,0x83};std::memcpy(d,key,17);
    d[17]=n>>16;d[18]=n>>8;d[19]=n;if(n)std::memcpy(d+20,p,n);return true;
}
