#include "views.hpp"
using namespace format;
extern "C" bool cpp_format_chomp(const Byte *p,std::size_t n,Word *used){
    if(!admit(read(p,n),out(used)))return false;
    if(n && !p[n-1]){while(n>=8){Word v;std::memcpy(&v,p+n-8,8);if(v)break;n-=8;}while(n && !p[n-1])--n;}
    *used=n;return true;
}
