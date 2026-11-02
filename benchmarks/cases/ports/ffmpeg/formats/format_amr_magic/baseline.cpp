#include "views.hpp"
using namespace format;
extern "C" bool cpp_format_amr_magic(const Byte *p,std::size_t n,Word *score){
    if(!admit(read(p,n),out(score)))return false;*score=n>=5 && !std::memcmp(p,"#!AMR",5)?100:0;return true;
}
