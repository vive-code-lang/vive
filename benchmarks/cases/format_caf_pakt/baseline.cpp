#include "views.hpp"
using namespace format;
extern "C" bool cpp_format_caf_pakt(Byte *p,std::size_t n,Word fixed_bytes,Word fixed_frames,Word size,Word duration,Word *used){
    if(!admit(write(p,n),out(used)))return false;std::size_t at=0;
    auto put=[&](Word v){if(v>UINT32_MAX)return false;unsigned shift=0;while((v>>shift)>=128)shift+=7;
        for(;;){if(at==n)return false;p[at++]=Byte((v>>shift)&127)|(shift?128:0);if(!shift)break;shift-=7;}return true;};
    if((!fixed_bytes&&!put(size)) || (!fixed_frames&&!put(duration)))return false;*used=at;return true;
}
