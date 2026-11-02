#include "views.hpp"
#include <algorithm>
using namespace format;
extern "C" bool cpp_format_mov_group(Word remaining,Word per_frame,Word frame_bytes,Word sample_bytes,Word *count,Word *duration,Word *size){
    if(!admit(out(count),out(duration),out(size)))return false;
    if(per_frame>=160){*count=remaining/per_frame;*duration=per_frame;*size=frame_bytes;return true;}
    const Word block=per_frame<=1?1024:(1024/per_frame)*per_frame, samples=std::min(remaining,block);
    *count=std::uint32_t(remaining+block-1)/block;*duration=samples;
    *size=std::uint32_t(per_frame<=1?samples*sample_bytes:(samples/per_frame)*frame_bytes);return true;
}
