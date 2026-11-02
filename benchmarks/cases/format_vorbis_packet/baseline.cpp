#include "views.hpp"
using namespace format;
extern "C" bool cpp_format_vorbis_packet(Word first,Word count,Word long_modes,Word mode_mask,Word prev_mask,Word small,Word large,Word prior,Word prior_flags,Word *duration,Word *next,Word *flags){
    if(!admit(out(duration),out(next),out(flags)))return false;
    if(first&1){*duration=0;*next=prior;*flags=prior_flags|(first==1?1:first==3?2:first==5?4:0);return true;}
    const Word mode=count==1?0:(first&mode_mask)>>1;if(mode>=count)return false;
    const bool large_mode=(long_modes>>(mode&63))&1;
    const Word block=large_mode?large:small,last=large_mode?((first&prev_mask)?large:small):prior;
    *duration=(block+last)>>2;*next=block;*flags=prior_flags;return true;
}
