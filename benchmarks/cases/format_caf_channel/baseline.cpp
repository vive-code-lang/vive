#include "views.hpp"
using namespace format;
extern "C" bool cpp_format_caf_channel(const Byte *p,std::size_t n,Word size,Word existing,Word strict,Word *mode,Word *tag,Word *mask,Word *declared,Word *descriptions,Word *channels,Word *skip){
    if(!admit(read(p,n),out(mode),out(tag),out(mask),out(declared),out(descriptions),out(channels),out(skip)) || n<12 || size<12 || size>INT64_MAX)return false;
    auto be=[&](unsigned i){return Word(p[i])<<24|Word(p[i+1])<<16|Word(p[i+2])<<8|p[i+3];};
    Word layout=be(0),bitmap=be(4),rows=be(8),room=size-12,ch=existing,desc=0,kind=4;
    if(rows*20>room){kind=0;room=0;}
    else if(!layout){if(!rows || ch>rows || (ch!=rows && strict))return false;kind=1;desc=ch;room-=20*ch;}
    else if(layout==0x10000){if(bitmap<0x40000 && (!ch || Word(__builtin_popcountll(bitmap))==ch))kind=2;}
    else if((layout&65535) && (!ch || ch==(layout&65535))){ch=layout&65535;kind=3;}
    *mode=kind;*tag=layout;*mask=bitmap;*declared=rows;*descriptions=desc;*channels=ch;*skip=room;return true;
}
