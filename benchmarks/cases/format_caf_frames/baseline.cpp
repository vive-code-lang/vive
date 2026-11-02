#include "views.hpp"
using namespace format;
extern "C" bool cpp_format_caf_frames(Word tag,Word align,Word channels,Word current,Word *frames){
    if(!admit(out(frames)))return false;
    Word v=0; switch(tag){
    case 0x33706d2e:v=current==576?576:1152;break;
    case 0x324d4451:case 0x434d4451:v=channels<<11;break;
    case 0x0200736d:if(!channels || align<channels*7)return false;v=((align-channels*7)<<1)/channels+2;break;
    case 0x3343414d:case 0x3643414d:v=6;break;
    case 0x726d6173:case 0x6d736761:case 0x63626c69:case 0x706c6351:v=160;break;
    case 0x3100736d:v=320;break;case 0x31706d2e:v=384;break;case 0x32706d2e:v=1152;break;case 0x332d6361:v=1536;break;
    }
    *frames=v;return true;
}
