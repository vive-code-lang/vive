#include "views.hpp"
using namespace format;
extern "C" bool cpp_format_disc(Byte *p,std::size_t n,Word tag,Word samples,Word *packet,Word *assignment) {
    static constexpr unsigned channels[]={0,1,0,2,3,3,4,4,5,6,7,8,0,0,0,0};
    if(!admit(write(p,n),out(packet),out(assignment)) || n<4) return false;
    const Word layout=tag>>12, depth=(tag>>6)&3;
    if(layout>=16 || !channels[layout] || (depth!=1 && depth!=3)) return false;
    const Word body=((channels[layout]+1)&~1u)*(depth==1 ? 2 : 3)*samples;
    if(tag>UINT16_MAX) return false;
    p[0]=body>>8; p[1]=body; p[2]=tag>>8; p[3]=tag;
    *packet=body+4; *assignment=layout; return true;
}
