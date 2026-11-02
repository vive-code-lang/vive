#include "ranges.hpp"
#include <algorithm>
#include <cstring>
using namespace video;
template<size_t period> static void fill(byte *p,size_t count){
    std::array<byte,period*8> tile;for(size_t i=0;i<tile.size();++i)tile[i]=p[i%period];
    auto *dst=p+period;for(;count>=tile.size();count-=tile.size(),dst+=tile.size())std::memcpy(dst,tile.data(),tile.size());
    std::memcpy(dst,tile.data(),count);
}
extern "C" bool cpp_video_backptr(byte *p,size_t n,word back,word count,word *out){
    if(!admitted(write(p,n),result(out)))return false;
    if(!back){*out=0;return true;}
    if(back>n||count>n-back)return false;
    if(count){switch(back){
    case 1:std::memset(p+1,p[0],count);break;
    case 2:fill<2>(p,count);break;
    case 3:fill<3>(p,count);break;
    case 4:fill<4>(p,count);break;
    default:for(size_t filled=back;filled<back+count;){auto m=std::min<size_t>(filled,back+count-filled);std::memcpy(p+filled,p,m);filled+=m;}
    }}
    *out=count;return true;
}
