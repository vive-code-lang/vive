#include "views.hpp"
using namespace format;
extern "C" bool cpp_format_caf_seek(const Byte *p,std::size_t n,Word stride,Word be,Word count,Word target,Word back,Word *packet) {
    if(!admit(read(p,n),out(packet))) return false;
    if (back && target == INT64_MAX) {
        if (!count) return false;
        *packet = count - 1;
        return true;
    }
    const Word sign=Word(1)<<63; Word lo=0,hi=count;
    while(lo<hi) {
        const Word mid=lo+(hi-lo)/2,at=mid*stride+8;
        if(at>n || n-at<8) return false;
        Word timestamp=0;
        for(unsigned i=0;i<8;++i) timestamp|=Word(p[at+i])<<(8*(be ? 7-i : i));
        if((timestamp^sign)<(target^sign) || (back && timestamp==target)) lo=mid+1; else hi=mid;
    }
    if(back) {if(!lo)return false; --lo;} else if(lo==count)return false;
    *packet=lo; return true;
}
