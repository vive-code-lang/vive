#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstring>
#include <cstddef>
template<int kind>
static uint64_t direct(const uint8_t* data,size_t n,uint64_t pos,uint64_t limit) {
    if(pos>=limit) return kind==2?177:1;
    size_t start=std::min<size_t>(pos,n), tail=n-start;
    uint64_t need=1+(limit-1-pos)/6, fit=tail/6;
    if(need<=fit && kind<2) return 1;
    size_t stop=std::min(need,fit)*6;
    if(need>fit && tail-stop>=2) {
        auto p=data+start+stop;
        return (uint16_t(p[0])<<8) | p[1];
    }
    if(need>fit && kind==1) return pos+stop;
    if(stop==0) return 177;
    uint32_t last;
    std::memcpy(&last,data+start+stop-4,4);
    return std::endian::native==std::endian::little?last:__builtin_bswap32(last);
}
extern "C" uint64_t cpp_last(const uint8_t*p,size_t n,uint64_t s,uint64_t b){return direct<0>(p,n,s,b);}
extern "C" uint64_t cpp_root(const uint8_t*p,size_t n,uint64_t s,uint64_t b){return direct<1>(p,n,s,b);}
extern "C" uint64_t cpp_value(const uint8_t*p,size_t n,uint64_t s,uint64_t b){return direct<2>(p,n,s,b);}
