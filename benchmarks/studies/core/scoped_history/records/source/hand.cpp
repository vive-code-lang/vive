#include <algorithm>
#include <cstdint>
#include <cstddef>
#include <cstring>
#include <bit>
static bool valid(const void* p,size_t n){return !n || (p && n-1<=UINTPTR_MAX-(uintptr_t)p);}
static bool separate(const void* a,size_t n,const void*b,size_t m){
    if(!n || !m) return true;
    uintptr_t t=m-1,w=n+t;return w>=n && (uintptr_t)b+t-(uintptr_t)a>=w;
}
extern "C" bool cpp_links(const uint8_t*p,size_t n,uint64_t*r){
    if(!valid(r,8)||!valid(p,n)||!separate(p,n,r,8))return false;
    *r=n && n%12==0;return true;
}
template<int mode> static bool value(const uint8_t*p,size_t n,const uint8_t*q,size_t m,uint64_t pos,uint64_t lim,uint64_t*r){
    if(!valid(r,8)||!valid(p,n)||!separate(p,n,r,8)||!valid(q,m)||!separate(q,m,r,8))return false;
    if(pos>=lim){*r=mode==2?177:1;return true;}
    size_t start=std::min<size_t>(pos,n),tail=n-start;
    uint64_t need=1+(lim-1-pos)/6,fit=tail/6;
    if(need<=fit && mode<2){*r=1;return true;}
    size_t stop=std::min(need,fit)*6;
    if(need>fit && tail-stop>=2){auto v=p+start+stop;*r=(uint16_t(v[0])<<8)|v[1];return true;}
    if(need>fit && mode==1){*r=pos+stop;return true;}
    if(!stop){*r=177;return true;}
    uint32_t last;std::memcpy(&last,p+start+stop-4,4);
    *r=std::endian::native==std::endian::little?last:__builtin_bswap32(last);
    return true;
}
#define FIELD(name,kind) extern "C" bool cpp_##name(const uint8_t*p,size_t n,const uint8_t*q,size_t m,uint64_t s,uint64_t b,uint64_t*r){return value<kind>(p,n,q,m,s,b,r);}
FIELD(last_field,0)
FIELD(root_partial,1)
FIELD(last_record,2)
