#include <cstddef>
#include <cstdint>
#include <cstring>
using U=std::uint64_t;
using B=std::uint8_t;
static bool fits(std::size_t len,U p,std::size_t width) {return p<=len && width<=len-p;}
static U be32(const B*p) {std::uint32_t v;std::memcpy(&v,p,4);return __builtin_bswap32(v);}
extern "C" bool apng_control_value(const B*p,std::size_t n,U base,U w,U h,U def,U*) {
    U start=base+4;
    if(!fits(n,start,16))return false;
    const B*r=p+start;
    U fw=be32(r),fh=be32(r+4),x=be32(r+8),y=be32(r+12);
    if(!fw || fw>w || !fh || fh>h || x>w-fw || y>h-fh)return false;
    if(def && (fw!=w || fh!=h))return false;
    U ops=base+24;
    return fits(n,ops,2) && p[ops]<=2 && p[ops+1]<=1;
}
extern "C" bool mov_stsc_value(const B*p,std::size_t n,U index,U,U,U,U*out) {
    U at=index*12+8;
    if(!fits(n,at,12))return false;
    const B*r=p+at;
    U first=be32(r),samples=be32(r+4);
    if(!first || !samples || be32(r+8)!=1)return false;
    out[0]=first;out[1]=samples;return true;
}
extern "C" bool opus_head_value(const B*p,std::size_t n,U at,U size,U,U,U*out) {
    if(size!=19 || !fits(n,at,19))return false;
    const B*r=p+at;
    if(std::memcmp(r,"OpusHead",8) || r[8]!=1 || r[9]<1 || r[9]>2 || r[18])return false;
    std::uint16_t skip;std::uint32_t rate;std::int16_t gain;
    std::memcpy(&skip,r+10,2);std::memcpy(&rate,r+12,4);std::memcpy(&gain,r+16,2);
    out[0]=r[9];out[1]=skip;out[2]=rate;out[3]=static_cast<U>(static_cast<std::int64_t>(gain));return true;
}
