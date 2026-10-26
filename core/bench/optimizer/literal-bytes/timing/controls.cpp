#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <span>

static bool valid(const void *p,size_t n) {
    return !n || (p && n-1<=UINTPTR_MAX-reinterpret_cast<uintptr_t>(p));
}
static bool overlap(const void *p,size_t n,const void *q,size_t m) {
    auto a=reinterpret_cast<uintptr_t>(p), b=reinterpret_cast<uintptr_t>(q);
    return n && m && (a<=b ? b-a<n : a-b<m);
}
static bool admitted(const uint8_t *p,size_t n,const uint64_t *out) {
    return valid(p,n) && valid(out,8) && !overlap(p,n,out,8);
}
static uint32_t word(const uint8_t *p,std::endian order) {
    uint32_t w; std::memcpy(&w,p,4);
    return order==std::endian::native?w:__builtin_bswap32(w);
}
#if TARGET == 1
extern "C" bool vive_entry(const uint8_t *p,size_t n,uint64_t *out) {
    if (!admitted(p,n,out) || n<12) return false;
    std::span<const uint8_t,12> h(p,12);
    if (std::memcmp(h.data(),"RIFF",4) || std::memcmp(h.data()+8,"WAVE",4)) return false;
    uint32_t size=word(h.data()+4,std::endian::little);
    if (size<12) return false;
    *out=size==UINT32_MAX?UINT64_MAX:size-4;
    return true;
}
#elif TARGET == 2
static constexpr auto crc_table=[] {
    std::array<uint32_t,256> table{};
    for(uint32_t i=0;i<256;i++) {
        uint32_t v=i; for(int j=0;j<8;j++) v=(v>>1)^(0xedb88320u & -(v&1));
        table[i]=v;
    }
    return table;
}();
extern "C" bool vive_entry(const uint8_t *p,size_t n,uint64_t *width,uint64_t *height) {
    if (!admitted(p,n,width) || !valid(height,8) || overlap(p,n,height,8) || overlap(width,8,height,8) || n<33)
        return false;
    std::span<const uint8_t,33> h(p,33);
    constexpr uint8_t signature[]={137,80,78,71,13,10,26,10};
    if (std::memcmp(h.data(),signature,8) || word(p+8,std::endian::big)!=13 || std::memcmp(p+12,"IHDR",4))
        return false;
    uint32_t c=UINT32_MAX;
    for(uint8_t byte:h.subspan<12,17>()) c=crc_table[(c^byte)&255]^(c>>8);
    if (~c!=word(p+29,std::endian::big)) return false;
    uint64_t w=word(p+16,std::endian::big),v=word(p+20,std::endian::big);
    if(!w||!v||w>0x7fffffff||v>0x7fffffff||w*v>0x4000000||p[24]!=8||(p[25]!=2&&p[25]!=6)||p[26]||p[27]||p[28]>1)
        return false;
    *width=w; *height=v; return true;
}
#else
extern "C" bool vive_entry(uint8_t *p,size_t n,uint64_t *out) {
    if (!admitted(p,n,out) || n<88) return false;
    constexpr std::array<uint8_t,88> state={1,35,69,103,137,171,205,239,254,220,186,152,118,84,50,16};
    std::memcpy(p,state.data(),state.size());
    *out=state.size(); return true;
}
#endif
