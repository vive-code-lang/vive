#include <algorithm>
#include <cstddef>
#include <cstdint>
extern "C" bool vive_transform(const uint8_t* src,size_t sn,uint8_t* dst,size_t dn,
                               size_t n,uint64_t factor,uint64_t key) {
    const auto s=reinterpret_cast<uintptr_t>(src),d=reinterpret_cast<uintptr_t>(dst);
    if (sn && dn && s<d+dn && d<s+sn) return false;
    const size_t len=std::min(n,std::min(sn,dn));
    for(size_t i=0;i<len;++i) dst[i]=static_cast<uint8_t>(src[i]*factor)^static_cast<uint8_t>(key);
    return len==n;
}
