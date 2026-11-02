#include <algorithm>
#include <cstddef>
#include <cstdint>

template<class Op>
bool map(const uint8_t* src, size_t sn, uint8_t* dst, size_t dn, size_t n, Op op) {
    size_t length = std::min(n, std::min(sn, dn));
    for (size_t i = 0; i < length; ++i) dst[i] = op(src[i]);
    return length == n;
}

extern "C" bool vive_transform(const uint8_t* src, size_t sn, uint8_t* dst, size_t dn,
                               size_t n, uint64_t kind, uint64_t key) {
    const auto s = reinterpret_cast<uintptr_t>(src), d = reinterpret_cast<uintptr_t>(dst);
    if (sn && dn && s < d + dn && d < s + sn) return false;
    switch (kind) {
        case 0: return map(src,sn,dst,dn,n,[key](uint8_t x) { return x ^ key; });
        case 1: return map(src,sn,dst,dn,n,[key](uint8_t x) { return x + key; });
        default: return map(src,sn,dst,dn,n,[kind,key](uint8_t x) { return x * kind ^ key; });
    }
}
