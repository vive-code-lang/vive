// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "view.hpp"
#include <array>
#include <cstddef>
#include <cstdint>

extern "C" bool vive_crc32_ieee_blocks(const uint8_t *, size_t, uint64_t, uint64_t *);

constexpr auto crc_table() {
    std::array<uint32_t,256> table{};
    for (uint32_t i=0; i<table.size(); ++i) {
        uint32_t x=i;
        for (int bit=0; bit<8; ++bit) x=(x>>1)^((0u-(x&1u))&0xedb88320u);
        table[i]=x;
    }
    return table;
}

extern "C" bool cpp_std_crc32(const uint8_t *data, size_t n, uint64_t seed, uint64_t *out) {
    if (!opt::admitted(data,n,out)) return false;
    static constexpr auto table=crc_table();
    uint32_t state=static_cast<uint32_t>(seed);
    size_t i=0;
#ifdef VIVE_NATIVE_PROVIDERS
    size_t prefix=n-n%16;
    uint64_t folded;
    if (prefix && vive_crc32_ieee_blocks(data,prefix,seed,&folded)) {
        state=static_cast<uint32_t>(folded);
        i=prefix;
    }
#endif
    for (; i<n; ++i) state=(state>>8)^table[(state^data[i])&255u];
    *out=state;
    return true;
}
