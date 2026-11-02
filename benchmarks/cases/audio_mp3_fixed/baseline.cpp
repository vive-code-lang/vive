// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <cstdint>
#include <cstring>
extern "C" bool cpp_audio_mp3_fixed(const std::uint8_t *src,std::size_t n,std::uint8_t *dst,
                                    std::size_t cap,std::uint64_t count,std::uint64_t *written) {
    if (count>0x7fffffff || count>n/2 || count>cap/4) return false;
    for (std::size_t i=0;i<count;++i) {
        const auto raw=std::uint16_t(src[2*i]) | std::uint16_t(src[2*i+1])<<8;
        const float sample=std::int16_t(raw)*0x1p-15f;
        std::memcpy(dst+4*i,&sample,4);
    }
    *written=count*4;
    return true;
}
