// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <algorithm>
#include <cstddef>
#include <cstdint>
extern "C" bool cpp_audio_volume(std::uint8_t *plane, std::size_t n, std::uint64_t gain, std::uint64_t *written) {
    if ((n&1) || gain>INT32_MAX) return false;
    for (std::size_t i=0; i<n; i+=2) {
        const auto x=std::int16_t(plane[i]|(unsigned(plane[i+1])<<8));
        const auto scaled=std::int32_t((std::int64_t(x)*std::int64_t(gain)+128)>>8);
        const auto sample=std::uint16_t(std::clamp(scaled,-32768,32767));
        plane[i]=sample; plane[i+1]=sample>>8;
    }
    *written=n;
    return true;
}
