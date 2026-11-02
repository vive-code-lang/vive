// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstring>
#include <span>
#include <type_traits>

struct ReadPlane { const std::uint8_t *data; std::size_t len; };
struct WritePlane { std::uint8_t *data; std::size_t len; };

template<class S> std::uint32_t magnitude(const std::uint8_t *ptr) {
    using U = std::make_unsigned_t<S>;
    U u;
    std::memcpy(&u,ptr,sizeof u);
    if constexpr (std::endian::native == std::endian::big) {
        if constexpr (sizeof u == 2) u = __builtin_bswap16(u);
        else u = __builtin_bswap32(u);
    }
    auto s = std::bit_cast<S>(u);
    return s < 0 ? std::uint32_t(-std::int64_t(s)) : std::uint32_t(s);
}

template<class S> void fill(const std::uint8_t *left, const std::uint8_t *right, std::span<std::uint8_t> out) {
    constexpr int shift = 8*sizeof(S) - 9;
    for (std::size_t i = 0; i < out.size(); ++i) {
        auto peak = std::max(magnitude<S>(left + sizeof(S)*i), magnitude<S>(right + sizeof(S)*i));
        out[i] = std::min(peak >> shift, std::uint32_t(255));
    }
}

static bool meter(ReadPlane input, WritePlane output, std::uint64_t left,
    std::uint64_t right, std::uint64_t width, std::uint64_t frames) {
    if (width != 2 && width != 4) return false;
    if (!frames) return true;
    if (left > input.len || right > input.len) return false;
    auto n = std::min({frames, std::uint64_t(output.len), (input.len-std::max(left,right))/width});
    if (n) {
        std::span out(output.data,n);
        if (width == 2) fill<std::int16_t>(input.data+left,input.data+right,out);
        else fill<std::int32_t>(input.data+left,input.data+right,out);
    }
    return n == frames;
}

extern "C" bool cpp_stereo_peaks(const std::uint8_t* input, std::size_t input_size,
                                std::uint8_t* output, std::size_t output_size,
                                std::uint64_t left, std::uint64_t right,
                                std::uint64_t width, std::uint64_t frames) {
    return meter({input, input_size}, {output, output_size}, left, right, width, frames);
}
