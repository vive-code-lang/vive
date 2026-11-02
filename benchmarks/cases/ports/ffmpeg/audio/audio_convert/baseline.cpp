// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <array>
#include <cstddef>
#include <cstdint>

namespace {
constexpr int expand(unsigned code, bool a) {
    const unsigned field = code ^ (a ? 0x55 : 0xff);
    const int segment = (field >> 4) & 7, digit = field & 15;
    const int magnitude = a ? (segment ? (2 * digit + 33) << (segment + 2) : 16 * digit + 8)
                            : ((8 * digit + 132) << segment) - 132;
    return code & 128 ? magnitude : -magnitude;
}
struct Law {
    std::array<std::uint16_t, 256> decode{};
    std::array<std::uint8_t, 16384> encode{};
    constexpr explicit Law(bool a) {
        const unsigned mask = a ? 0xd5 : 0xff;
        for (unsigned i = 0; i < decode.size(); ++i) decode[i] = expand(i, a);
        int grid = 0;
        for (unsigned i = 0; i < 128; ++i) {
            const int boundary = i == 127 ? 8192 : (expand(i ^ mask, a) + expand((i + 1) ^ mask, a) + 4) / 8;
            for (; grid < boundary; ++grid) {
                encode[8192 + grid] = i ^ mask;
                if (grid) encode[8192 - grid] = i ^ mask ^ 128;
            }
        }
        encode[0] = encode[1];
    }
};
constexpr Law laws[] = {Law(false), Law(true)};
}

extern "C" bool cpp_audio_convert(const std::uint8_t *src, std::size_t n, std::uint8_t *dst,
                                  std::size_t cap, std::uint64_t mode, std::uint64_t *written) {
    constexpr std::size_t input[] = {1, 1, 2, 2, 3, 4}, output[] = {2, 2, 1, 1, 4, 3};
    if (n % input[mode] || n / input[mode] > cap / output[mode]) return false;
    const auto count = n / input[mode];
    if (mode < 2) {
        const auto &table = laws[mode].decode;
        for (std::size_t i = 0; i < count; ++i) {
            const auto x = table[src[i]];
            dst[2*i] = x;
            dst[2*i+1] = x >> 8;
        }
    } else if (mode < 4) {
        const auto &table = laws[mode - 2].encode;
        for (std::size_t i = 0; i < count; ++i) {
            const unsigned x = src[2*i] | (unsigned(src[2*i+1]) << 8);
            dst[i] = table[(x ^ 0x8000) >> 2];
        }
    } else if (mode == 4) {
        for (std::size_t i = 0; i < count; ++i) {
            dst[4*i] = 0; dst[4*i+1] = src[3*i+2]; dst[4*i+2] = src[3*i+1]; dst[4*i+3] = src[3*i];
        }
    } else {
        for (std::size_t i = 0; i < count; ++i) {
            dst[3*i] = src[4*i+3]; dst[3*i+1] = src[4*i+2]; dst[3*i+2] = src[4*i+1];
        }
    }
    *written = count * output[mode];
    return true;
}
