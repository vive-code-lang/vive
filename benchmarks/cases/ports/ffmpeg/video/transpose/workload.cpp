// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <vector>

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using byte = std::uint8_t;
    using Fn = bool (*)(const byte *, std::size_t, byte *, std::size_t);
    auto transpose = reinterpret_cast<Fn>(symbol);
    constexpr unsigned width = 192, height = 128, pitch = 4 * (width + 16);
    std::vector<byte> src(height * pitch), dst(width * height * 4 + 2, 0xa5);
    std::uint64_t state = settings.seed | 1;
    for (auto &b : src) {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        b = static_cast<byte>(state);
    }
    const auto size = dst.size() - 2;
    auto run = [&](std::size_t n, std::size_t cap) {
        return transpose(src.data(), n, dst.data() + 1, cap);
    };
    auto expected = [&](std::size_t i) {
        const auto pixel = i / 4;
        return src[(pixel % height) * pitch + 4 * (pixel / height) + i % 4];
    };
    require(!run(3 * pitch + 3, size), "short source should refuse");
    for (std::size_t i = 0; i < size; ++i)
        require(dst[i+1] == (i < 12 ? expected(i) : 0xa5), "wrong refused pixel prefix");
    require(run(src.size(), size), "complete padded image refused");
    for (std::size_t i = 0; i < size; ++i)
        require(dst[i+1] == expected(i), "transposed pixel differs");
    require(dst.front() == 0xa5 && dst.back() == 0xa5, "transpose touched output guards");
    return measure(settings, [&](std::uint64_t i) {
        require(run(src.size(), size), "timed image refused");
        return dst[1 + (i + settings.seed) % size];
    });
}
