// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <array>
#include <cstdlib>
#include <vector>

namespace {
using Byte = std::uint8_t;
using RowFn = bool (*)(const Byte *, std::size_t, const Byte *, std::size_t, Byte *, std::size_t,
                       std::uint64_t, std::uint64_t, std::uint64_t *);
constexpr std::size_t width = 512, height = 384, channels = 4, row_bytes = width * channels;
constexpr Byte guard = 0xa5;
constexpr std::uint64_t untouched = UINT64_C(0xc0017654f00dd00d);
using Pixels = std::array<Byte, row_bytes>;
struct alignas(64) Plane { std::array<Byte, row_bytes + 64> bytes; };

// Encode from known pixels, using the PNG definition and its left/up/corner tie order.
int prediction(unsigned kind, int left, int up, int corner) {
    if (kind == 0) return 0;
    if (kind == 1) return left;
    if (kind == 2) return up;
    if (kind == 3) return (left + up) / 2;
    const int target = left + up - corner;
    const std::array<int, 3> choices{left, up, corner};
    return *std::min_element(choices.begin(), choices.end(), [target](int a, int b) {
        return std::abs(target - a) < std::abs(target - b);
    });
}

void encode(const Byte *raw, const Byte *previous, Byte *residual,
            std::size_t n, unsigned kind, std::size_t bpp) {
    for (std::size_t i = 0; i < n; ++i) {
        const int left = i >= bpp ? raw[i - bpp] : 0;
        const int up = previous ? previous[i] : 0;
        const int corner = previous && i >= bpp ? previous[i - bpp] : 0;
        residual[i] = static_cast<Byte>(raw[i] - prediction(kind, left, up, corner));
    }
}

Pixels image_row(std::size_t y) {
    constexpr Byte palette[4][channels] = {
        {9, 30, 64, 255}, {13, 33, 69, 255}, {91, 194, 171, 112}, {255, 192, 16, 255},
    };
    Pixels row;
    for (std::size_t x = 0; x < width; ++x)
        std::copy_n(palette[(x / 48 + y / 9) % 4], channels, row.begin() + channels * x);
    return row;
}

void check_rows(RowFn fn) {
    std::array<Byte, 40> raw, prior, residual, dst;
    for (std::size_t i = 0; i < raw.size(); ++i) {
        raw[i] = static_cast<Byte>(i * i * 17 + i * 73 + 211);
        prior[i] = static_cast<Byte>(i * i * 29 + i * 41 + 127);
    }
    for (std::size_t bpp : {1, 2, 3, 4, 6, 8}) {
        const auto n = 3 * bpp + 1;
        for (unsigned kind = 0; kind < 5; ++kind) {
            for (std::size_t prior_n : {std::size_t{0}, n, n + 3}) {
                const Byte *top = prior_n ? prior.data() : nullptr;
                encode(raw.data(), top, residual.data(), n, kind, bpp);
                dst.fill(guard);
                auto written = untouched;
                bench::require(fn(residual.data(), n, top, prior_n, dst.data() + 1, n + 3, kind, bpp, &written)
                               && written == n, "valid partial row refused");
                bench::require(std::equal(raw.begin(), raw.begin() + n, dst.begin() + 1) && dst.front() == guard &&
                               std::all_of(dst.begin() + n + 1, dst.end(), [](Byte b) { return b == guard; }),
                               "partial row or guard differs");
            }
        }
    }
    // Distances tie at the second byte. A wrapping residual distinguishes the preferred endpoint.
    for (const auto &triple : {std::array<int, 3>{0, 3, 1}, {3, 0, 1}, {255, 249, 253}, {249, 255, 253}}) {
        const auto [a, b, c] = triple;
        raw[0] = static_cast<Byte>(a);
        raw[1] = static_cast<Byte>(251 + prediction(4, a, b, c));
        prior[0] = static_cast<Byte>(c);
        prior[1] = static_cast<Byte>(b);
        encode(raw.data(), prior.data(), residual.data(), 2, 4, 1);
        auto written = untouched;
        bench::require(fn(residual.data(), 2, prior.data(), 2, dst.data(), 2, 4, 1, &written)
                       && written == 2 && dst[0] == raw[0] && dst[1] == raw[1], "Paeth tie differs");
    }
    auto written = untouched;
    bench::require(fn(raw.data(), 16, raw.data(), 16, dst.data(), 16, 2, 4, &written) && written == 16,
                   "read-only aliases refused");
    for (std::size_t i = 0; i < 16; ++i)
        bench::require(dst[i] == static_cast<Byte>(2 * raw[i]), "read-only aliases decoded incorrectly");
}

void check_refusals(RowFn fn) {
    using Words = std::array<std::uint64_t, 8>;
    Words source, previous, output;
    source.fill(untouched); previous.fill(untouched); output.fill(untouched);
    const auto original = output;
    auto *src = reinterpret_cast<Byte *>(source.data());
    auto *prior = reinterpret_cast<Byte *>(previous.data());
    auto *dst = reinterpret_cast<Byte *>(output.data());
    auto written = untouched;
    auto refuse = [&](const Byte *s, std::size_t n, const Byte *p, std::size_t pn, Byte *d, std::size_t cap,
                      unsigned kind, unsigned bpp, std::uint64_t *count) {
        bench::require(!fn(s, n, p, pn, d, cap, kind, bpp, count) && written == untouched &&
                       source == original && previous == original && output == original,
                       "invalid row accepted or caller storage changed");
    };
    refuse(src, 8, prior, 8, dst, 7, 2, 4, &written);
    refuse(src, 8, prior, 7, dst, 8, 4, 4, &written);
    refuse(src, 3, prior, 3, dst, 8, 4, 4, &written);
    refuse(src, 8, prior, 8, dst, 8, 5, 4, &written);
    for (unsigned bpp : {0, 5, 7, 9}) refuse(src, 8, prior, 8, dst, 8, 2, bpp, &written);
    refuse(dst + 12, 8, prior, 8, dst, 16, 2, 4, &written);
    refuse(src, 8, dst + 12, 8, dst, 16, 2, 4, &written);
    for (auto *count : {source.data(), previous.data(), output.data()})
        refuse(src, 8, prior, 8, dst, 8, 2, 4, count);
    refuse(nullptr, 8, prior, 8, dst, 8, 2, 4, &written);
    refuse(src, 8, nullptr, 8, dst, 8, 2, 4, &written);
    refuse(src, 8, prior, 8, nullptr, 8, 2, 4, &written);
    refuse(src, 8, prior, 8, dst, 8, 2, 4, nullptr);
    refuse(src, 8, prior, 8, dst, SIZE_MAX, 2, 4, &written);
}
} // namespace

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    const auto fn = reinterpret_cast<RowFn>(symbol);
    require(settings.shape == "rgba8-512x384-up" || settings.shape == "rgba8-512x384-paeth", "unknown PNG shape");
    const unsigned filter = settings.shape == "rgba8-512x384-up" ? 2 : 4;
    check_rows(fn);
    check_refusals(fn);

    std::vector<Plane> encoded(height), raster(height);
    Pixels previous{};
    for (std::size_t y = 0; y < height; ++y) {
        const auto raw = image_row(y);
        const unsigned kind = y % 5;
        auto *src = encoded[y].bytes.data() + 16;
        auto &dst = raster[y].bytes;
        encode(raw.data(), previous.data(), src, row_bytes, kind, channels);
        dst.fill(guard);
        auto written = untouched;
        require(fn(src, row_bytes, y ? raster[y - 1].bytes.data() : nullptr, y ? row_bytes : 0,
                   dst.data(), row_bytes, kind, channels, &written) && written == row_bytes,
                "packed-profile scanline refused");
        require(std::equal(raw.begin(), raw.end(), dst.begin()) &&
                std::all_of(dst.begin() + row_bytes, dst.end(), [](Byte b) { return b == guard; }),
                "packed-profile scanline or guard differs");
        previous = raw;
    }

    const auto count = (height - 1 - filter) / 5 + 1;
    std::size_t y = filter + 5 * (settings.seed % count);
    return measure(settings, [&](std::uint64_t i) {
        auto *dst = raster[y].bytes.data();
        std::uint64_t written;
        require(fn(encoded[y].bytes.data() + 16, row_bytes, raster[y - 1].bytes.data(), row_bytes,
                   dst, row_bytes, filter, channels, &written) && written == row_bytes, "timed scanline refused");
        y += 5;
        if (y >= height) y = filter;
        return written + dst[i % row_bytes];
    });
}
