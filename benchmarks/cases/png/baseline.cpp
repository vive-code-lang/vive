// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstring>

namespace {
using Byte = std::uint8_t;

struct Range {
    std::uintptr_t first, last;
    bool valid;

    Range(const void *p, std::size_t n)
        : first(n ? reinterpret_cast<std::uintptr_t>(p) : UINTPTR_MAX),
          last(n ? first + n - 1 : 0), valid(!n || (p && last >= first)) {}

    bool overlaps(Range other) const {
        return first <= other.last && other.first <= last;
    }
};

enum Filter { None, Sub, Up, Average, Paeth };

inline Byte paeth(int a, int b, int c) {
    const int lo = std::min(a, b), hi = std::max(a, b);
    const int pivot = 3 * c - a - b;
    return pivot >= hi ? lo : pivot <= lo ? hi : c;
}

template<Filter filter>
void predict_row(const Byte *src, const Byte *previous, Byte *__restrict dst,
                 std::size_t n, std::size_t bpp, std::size_t start = 0) {
    for (std::size_t i = start; i < n; ++i) {
        const int left = i < bpp ? 0 : dst[i - bpp];
        const int up = previous ? previous[i] : 0;
        int prediction;
        if constexpr (filter == Sub) prediction = left;
        if constexpr (filter == Average) prediction = (left + up) / 2;
        if constexpr (filter == Paeth)
            prediction = paeth(left, up, i < bpp ? 0 : previous[i - bpp]);
        dst[i] = static_cast<Byte>(src[i] + prediction);
    }
}

// Each channel depends on the same channel of the preceding pixel.
template<std::size_t channels>
void paeth_pixels(const Byte *src, const Byte *previous, Byte *__restrict dst, std::size_t n) {
    using Pixel = Byte __attribute__((ext_vector_type(channels)));
    using Wide = std::int16_t __attribute__((ext_vector_type(channels)));
    Wide left{}, corner{};
    const auto whole = n - n % channels;
    for (std::size_t i = 0; i < whole; i += channels) {
        Pixel top, residual;
        std::memcpy(&top, previous + i, channels);
        std::memcpy(&residual, src + i, channels);
        const Wide above = __builtin_convertvector(top, Wide);
        const Wide lo = left < above ? left : above;
        const Wide hi = left > above ? left : above;
        const Wide pivot = 3 * corner - left - above;
        const Wide predicted = pivot >= hi ? lo : pivot <= lo ? hi : corner;
        const Pixel pixel = residual + __builtin_convertvector(predicted, Pixel);
        std::memcpy(dst + i, &pixel, channels);
        left = __builtin_convertvector(pixel, Wide);
        corner = above;
    }
    predict_row<Paeth>(src, previous, dst, n, channels, whole);
}

void decode(const Byte *src, const Byte *previous, Byte *__restrict dst,
            std::size_t n, Filter filter, std::size_t bpp) {
    switch (filter) {
    case None:
        std::memcpy(dst, src, n);
        break;
    case Up:
        if (previous)
            for (std::size_t i = 0; i < n; ++i) dst[i] = static_cast<Byte>(src[i] + previous[i]);
        else
            std::memcpy(dst, src, n);
        break;
    case Sub:
        predict_row<Sub>(src, previous, dst, n, bpp);
        break;
    case Average:
        predict_row<Average>(src, previous, dst, n, bpp);
        break;
    case Paeth:
        if (!previous) predict_row<Sub>(src, previous, dst, n, bpp);
        else if (bpp == 4) paeth_pixels<4>(src, previous, dst, n);
        else if (bpp == 8) paeth_pixels<8>(src, previous, dst, n);
        else predict_row<Paeth>(src, previous, dst, n, bpp);
        break;
    }
}
} // namespace

extern "C" bool cpp_png(const Byte *src, std::size_t n, const Byte *prior, std::size_t prior_n,
                        Byte *dst, std::size_t cap, std::uint64_t kind, std::uint64_t bpp,
                        std::uint64_t *written) {
    const Range input(src, n), previous(prior, prior_n), output(dst, cap), count(written, sizeof *written);
    if (!input.valid || !previous.valid || !output.valid || !count.valid ||
        output.overlaps(input) || output.overlaps(previous) || count.overlaps(input) ||
        count.overlaps(previous) || count.overlaps(output)) return false;
    if (kind > Paeth || !(bpp >= 1 && bpp <= 4 || bpp == 6 || bpp == 8) ||
        n < bpp || cap < n || (prior_n && prior_n < n)) return false;
    decode(src, prior_n ? prior : nullptr, dst, n, static_cast<Filter>(kind), bpp);
    *written = n;
    return true;
}
