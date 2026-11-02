#include <cstddef>
#include <cstdint>
#include <cstring>

#if defined(__SSSE3__) && !defined(WAVE_PORTABLE_CPP)
#include <tmmintrin.h>
#include <utility>

template <unsigned J> static constexpr unsigned reversed_byte = J / 3 * 3 + 2 - J % 3;

template <unsigned Offset, std::size_t... Lanes>
static inline void packed_chunk(const std::uint8_t *src, std::uint8_t *dst, std::index_sequence<Lanes...>) {
    constexpr unsigned left = Offset / 3 * 3;
    constexpr unsigned right = left + 16 < 32 ? left + 16 : 32;
    const auto a = _mm_loadu_si128(reinterpret_cast<const __m128i *>(src + left));
    const auto b = _mm_loadu_si128(reinterpret_cast<const __m128i *>(src + right));
    // pshufb zeros lanes whose mask has its top bit set. Each output has exactly one source.
    const auto low = _mm_setr_epi8(static_cast<char>(reversed_byte<Offset + Lanes> < left + 16
                               ? reversed_byte<Offset + Lanes> - left : 128)...);
    const auto high = _mm_setr_epi8(static_cast<char>(reversed_byte<Offset + Lanes> >= left + 16
                                ? reversed_byte<Offset + Lanes> - right : 128)...);
    const auto value = _mm_or_si128(_mm_shuffle_epi8(a, low), _mm_shuffle_epi8(b, high));
    _mm_storeu_si128(reinterpret_cast<__m128i *>(dst + Offset), value);
}
#endif

static bool valid(std::uintptr_t p, std::size_t n) {
    return !n || (p && n - 1 <= UINTPTR_MAX - p);
}
static bool overlaps(std::uintptr_t a, std::size_t n, std::uintptr_t b, std::size_t m) {
    return n && m && (a <= b ? b - a < n : a - b < m);
}

template <std::size_t W>
static inline void swap_samples(const std::uint8_t *__restrict src, std::uint8_t *__restrict dst, std::size_t n) {
    if constexpr (W == 1) {
        if (n) std::memcpy(dst, src, n);
    } else {
        std::size_t i = 0;
#if defined(__SSSE3__) && !defined(WAVE_PORTABLE_CPP)
        if constexpr (W == 3) {
            for (; n - i >= 48; i += 48) {
                packed_chunk<0>(src+i, dst+i, std::make_index_sequence<16>{});
                packed_chunk<16>(src+i, dst+i, std::make_index_sequence<16>{});
                packed_chunk<32>(src+i, dst+i, std::make_index_sequence<16>{});
            }
        }
#endif
        for (; i < n; i += W) {
            if constexpr (W == 2) {
                std::uint16_t value;
                std::memcpy(&value, src + i, W);
                value = __builtin_bswap16(value);
                std::memcpy(dst + i, &value, W);
            } else if constexpr (W == 4) {
                std::uint32_t value;
                std::memcpy(&value, src + i, W);
                value = __builtin_bswap32(value);
                std::memcpy(dst + i, &value, W);
            } else {
                for (std::size_t j = 0; j < W; ++j) dst[i + j] = src[i + W - 1 - j];
            }
        }
    }
}

extern "C" bool vive_entry(const std::uint8_t *src, std::size_t n, std::uint8_t *dst,
                           std::size_t m, std::uint64_t bits, std::uint64_t *result) {
    const auto a = reinterpret_cast<std::uintptr_t>(src), b = reinterpret_cast<std::uintptr_t>(dst);
    const auto r = reinterpret_cast<std::uintptr_t>(result);
    if (!valid(r, 8) || !valid(a, n) || !valid(b, m) || overlaps(a,n,r,8) ||
        overlaps(b,m,r,8) || overlaps(a,n,b,m) || n > m) return false;
    switch (bits) {
        case 8: swap_samples<1>(src,dst,n); break;
        case 16: if (n % 2) return false; swap_samples<2>(src,dst,n); break;
        case 24: if (n % 3) return false; swap_samples<3>(src,dst,n); break;
        case 32: if (n % 4) return false; swap_samples<4>(src,dst,n); break;
        default: return false;
    }
    *result = n;
    return true;
}
