/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#if defined(__x86_64__)
#include <wmmintrin.h>

#define VV_FOLD_TARGET __attribute__((target("pclmul,sse2")))

static inline VV_FOLD_TARGET __m128i fold_lane(__m128i lane, __m128i input, __m128i keys) {
    __m128i lo = _mm_clmulepi64_si128(lane, keys, 0x00);
    __m128i hi = _mm_clmulepi64_si128(lane, keys, 0x11);
    return _mm_xor_si128(input, _mm_xor_si128(lo, hi));
}

/* Each lane holds sixteen bytes, interpreted little endian. The checked
   products advance its contribution by 64 bytes between stripes and by
   16 bytes when combining neighbors. The caller supplies complete blocks. */
static VV_FOLD_TARGET uint32_t fold_blocks(uint32_t state, const uint8_t *src, size_t n) {
    /* Reflected IEEE polynomial 0xedb88320. The stride keys advance a pair
       of residues by 16 or 64 bytes; the last pair gives Barrett reduction. */
    const uint64_t next_lo = UINT64_C(0x1751997d0);
    const uint64_t next_hi = UINT64_C(0xccaa009e);
    const uint64_t stripe_lo = UINT64_C(0x154442bd4);
    const uint64_t stripe_hi = UINT64_C(0x1c6e41596);
    const uint64_t k4 = UINT64_C(0xccaa009e);
    const uint64_t k5 = UINT64_C(0x163cd6124);
    const uint64_t modulus = UINT64_C(0x1db710641);
    const uint64_t reciprocal = UINT64_C(0x1f7011641);
    const __m128i stripe = _mm_set_epi64x(stripe_hi, stripe_lo);
    const __m128i next = _mm_set_epi64x(next_hi, next_lo);
    __m128i v = _mm_xor_si128(_mm_loadu_si128((const __m128i *)src),
                              _mm_cvtsi32_si128((int32_t)state));
    src += 16;
    n -= 16;
    if (n >= 48) {
        __m128i lanes[4];
        lanes[0] = v;
        for (unsigned j = 1; j < 4; ++j)
            lanes[j] = _mm_loadu_si128((const __m128i *)(src + 16*(j-1)));
        src += 48;
        n -= 48;
        while (n >= 64) {
            for (unsigned j = 0; j < 4; ++j) {
                __m128i block = _mm_loadu_si128((const __m128i *)(src + 16*j));
                lanes[j] = fold_lane(lanes[j], block, stripe);
            }
            src += 64;
            n -= 64;
        }
        v = lanes[0];
        for (unsigned j = 1; j < 4; ++j)
            v = fold_lane(v, lanes[j], next);
    }
    while (n >= 16) {
        v = fold_lane(v, _mm_loadu_si128((const __m128i *)src), next);
        src += 16;
        n -= 16;
    }
    const __m128i low32 = _mm_set_epi32(0, 0, 0, -1);
    v = _mm_xor_si128(_mm_srli_si128(v, 8), _mm_clmulepi64_si128(v, _mm_cvtsi64_si128(k4), 0));
    v = _mm_xor_si128(_mm_srli_si128(v, 4),
        _mm_clmulepi64_si128(_mm_and_si128(v, low32), _mm_cvtsi64_si128(k5), 0));
    const __m128i reduce = _mm_set_epi64x(reciprocal, modulus);
    __m128i q = _mm_clmulepi64_si128(_mm_and_si128(v, low32), reduce, 0x10);
    v = _mm_xor_si128(v, _mm_clmulepi64_si128(_mm_and_si128(q, low32), reduce, 0));
    return (uint32_t)_mm_cvtsi128_si32(_mm_srli_si128(v, 4));
}

#undef VV_FOLD_TARGET
#elif defined(__aarch64__) && defined(__ARM_FEATURE_CRC32)
#include <arm_acle.h>
static uint32_t fold_blocks(uint32_t state, const uint8_t *src, size_t len) {
    size_t i = 0;
    for (; len - i >= 8; i += 8) {
        uint64_t word;
        memcpy(&word, src + i, sizeof word);
#if __BYTE_ORDER__ == __ORDER_BIG_ENDIAN__
        word = __builtin_bswap64(word);
#endif
        state = __crc32d(state, word);
    }
    for (; i < len; ++i) state = __crc32b(state, src[i]);
    return state;
}
#endif

/* Report the exact prefix consumed. The checked caller handles any suffix. */
bool vive_crc32_ieee_prefix(const uint8_t *data, size_t len, uint64_t seed,
                            uint64_t *consumed, uint64_t *out) {
#if defined(__x86_64__)
    if (len < 16 || !__builtin_cpu_supports("pclmul")) return false;
    len -= len % 16;
#endif
#if defined(__x86_64__) || (defined(__aarch64__) && defined(__ARM_FEATURE_CRC32))
    *out = fold_blocks((uint32_t)seed, data, len);
    *consumed = len;
    return true;
#else
    (void)data; (void)len; (void)seed; (void)consumed; (void)out;
    return false;
#endif
}
