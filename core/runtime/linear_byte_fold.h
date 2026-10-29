/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VV_LINEAR_BYTE_FOLD_H
#define VV_LINEAR_BYTE_FOLD_H

#include <immintrin.h>
#include <stddef.h>
#include <stdint.h>

#define VV_FOLD_TARGET __attribute__((target("pclmul,sse2")))

static inline VV_FOLD_TARGET __m128i vv_fold_lane(__m128i lane, __m128i input, __m128i keys) {
    __m128i lo = _mm_clmulepi64_si128(lane, keys, 0x00);
    __m128i hi = _mm_clmulepi64_si128(lane, keys, 0x11);
    return _mm_xor_si128(input, _mm_xor_si128(lo, hi));
}

/* Each lane holds sixteen bytes, interpreted little endian. The checked
   products advance its contribution by 64 bytes between stripes and by
   16 bytes when combining neighbors. The caller supplies complete blocks. */
static VV_FOLD_TARGET uint32_t vv_fold_products(uint32_t state, const uint8_t *src, size_t n,
        uint64_t next_lo, uint64_t next_hi, uint64_t stripe_lo, uint64_t stripe_hi,
        uint64_t k4, uint64_t k5, uint64_t modulus, uint64_t reciprocal) {
    const __m128i stripe = _mm_set_epi64x(stripe_hi, stripe_lo);
    const __m128i next = _mm_set_epi64x(next_hi, next_lo);
    __m128i lanes[4];
    for (unsigned j = 0; j < 4; ++j)
        lanes[j] = _mm_loadu_si128((const __m128i *)(src + 16*j));
    lanes[0] = _mm_xor_si128(lanes[0], _mm_cvtsi32_si128((int32_t)state));
    src += 64;
    n -= 64;
    while (n >= 64) {
        for (unsigned j = 0; j < 4; ++j) {
            __m128i block = _mm_loadu_si128((const __m128i *)(src + 16*j));
            lanes[j] = vv_fold_lane(lanes[j], block, stripe);
        }
        src += 64;
        n -= 64;
    }
    __m128i v = lanes[0];
    for (unsigned j = 1; j < 4; ++j)
        v = vv_fold_lane(v, lanes[j], next);
    while (n >= 16) {
        v = vv_fold_lane(v, _mm_loadu_si128((const __m128i *)src), next);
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
#endif
