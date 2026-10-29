/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VV_FINITE_FMA_H
#define VV_FINITE_FMA_H
#include <immintrin.h>
#include <stdint.h>
#include <stdbool.h>
#include <string.h>

static inline __m256 vv_fma_load8(const void *p) {
    __m256 v;
    memcpy(&v, p, sizeof v);
    return v;
}

/* Masking the fraction first makes every compared word a normal number,
   zero or infinity, including when the original bits encode a signaling NaN. */
static inline __m256 vv_fma_special(__m256 v) {
    __m256 exponent = _mm256_castsi256_ps(_mm256_set1_epi32(0x7f800000));
    return _mm256_cmp_ps(_mm256_and_ps(v, exponent), exponent, _CMP_EQ_OQ);
}

static inline bool vv_finite_f32_view(const uint8_t *data, size_t len) {
    __m256 special = _mm256_setzero_ps();
    size_t i = 0;
    for (; len - i >= 32; i += 32)
        special = _mm256_or_ps(special, vv_fma_special(vv_fma_load8(data + i)));
    if (!_mm256_testz_ps(special, special)) return false;
    for (; len - i >= 4; i += 4) {
        uint32_t bits;
        memcpy(&bits, data + i, sizeof bits);
        if ((bits & 0x7f800000u) == 0x7f800000u) return false;
    }
    return true;
}

/* Each scalar lane retains its original FMA order. The caller has certified
   both immutable views and the two byte intervals for all remaining groups. */
static inline bool vv_finite_fma_row(uint32_t words[8], const uint8_t *left,
                                    const uint8_t *right, size_t groups) {
    __m256 acc = vv_fma_load8(words);
    __m256 special = vv_fma_special(acc);
    if (!_mm256_testz_ps(special, special)) return false;
    for (size_t i = 0; i < groups; ++i)
        acc = _mm256_fmadd_ps(vv_fma_load8(left + 32*i), vv_fma_load8(right + 32*i), acc);
    memcpy(words, &acc, sizeof acc);
    return true;
}
#endif
