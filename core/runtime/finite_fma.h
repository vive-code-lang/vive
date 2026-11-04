/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VV_FINITE_FMA_H
#define VV_FINITE_FMA_H

/* The source has eight independent accumulators. Load the checked little-
   endian binary32 values and give LLVM one fused operation per lane. */
typedef uint32_t vv_fma_bits __attribute__((ext_vector_type(8)));
typedef float vv_fma_values __attribute__((ext_vector_type(8)));

static inline uint32_t vv_fma_word(const uint8_t *p) {
    return (uint32_t)p[0] | (uint32_t)p[1] << 8 | (uint32_t)p[2] << 16 | (uint32_t)p[3] << 24;
}

static inline vv_fma_values vv_fma_load(const uint8_t *p) {
    vv_fma_bits words;
    for (size_t i = 0; i < 8; ++i) words[i] = vv_fma_word(p + 4*i);
    return (vv_fma_values)words;
}

static inline bool vv_finite_f32_view(const uint8_t *data, size_t len) {
    uint32_t special = 0;
    for (size_t i = 0; i < len / 4; ++i)
        special |= (vv_fma_word(data + 4*i) & 0x7f800000u) == 0x7f800000u;
    return !special;
}

static inline bool vv_finite_fma_row(uint32_t words[8], const uint8_t *left,
                                    const uint8_t *right, size_t groups) {
    vv_fma_bits bits;
    (memcpy)(&bits, words, sizeof bits);
    if (__builtin_reduce_or((bits & 0x7f800000u) == 0x7f800000u)) return false;
    vv_fma_values acc = (vv_fma_values)bits;
    for (size_t i = 0; i < groups; ++i)
        acc = __builtin_elementwise_fma(vv_fma_load(left + 32*i), vv_fma_load(right + 32*i), acc);
    (memcpy)(words, &acc, sizeof acc);
    return true;
}
#endif
