// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef VIVE_TRANSPOSE_H
#define VIVE_TRANSPOSE_H
#include "vive_core.h"

#if VV_HAS_BUILTIN(__builtin_shufflevector)
/* Interleave groups of 1, 2, then 4 elements from pairs of input rows.
   After three stages the vectors are columns in bit-reversed order.
   These masks name lane values independently of the machine vector width. */
#define VV_LANE(bit, side, j) (((j) / (2 * (bit))) * (bit) + (j) % (bit) + (side) + (((j) & (bit)) ? 8 : 0))
#define VV_SHUFFLE(bit, side) __builtin_shufflevector(a, b, \
    VV_LANE(bit, side, 0), VV_LANE(bit, side, 1), VV_LANE(bit, side, 2), VV_LANE(bit, side, 3), \
    VV_LANE(bit, side, 4), VV_LANE(bit, side, 5), VV_LANE(bit, side, 6), VV_LANE(bit, side, 7))
#define VV_EXCHANGE(bit, i) do { \
    const vector a = v[i], b = v[(i) + (bit)]; \
    v[i] = VV_SHUFFLE(bit, 0); v[(i) + (bit)] = VV_SHUFFLE(bit, 4); \
} while (0)

#define VV_TRANSPOSE(bits) \
static inline void vv_transpose_##bits(const uint8_t *restrict src, size_t in_stride, \
        uint8_t *restrict dst, size_t out_stride, size_t rows, size_t cols) { \
    typedef uint##bits##_t element; \
    typedef element vector __attribute__((vector_size(8 * sizeof(element)))); \
    const size_t w = sizeof(element), full_rows = rows - rows % 8, full_cols = cols - cols % 8; \
    for (size_t r = 0; r < full_rows; r += 8) { \
        for (size_t c = 0; c < full_cols; c += 8) { \
            vector v[8]; \
            for (size_t j = 0; j < 8; ++j) \
                (memcpy)(&v[j], src + (c+j)*in_stride + r*w, sizeof(vector)); \
            VV_EXCHANGE(1,0); VV_EXCHANGE(1,2); VV_EXCHANGE(1,4); VV_EXCHANGE(1,6); \
            VV_EXCHANGE(2,0); VV_EXCHANGE(2,1); VV_EXCHANGE(2,4); VV_EXCHANGE(2,5); \
            VV_EXCHANGE(4,0); VV_EXCHANGE(4,1); VV_EXCHANGE(4,2); VV_EXCHANGE(4,3); \
            for (size_t i = 0; i < 8; ++i) \
                (memcpy)(dst + (r+i)*out_stride + c*w, &v[((i & 1) << 2) | (i & 2) | (i >> 2)], sizeof(vector)); \
        } \
    } \
    for (size_t r = 0; r < full_rows; ++r) \
        for (size_t c = full_cols; c < cols; ++c) \
            (memcpy)(dst + r*out_stride + c*w, src + c*in_stride + r*w, w); \
    for (size_t r = full_rows; r < rows; ++r) \
        for (size_t c = 0; c < cols; ++c) \
            (memcpy)(dst + r*out_stride + c*w, src + c*in_stride + r*w, w); \
}

VV_TRANSPOSE(8)
VV_TRANSPOSE(16)
VV_TRANSPOSE(32)
VV_TRANSPOSE(64)
#undef VV_TRANSPOSE
#undef VV_EXCHANGE
#undef VV_SHUFFLE
#undef VV_LANE
#endif
#endif
