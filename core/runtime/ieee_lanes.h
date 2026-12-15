/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_IEEE_LANES_H
#define VIVE_IEEE_LANES_H

/* The speculative group bounds how much work can be replayed. LLVM legalizes
   its logical lanes for the selected target. A scalar tail always exists. */
#define VV_IEEE_GROUP 16
#if defined(__clang__) && defined(__OPTIMIZE__) && !defined(__OPTIMIZE_SIZE__)
#if __has_builtin(__builtin_convertvector) && __has_builtin(__builtin_reduce_or)
#include <errno.h>
#define VV_IEEE_LANES VV_IEEE_GROUP
#if __has_builtin(__builtin_elementwise_fma)
#define VV_IEEE_LANES_FMA 1
#endif

/* All vector types and offsets in a group have the same number of lanes. */
#define VV_IEEE_PACK(n, ...) \
  typedef uint8_t vv_ieee_lane_bytes __attribute__((ext_vector_type(n))); \
  typedef uint16_t vv_ieee_lane_u16 __attribute__((ext_vector_type(n))); \
  typedef uint32_t vv_ieee_lane_u32 __attribute__((ext_vector_type(n))); \
  typedef int32_t vv_ieee_lane_i32 __attribute__((ext_vector_type(n))); \
  typedef int64_t vv_ieee_lane_i64 __attribute__((ext_vector_type(n))); \
  typedef uint64_t vv_ieee_lane_words __attribute__((ext_vector_type(n))); \
  typedef double vv_ieee_lane_doubles __attribute__((ext_vector_type(n))); \
  typedef float vv_ieee_lane_floats __attribute__((ext_vector_type(n))); \
  static const vv_ieee_lane_words vv_ieee_lane_offsets __attribute__((unused)) = {__VA_ARGS__}

VV_IEEE_PACK(VV_IEEE_LANES, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15);

/* A synthesized unsigned cast can subtract equal floats, giving -0 under
   downward rounding. UCVTF and unsigned AVX-512 conversions give +0.
   An x86 target clone can use a different instruction set. */
#if defined(__aarch64__) || (defined(__AVX512DQ__) && defined(__AVX512VL__) && !defined(VIVE_TARGET_CLONES))
#define VV_IEEE_UNSIGNED_MASK(width) UINT##width##_MAX
#else
#define VV_IEEE_UNSIGNED_MASK(width) (UINT##width##_MAX >> 1)
#endif

/* The fitted counter cannot wrap in this group. Clip its distance to the
   uniform limit before adding the inclusive endpoint. */
static inline uint32_t vv_ieee_lane_prefix(uint64_t first, uint64_t limit, bool inclusive) {
    if (first > limit) return 0;
    const uint64_t distance = limit - first;
    return distance >= VV_IEEE_LANES ? VV_IEEE_LANES : (uint32_t)distance + (uint32_t)inclusive;
}
/* Some targets round packed 64-bit integers twice through double. For
   strict nearest-even conversion, 32-bit magnitudes can round together
   before restoring the sign. Use a direct scalar cast for larger values. */
#if defined(__AVX512DQ__)
#define vv_ieee_lane_word_bits32(x) ((vv_ieee_lane_u32)__builtin_convertvector((x), vv_ieee_lane_floats))
#else
#define vv_ieee_lane_word_bits32(x) __extension__ ({ \
    const __typeof__(x) words = (x); \
    vv_ieee_lane_u32 result; \
    const vv_ieee_lane_words sign = (vv_ieee_lane_words)(words < 0); \
    const vv_ieee_lane_words mag = ((vv_ieee_lane_words)words ^ sign) - sign; \
    if (__builtin_reduce_or(mag) <= UINT32_MAX) { \
        const vv_ieee_lane_u32 narrow = __builtin_convertvector(mag, vv_ieee_lane_u32); \
        result = (vv_ieee_lane_u32)__builtin_convertvector(narrow, vv_ieee_lane_floats); \
        result ^= __builtin_convertvector(sign, vv_ieee_lane_u32) & UINT32_C(0x80000000); \
    } else { \
        for (size_t i = 0; i < VV_IEEE_LANES; ++i) \
            result[i] = vv_ieee_bits32(VV_IEEE_EVAL((float)VV_IEEE_EVAL_WORD(words[i]))); \
    } \
    result; \
})
#endif

#if __has_builtin(__builtin_elementwise_sqrt)
#define vv_ieee_lane_sqrt __builtin_elementwise_sqrt
#define vv_ieee_lane_sqrt64 __builtin_elementwise_sqrt
#else
#define vv_ieee_lane_sqrt(x) __extension__ ({ \
    vv_ieee_lane_floats roots = (x); \
    for (unsigned i = 0; i < sizeof(roots) / sizeof(roots[0]); ++i) roots[i] = sqrtf(roots[i]); \
    roots; \
})
#define vv_ieee_lane_sqrt64(x) __extension__ ({ \
    vv_ieee_lane_doubles roots = (x); \
    for (unsigned i = 0; i < sizeof(roots) / sizeof(roots[0]); ++i) roots[i] = sqrt(roots[i]); \
    roots; \
})
#endif

#endif
#endif
#endif
