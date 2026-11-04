/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_IEEE_LANES_H
#define VIVE_IEEE_LANES_H

/* The speculative group bounds how much work can be replayed. LLVM legalizes
   its logical lanes for the selected target. A scalar tail always exists. */
#if defined(__clang__) && defined(__OPTIMIZE__) && !defined(__OPTIMIZE_SIZE__)
#if __has_builtin(__builtin_convertvector) && __has_builtin(__builtin_reduce_or)
#include <errno.h>
#define VV_IEEE_LANES 16
#if __has_builtin(__builtin_elementwise_fma)
#define VV_IEEE_LANES_FMA 1
#endif

typedef uint8_t vv_ieee_lane_bytes __attribute__((ext_vector_type(VV_IEEE_LANES)));
typedef uint32_t vv_ieee_lane_u32 __attribute__((ext_vector_type(VV_IEEE_LANES)));
typedef int32_t vv_ieee_lane_i32 __attribute__((ext_vector_type(VV_IEEE_LANES)));
typedef uint64_t vv_ieee_lane_words __attribute__((ext_vector_type(VV_IEEE_LANES)));
typedef float vv_ieee_lane_floats __attribute__((ext_vector_type(VV_IEEE_LANES)));

static inline vv_ieee_lane_u32 vv_ieee_lane_read(const uint8_t *src) {
    vv_ieee_lane_bytes bytes;
    (memcpy)(&bytes, src, sizeof bytes);
    return __builtin_convertvector(bytes, vv_ieee_lane_u32);
}
static inline vv_ieee_lane_words vv_ieee_lane_offsets(void) {
    vv_ieee_lane_words indices;
    for (unsigned i = 0; i < VV_IEEE_LANES; ++i) indices[i] = i;
    return indices;
}
/* The fitted counter cannot wrap in this group. Clip its distance to the
   uniform limit before adding the inclusive endpoint. */
static inline uint32_t vv_ieee_lane_prefix(uint64_t first, uint64_t limit, bool inclusive) {
    if (first > limit) return 0;
    const uint64_t distance = limit - first;
    return distance >= VV_IEEE_LANES ? VV_IEEE_LANES : (uint32_t)distance + (uint32_t)inclusive;
}
static inline vv_ieee_lane_floats vv_ieee_lane_float(vv_ieee_lane_u32 bits) {
    return (vv_ieee_lane_floats)bits;
}
static inline vv_ieee_lane_u32 vv_ieee_lane_bits(vv_ieee_lane_floats value) {
    return (vv_ieee_lane_u32)value;
}
static inline vv_ieee_lane_floats vv_ieee_lane_sqrt(vv_ieee_lane_floats value) {
#if __has_builtin(__builtin_elementwise_sqrt)
    return __builtin_elementwise_sqrt(value);
#else
    for (unsigned i = 0; i < VV_IEEE_LANES; ++i) value[i] = sqrtf(value[i]);
    return value;
#endif
}

#endif
#endif
#endif
