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

typedef uint8_t vv_ieee_lane_bytes __attribute__((ext_vector_type(VV_IEEE_LANES)));
typedef uint16_t vv_ieee_lane_u16 __attribute__((ext_vector_type(VV_IEEE_LANES)));
typedef uint32_t vv_ieee_lane_u32 __attribute__((ext_vector_type(VV_IEEE_LANES)));
typedef int32_t vv_ieee_lane_i32 __attribute__((ext_vector_type(VV_IEEE_LANES)));
typedef int64_t vv_ieee_lane_i64 __attribute__((ext_vector_type(VV_IEEE_LANES)));
typedef uint64_t vv_ieee_lane_words __attribute__((ext_vector_type(VV_IEEE_LANES)));
typedef double vv_ieee_lane_doubles __attribute__((ext_vector_type(VV_IEEE_LANES)));
typedef float vv_ieee_lane_floats __attribute__((ext_vector_type(VV_IEEE_LANES)));

/* Keep vector values inside the caller's target-specific ABI. */
static const vv_ieee_lane_words vv_ieee_lane_offsets = {
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15
};
/* The fitted counter cannot wrap in this group. Clip its distance to the
   uniform limit before adding the inclusive endpoint. */
static inline uint32_t vv_ieee_lane_prefix(uint64_t first, uint64_t limit, bool inclusive) {
    if (first > limit) return 0;
    const uint64_t distance = limit - first;
    return distance >= VV_IEEE_LANES ? VV_IEEE_LANES : (uint32_t)distance + (uint32_t)inclusive;
}
#if __has_builtin(__builtin_elementwise_sqrt)
#define vv_ieee_lane_sqrt __builtin_elementwise_sqrt
#define vv_ieee_lane_sqrt64 __builtin_elementwise_sqrt
#else
#define vv_ieee_lane_sqrt(x) __extension__ ({ \
    vv_ieee_lane_floats roots = (x); \
    for (unsigned i = 0; i < VV_IEEE_LANES; ++i) roots[i] = sqrtf(roots[i]); \
    roots; \
})
#define vv_ieee_lane_sqrt64(x) __extension__ ({ \
    vv_ieee_lane_doubles roots = (x); \
    for (unsigned i = 0; i < VV_IEEE_LANES; ++i) roots[i] = sqrt(roots[i]); \
    roots; \
})
#endif

#endif
#endif
#endif
