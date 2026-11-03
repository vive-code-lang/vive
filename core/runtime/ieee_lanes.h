/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_IEEE_LANES_H
#define VIVE_IEEE_LANES_H

/* The checked scalar loop is available on every target. These types describe
   the lanes supported by the C translation unit's selected CPU. */
#if defined(__clang__) && defined(__OPTIMIZE__) && !defined(__OPTIMIZE_SIZE__) && \
    (defined(__x86_64__) || (defined(__aarch64__) && defined(__ARM_NEON)))
#if __has_builtin(__builtin_convertvector) && __has_builtin(__builtin_reduce_or)
/* Four NEON vectors amortize one group validation and status snapshot.
   The x86 versions use the widest enabled packed square root. */
#if (defined(__aarch64__) && __has_builtin(__builtin_elementwise_sqrt)) || \
    (defined(__AVX512F__) && (__has_builtin(__builtin_elementwise_sqrt) || __has_builtin(__builtin_ia32_sqrtps512)))
#define VV_IEEE_LANES 16
#elif defined(__AVX2__) && (__has_builtin(__builtin_elementwise_sqrt) || __has_builtin(__builtin_ia32_sqrtps256))
#define VV_IEEE_LANES 8
#else
#define VV_IEEE_LANES 4
#endif
#if __has_builtin(__builtin_elementwise_fma) && (defined(__FMA__) || defined(__aarch64__))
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
#elif defined(__x86_64__) && VV_IEEE_LANES == 16
    return __builtin_ia32_sqrtps512(value, 4) /* current MXCSR rounding */;
#elif defined(__x86_64__) && VV_IEEE_LANES == 8
    return __builtin_ia32_sqrtps256(value);
#elif defined(__x86_64__)
    return _mm_sqrt_ps(value);
#else
    __asm__ volatile("fsqrt %0.4s, %1.4s" : "=w"(value) : "w"(value));
    return value;
#endif
}

/* A rejected group re-enters its original scalar operations, including libm
   domain and range behavior. Restore the sticky status of its last commit. */
static inline uint64_t vv_ieee_lane_status(void) {
#if defined(__x86_64__)
    return _mm_getcsr();
#else
    uint64_t status;
    __asm__ volatile("mrs %0, fpsr" : "=r"(status) : : "memory");
    return status;
#endif
}
static inline void vv_ieee_lane_restore(uint64_t status) {
#if defined(__x86_64__)
    _mm_setcsr((unsigned)status);
#else
    __asm__ volatile("msr fpsr, %0" : : "r"(status) : "memory");
#endif
}
#endif
#endif
#endif
