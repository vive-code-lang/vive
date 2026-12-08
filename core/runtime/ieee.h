/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_IEEE_H
#define VIVE_IEEE_H

#include <stdint.h>
#include <stdbool.h>
#include <string.h>
#include <float.h>
#include <math.h>
#if defined(__FAST_MATH__) || (defined(__FINITE_MATH_ONLY__) && __FINITE_MATH_ONLY__)
#error "Vive floating point requires strict IEEE arithmetic"
#endif
#if defined(__clang__)
#define VV_IEEE_STRICT_BEGIN _Pragma("float_control(precise,on,push)") _Pragma("STDC FENV_ACCESS ON") _Pragma("STDC FP_CONTRACT OFF")
#define VV_IEEE_STRICT_END _Pragma("STDC FENV_ACCESS OFF") _Pragma("float_control(pop)")
#elif defined(__GNUC__)
#define VV_IEEE_STRICT_BEGIN _Pragma("GCC push_options") _Pragma("GCC optimize (\"no-fast-math\",\"rounding-math\",\"fp-contract=off\")")
#define VV_IEEE_STRICT_END _Pragma("GCC pop_options")
#else
#define VV_IEEE_STRICT_BEGIN _Pragma("STDC FENV_ACCESS ON") _Pragma("STDC FP_CONTRACT OFF")
#define VV_IEEE_STRICT_END _Pragma("STDC FENV_ACCESS DEFAULT") _Pragma("STDC FP_CONTRACT DEFAULT")
#endif
VV_IEEE_STRICT_BEGIN
#ifdef __cplusplus
#define VV_IEEE_ASSERT static_assert
#else
#define VV_IEEE_ASSERT _Static_assert
#endif
VV_IEEE_ASSERT(sizeof(float) == 4 && sizeof(double) == 8 && FLT_RADIX == 2 &&
               FLT_MANT_DIG == 24 && DBL_MANT_DIG == 53 && FLT_MAX_EXP == 128 &&
               DBL_MAX_EXP == 1024 && (FLT_EVAL_METHOD == 0 || FLT_EVAL_METHOD == 16), "Vive binary32/64 target");

/* Clang lowers the elementwise builtin to a constrained square root under
   FENV_ACCESS. A libm call annotated const can disappear when only its
   exception flags are observed, even inside a precise arithmetic scope.
   Keep the library call when it must also set errno on a domain error. */
#if defined(__clang__)
#if __has_builtin(__builtin_elementwise_sqrt)
#define VV_IEEE_DOMAIN_SQRT32 __builtin_elementwise_sqrt
#define VV_IEEE_DOMAIN_SQRT64 __builtin_elementwise_sqrt
#endif
#endif
#ifndef VV_IEEE_DOMAIN_SQRT32
#define VV_IEEE_DOMAIN_SQRT32 sqrtf
#define VV_IEEE_DOMAIN_SQRT64 sqrt
#endif
#if defined(__NO_MATH_ERRNO__)
#define VV_IEEE_SQRT32 VV_IEEE_DOMAIN_SQRT32
#define VV_IEEE_SQRT64 VV_IEEE_DOMAIN_SQRT64
#else
#define VV_IEEE_SQRT32 sqrtf
#define VV_IEEE_SQRT64 sqrt
#endif

/* A native expression and its caller can have different FP evaluation modes.
   Keep representation changes in the caller: even an always_inline function
   can become a real call across that boundary in Clang. */
#if defined(__has_builtin)
#if __has_builtin(__builtin_bit_cast)
#define VV_IEEE_HAS_BIT_CAST 1
#endif
#endif
#ifdef VV_IEEE_HAS_BIT_CAST
#define vv_ieee_f32(bits) __builtin_bit_cast(float, (uint32_t)(bits))
#define vv_ieee_f64(bits) __builtin_bit_cast(double, (uint64_t)(bits))
#define vv_ieee_bits32(value) __builtin_bit_cast(uint32_t, (float)(value))
#define vv_ieee_bits64(value) __builtin_bit_cast(uint64_t, (double)(value))
#undef VV_IEEE_HAS_BIT_CAST
#else
#if defined(__GNUC__)
#define VV_IEEE_BITCAST static inline __attribute__((always_inline))
#else
#define VV_IEEE_BITCAST static inline
#endif
VV_IEEE_BITCAST float vv_ieee_f32(uint32_t bits) {
    float value; memcpy(&value,&bits,sizeof(value)); return value;
}
VV_IEEE_BITCAST double vv_ieee_f64(uint64_t bits) {
    double value; memcpy(&value,&bits,sizeof(value)); return value;
}
VV_IEEE_BITCAST uint32_t vv_ieee_bits32(float value) {
    uint32_t bits; memcpy(&bits,&value,sizeof(bits)); return bits;
}
VV_IEEE_BITCAST uint64_t vv_ieee_bits64(double value) {
    uint64_t bits; memcpy(&bits,&value,sizeof(bits)); return bits;
}
#undef VV_IEEE_BITCAST
#endif

/* GCC can sink arithmetic past a later refusal even with rounding-math.
   Keep its status effects at the call site when the result becomes dead.
   Let the compiler choose a register, memory or an immediate operand. */
#if defined(__GNUC__) && !defined(__clang__)
#define VV_IEEE_OBSERVE(value) __asm__ __volatile__("" : : "g"(value))
#else
#define VV_IEEE_OBSERVE(value) ((void)(value))
#endif

/* A caller can discard or overwrite an entire result row. Keep its
   status-producing stores live even after inlining. The input describes
   that storage without reading it or clobbering unrelated memory. */
#if defined(__GNUC__) && !defined(__clang__)
#define VV_IEEE_OBSERVE_BYTES(ptr) __asm__ __volatile__("" : : "m" (*(const unsigned char (*)[])(ptr)))
#else
#define VV_IEEE_OBSERVE_BYTES(ptr) ((void)(ptr))
#endif

/* A C compiler may fold exact cancellation of literal inputs to positive
   zero even under downward rounding. Keep constants opaque in a strict
   expression. Testing the saved value avoids evaluating a nested strict
   operation twice. Keep operands in floating registers where available. */
#if defined(__GNUC__)
#if defined(__x86_64__)
#define VV_IEEE_FLOAT_REGISTER "v"
#elif defined(__aarch64__)
#define VV_IEEE_FLOAT_REGISTER "w"
#endif
#ifdef VV_IEEE_FLOAT_REGISTER
#define VV_IEEE_REGISTER VV_IEEE_FLOAT_REGISTER
#else
#define VV_IEEE_REGISTER "g"
#endif
#define VV_IEEE_CONSTANT(value) __extension__ ({ \
    __typeof__(+(value)) vv_operand = (value); \
    if (__builtin_constant_p(vv_operand)) __asm__("" : "+" VV_IEEE_REGISTER (vv_operand)); \
    vv_operand; \
})
#else
#define VV_IEEE_CONSTANT(value) (value)
#endif

/* Each computed result can affect the flags even if a later selection
   discards it. Register inputs let the vectorizer retain every result
   without materializing the complete group on the stack. */
#if defined(VV_IEEE_FLOAT_REGISTER) && !defined(__clang__)
/* Match the unit's vector alignment. Allow memory under register pressure. */
#if defined(__x86_64__) && defined(__BIGGEST_ALIGNMENT__)
#define VV_IEEE_GROUP_SIZE(bytes) ((bytes) % __BIGGEST_ALIGNMENT__ == 0 ? __BIGGEST_ALIGNMENT__ : 16)
#define VV_IEEE_GROUP_INPUT VV_IEEE_FLOAT_REGISTER "m"
#else
#define VV_IEEE_GROUP_SIZE(bytes) 16
#define VV_IEEE_GROUP_INPUT VV_IEEE_FLOAT_REGISTER
#endif
#define VV_IEEE_OBSERVE_GROUP(group) do { \
    typedef unsigned char vv_block __attribute__((vector_size(VV_IEEE_GROUP_SIZE(sizeof(group))))); \
    if (sizeof(group) % sizeof(vv_block)) { VV_IEEE_OBSERVE(group); } \
    else for (size_t vv_i = 0; vv_i < sizeof(group); vv_i += sizeof(vv_block)) { \
        vv_block vv_bits; \
        (memcpy)(&vv_bits, (const unsigned char *)&(group) + vv_i, sizeof(vv_bits)); \
        __asm__ __volatile__("" : : VV_IEEE_GROUP_INPUT (vv_bits)); \
    } \
} while (0)
#else
#define VV_IEEE_OBSERVE_GROUP(group) VV_IEEE_OBSERVE(group)
#endif

/* GCC rounding-math merges arithmetic across calls, moves it across
   stores with traps enabled and discards it on refusal. Fresh inputs
   order the operation after prior effects, and its result orders it
   before later effects. */
#if defined(__GNUC__) && !defined(__clang__)
#define VV_IEEE_EVAL_AS(reg, value) __extension__ ({ \
    __typeof__(+(value)) vv_operand = (value); \
    __asm__ __volatile__("" : "+" reg (vv_operand) : : "memory"); \
    vv_operand; \
})
#define VV_IEEE_EVAL(value) VV_IEEE_EVAL_AS(VV_IEEE_REGISTER, value)
/* Integer-to-float casts can consume a general or floating register. */
#define VV_IEEE_INTEGER_OPERAND(value) VV_IEEE_EVAL_AS("r" VV_IEEE_REGISTER, value)
/* Comparisons and conversions to integers produce ordinary word results. */
#define VV_IEEE_EVAL_WORD(value) VV_IEEE_EVAL_AS("r", value)
#define VV_IEEE_TRAPPING_WORD(value) VV_IEEE_EVAL_WORD(value)
#else
#define VV_IEEE_EVAL(value) VV_IEEE_CONSTANT(value)
#define VV_IEEE_INTEGER_OPERAND(value) VV_IEEE_EVAL(value)
#define VV_IEEE_EVAL_WORD(value) VV_IEEE_EVAL(value)
#define VV_IEEE_TRAPPING_WORD(value) VV_IEEE_TRAPPING(value)
#endif

/* With traps unmasked, even a scalar operator can signal before its
   result is published. Clang can combine consecutive stores across
   constrained FP operations. Preserve the prefix visible to a signal. */
#if defined(__clang__)
#define VV_IEEE_TRAPPING(value) __extension__ ({ \
    __atomic_signal_fence(__ATOMIC_SEQ_CST); \
    __typeof__(+(value)) vv_result = VV_IEEE_EVAL(value); \
    __atomic_signal_fence(__ATOMIC_SEQ_CST); \
    vv_result; \
})
#else
#define VV_IEEE_TRAPPING(value) VV_IEEE_EVAL(value)
#endif

/* GCC must get a distinct tag after an external effect. Clang already
   orders arithmetic across such calls but may fold an exact expression
   with constant operands using the wrong FP controls. */
static inline uint64_t vv_ieee_group(void) {
    uint64_t zero = 0;
#if defined(__clang__)
    __asm__("" : "+r"(zero));
#elif defined(__GNUC__)
    __asm__ __volatile__("" : "+r"(zero) : : "memory");
#endif
    return zero;
}

/* A fresh tag identifies the current fitted group. A tied register
   captures direct operands once at entry, without reading the bytes
   behind a pointer. Computed integer operands can lose their incoming
   dependencies during C optimization, so they consume the zero tag
   as a bitmask. Both forms let the lane loop vectorize. */
#if defined(__GNUC__)
#define VV_IEEE_HOLD(reg, group, value) __extension__ ({ \
    __typeof__((value) + 0) vv_operand = (value); \
    __asm__("" : "+" reg (vv_operand) : "r"(group)); \
    vv_operand; \
})
#define VV_IEEE_CAPTURE(group, value) VV_IEEE_HOLD("r", group, value)
#define VV_IEEE_MIX(group, value) ((value) ^ (__typeof__(value))(group))
#else
#define VV_IEEE_CAPTURE(group, value) (value)
#define VV_IEEE_MIX(group, value) (value)
#endif

/* Keep a uniform coefficient in a floating register for broadcast. */
#ifdef VV_IEEE_FLOAT_REGISTER
#define VV_IEEE_CAPTURE32(group, bits) vv_ieee_bits32(VV_IEEE_HOLD(VV_IEEE_FLOAT_REGISTER, group, vv_ieee_f32(bits)))
#define VV_IEEE_CAPTURE64(group, bits) vv_ieee_bits64(VV_IEEE_HOLD(VV_IEEE_FLOAT_REGISTER, group, vv_ieee_f64(bits)))
#else
#define VV_IEEE_CAPTURE32 VV_IEEE_CAPTURE
#define VV_IEEE_CAPTURE64 VV_IEEE_CAPTURE
#endif

/* Scope contraction to a single authored ambient expression. */
#if defined(__clang__)
#define VV_IEEE_CONTRACT_BEGIN _Pragma("STDC FP_CONTRACT DEFAULT")
#define VV_IEEE_CONTRACT_END _Pragma("STDC FP_CONTRACT OFF")
#elif defined(__GNUC__)
#define VV_IEEE_CONTRACT_BEGIN _Pragma("GCC push_options") _Pragma("GCC reset_options") _Pragma("GCC optimize (\"no-fast-math\",\"rounding-math\")")
#define VV_IEEE_CONTRACT_END _Pragma("GCC pop_options")
#else
#define VV_IEEE_CONTRACT_BEGIN _Pragma("STDC FP_CONTRACT DEFAULT")
#define VV_IEEE_CONTRACT_END _Pragma("STDC FP_CONTRACT OFF")
#endif
#define VV_IEEE_NATIVE_BEGIN VV_IEEE_STRICT_END
#define VV_IEEE_NATIVE_END VV_IEEE_STRICT_BEGIN
#if defined(__GNUC__) && !defined(__clang__) && __GNUC__ >= 9
/* Each native expression call runs in the environment at its call site. */
#define VV_IEEE_NATIVE_LEAF __attribute__((noipa))
#elif defined(__clang__) || defined(__GNUC__)
#define VV_IEEE_NATIVE_LEAF __attribute__((noinline))
#else
#define VV_IEEE_NATIVE_LEAF
#endif

#include "ieee_half.h"
#undef VV_IEEE_ASSERT
#include "ieee_control.h"
#include "ieee_lanes.h"
VV_IEEE_STRICT_END
#endif
