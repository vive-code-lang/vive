/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_IEEE_INPUTS_H
#define VIVE_IEEE_INPUTS_H

#include <stddef.h>
#include <stdbool.h>
#include <stdint.h>
#include "ieee_control.h"

#if defined(__x86_64__) && defined(__SSE2_MATH__) && defined(__GNUC__) && !defined(VIVE_DISABLE_ASM)
/* FXSAVE reports the writable MXCSR bits. The default mask when the
   reported mask is zero excludes denormals-are-zero (bit 6). */
static __attribute__((noinline)) unsigned vv_probe_daz(void) {
    uint32_t state[128] __attribute__((aligned(16)));
    __asm__ volatile("fxsave %0" : "=m"(state));
    return 1u | (state[7] & 0x40u);
}

static bool vv_supports_daz(void) {
    static unsigned mask;
    unsigned current = __atomic_load_n(&mask, __ATOMIC_RELAXED);
    if (!current) {
        current = vv_probe_daz();
        __atomic_store_n(&mask, current, __ATOMIC_RELAXED);
    }
    return (current & 0x40u) != 0;
}

/* False declines before entering run. Once entered, report its
   outcome even if it refused after a store. Preserve accrued flags. */
static __attribute__((noinline)) bool vv_try_flush_subnormal_inputs(
        bool (*run)(void *), void *context, uint64_t *worked) {
    if (!vv_ieee_ambient_lanes()) return false;
    unsigned saved = _mm_getcsr();
    if (saved & 0x40u) {
        *worked = run(context);
        return true;
    }
    if (!vv_supports_daz()) return false;
    unsigned selected = saved | 0x40u;
    /* The opaque callee depends on selection, including under LTO. */
    __asm__ volatile("ldmxcsr %1" : "+r"(run) : "m"(selected) : "memory");
    bool result = run(context);
    _mm_setcsr((saved & ~0x3fu) | (_mm_getcsr() & 0x3fu));
    *worked = result;
    return true;
}
#else
static inline bool vv_try_flush_subnormal_inputs(bool (*run)(void *), void *context, uint64_t *worked) {
    (void)run; (void)context; (void)worked;
    return false;
}
#endif

#endif
