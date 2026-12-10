/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_IEEE_CONTROL_H
#define VIVE_IEEE_CONTROL_H
/* Host ABI admission and restoration. ISO fenv does not expose the trap masks
   or the subnormal input/output modes that the Core boundary must check. */
/* An admitted synchronous export owns the thread's FP controls. Foreign calls
   can change them. Restore the controls on both exits, before continuing. */
#if defined(__x86_64__)
#include <xmmintrin.h>
typedef struct { unsigned mxcsr; uint16_t cw; } vv_ieee_control;
static inline uint16_t vv_ieee_cw(void) {
    /* Jump past any FWAIT added by strict FP compilation. A foreign
       caller can have an x87 exception pending and unmasked. */
    uint16_t cw;
    __asm__ goto("fnstcw %0\n\tjmp %l[read]" : "=m"(cw) : : : read);
read:
    return cw;
}
static inline vv_ieee_control vv_ieee_save(void) {
    vv_ieee_control c = {_mm_getcsr(), vv_ieee_cw()};
    return c;
}
/* Change only the controls required by admission. Retain accrued flags. */
static inline vv_ieee_control vv_ieee_defaults(vv_ieee_control c) {
    c.mxcsr = (c.mxcsr & ~0xffc0u) | 0x1f80u;
    c.cw = (c.cw & ~0x0c3fu) | 0x003fu;
    return c;
}
static inline bool vv_ieee_admitted(void) {
    vv_ieee_control current = vv_ieee_save(), defaults = vv_ieee_defaults(current);
    return current.mxcsr == defaults.mxcsr && current.cw == defaults.cw;
}
/* Scalar and packed SSE operators share MXCSR rounding and denormal
   modes. An unmasked exception requires the original instruction order. */
static inline bool vv_ieee_ambient_lanes(void) {
    return (_mm_getcsr() & 0x1f80u) == 0x1f80u && (vv_ieee_cw() & 0x003fu) == 0x003fu;
}
/* Restore changed controls while retaining the callback's exception flags. */
static __attribute__((cold)) void vv_ieee_repair(vv_ieee_control c, unsigned now, uint16_t cw) {
    if ((now ^ c.mxcsr) & ~0x3fu)
        _mm_setcsr((c.mxcsr & ~0x3fu) | (now & 0x3fu));
    if (cw == c.cw) return;
    /* FNSTENV masks pending exceptions and preserves their sticky flags.
       A callback can return to unmasked controls. Do not wait after FLDCW. */
    unsigned char environment[28];
    __asm__ goto("fnstenv %0\n\tfldcw %1\n\tjmp %l[done]"
                 : "=&m"(environment) : "m"(c.cw) : "memory" : done);
done:
    return;
}
static inline void vv_ieee_restore(vv_ieee_control c) {
    unsigned now = _mm_getcsr();
    uint16_t cw = vv_ieee_cw();
    if (((now ^ c.mxcsr) & ~0x3fu) | (cw ^ c.cw))
        vv_ieee_repair(c, now, cw);
}
/* A speculative group can raise sticky flags before choosing scalar replay. */
typedef unsigned vv_ieee_status;
static inline vv_ieee_status vv_ieee_status_read(void) { return _mm_getcsr(); }
static inline void vv_ieee_status_restore(vv_ieee_status status) { _mm_setcsr(status); }
#elif defined(__aarch64__)
typedef uint64_t vv_ieee_control;
static inline vv_ieee_control vv_ieee_save(void) {
    uint64_t c;
    __asm__ volatile("mrs %0, fpcr" : "=r"(c));
    return c;
}
static inline vv_ieee_control vv_ieee_defaults(vv_ieee_control c) {
    return c & ~((UINT64_C(1)<<24)|(UINT64_C(3)<<22)|0x9f00u|3u);
}
static inline bool vv_ieee_admitted(void) {
    vv_ieee_control current = vv_ieee_save();
    return current == vv_ieee_defaults(current);
}
static inline void vv_ieee_restore(vv_ieee_control c) {
    if (vv_ieee_save() != c)
        __asm__ volatile("msr fpcr, %0\n\tisb" :: "r"(c) : "memory");
}
typedef uint64_t vv_ieee_status;
static inline vv_ieee_status vv_ieee_status_read(void) {
    uint64_t s;
    __asm__ volatile("mrs %0, fpsr" : "=r"(s) : : "memory");
    return s;
}
static inline void vv_ieee_status_restore(vv_ieee_status s) {
    __asm__ volatile("msr fpsr, %0" : : "r"(s) : "memory");
}
#elif defined(__riscv) && defined(__riscv_flen) && __riscv_flen >= 64
/* RISC-V F/D has gradual underflow and accrued, non-trapping exceptions.
   Its rounding mode and accrued flags are separately addressable CSRs. */
typedef unsigned vv_ieee_control;
static inline vv_ieee_control vv_ieee_save(void) {
    unsigned mode;
    __asm__ volatile("frrm %0" : "=r"(mode));
    return mode;
}
static inline vv_ieee_control vv_ieee_defaults(vv_ieee_control c) { (void)c; return 0; }
static inline bool vv_ieee_admitted(void) { return vv_ieee_save() == 0; }
static inline void vv_ieee_restore(vv_ieee_control mode) {
    __asm__ volatile("fsrm %0" : : "r"(mode) : "memory");
}
typedef unsigned vv_ieee_status;
static inline vv_ieee_status vv_ieee_status_read(void) {
    unsigned flags;
    __asm__ volatile("frflags %0" : "=r"(flags));
    return flags;
}
static inline void vv_ieee_status_restore(vv_ieee_status flags) {
    __asm__ volatile("fsflags %0" : : "r"(flags) : "memory");
}
#else
typedef unsigned vv_ieee_status;
static inline vv_ieee_status vv_ieee_status_read(void) { return 0; }
static inline void vv_ieee_status_restore(vv_ieee_status s) { (void)s; }
typedef unsigned vv_ieee_control;
static inline vv_ieee_control vv_ieee_save(void) { return 0; }
static inline bool vv_ieee_admitted(void) { return false; }
static inline void vv_ieee_restore(vv_ieee_control c) { (void)c; }
#endif

#if !defined(__x86_64__)
static inline bool vv_ieee_ambient_lanes(void) { return vv_ieee_admitted(); }
#endif

#endif
