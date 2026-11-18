/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <fenv.h>
#include <stdint.h>
#if defined(__x86_64__)
#include <xmmintrin.h>
#endif

static void mpa_test_controls(unsigned rounding, unsigned denormals)
{
    static const int modes[] = {FE_TONEAREST, FE_TOWARDZERO, FE_UPWARD, FE_DOWNWARD};
    fesetenv(FE_DFL_ENV);
    fesetround(modes[rounding]);
#if defined(__x86_64__)
    _mm_setcsr((_mm_getcsr() & ~0x8040u) | (denormals&1 ? 0x8000u : 0) |
               (denormals&2 ? 0x0040u : 0));
#elif defined(__aarch64__)
    uint64_t fpcr;
    __asm__ volatile("mrs %0, fpcr" : "=r"(fpcr));
    fpcr &= ~((UINT64_C(3) << 24) | UINT64_C(3));
    fpcr |= ((uint64_t)(denormals & 1) << 24) | ((denormals >> 1) & 1)
          | ((uint64_t)(denormals & 4) << 23) | ((denormals >> 2) & 2);
    __asm__ volatile("msr fpcr, %0\n\tisb" : : "r"(fpcr) : "memory");
#endif
}

static unsigned mpa_test_status(void)
{
#if defined(__x86_64__)
    return _mm_getcsr() & 0x3f;
#elif defined(__aarch64__)
    uint64_t status;
    __asm__ volatile("mrs %0, fpsr" : "=r"(status));
    return status & 0x9f;
#else
    return fetestexcept(FE_ALL_EXCEPT);
#endif
}
static void mpa_test_clear(void)
{
    feclearexcept(FE_ALL_EXCEPT);
#if defined(__x86_64__)
    _mm_setcsr(_mm_getcsr() & ~0x3fu);
#elif defined(__aarch64__)
    uint64_t status;
    __asm__ volatile("mrs %0, fpsr" : "=r"(status));
    status &= ~UINT64_C(0x9f);
    __asm__ volatile("msr fpsr, %0" : : "r"(status) : "memory");
#endif
}
