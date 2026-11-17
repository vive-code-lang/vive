/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWS_RGB_ALIAS_RISCV_H
#define VIVE_SWS_RGB_ALIAS_RISCV_H
/* Match the assignment in rgb2rgb_init_riscv, including the independent
 * RV64 Zbb shuffle. A profile of zero leaves the original scalar schedule. */
static inline unsigned vive_rgb_riscv_profile(unsigned permutation, int flags)
{
#if ARCH_RISCV && HAVE_RV
#if __riscv_xlen == 64
    if (permutation == 0x1b && (flags & AV_CPU_FLAG_RVB_BASIC))
        return 1;
#endif
#if HAVE_RVV && __riscv_xlen == 64
    if ((flags & AV_CPU_FLAG_RVV_I32) && (flags & AV_CPU_FLAG_RVB) &&
        (permutation == 0x6c || permutation == 0xc6 ||
         permutation == 0x39 || permutation == 0x93))
        return 2;
#endif
#endif
    return 0;
}
/* The raw C rows autovectorize when the translation unit targets V. */
static inline unsigned vive_rgb_riscv_narrow_profile(unsigned input, unsigned output)
{
#if ARCH_RISCV && defined(__riscv_vector) && __riscv_xlen == 64
    return input == 32 && (output == 15 || output == 16) ? 3 : 0;
#else
    return 0;
#endif
}
#endif
