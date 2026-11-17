/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FF_VIVE_FLOAT_DSP_FEATURES_H
#define FF_VIVE_FLOAT_DSP_FEATURES_H
#include "config.h"
#include "libavutil/cpu.h"

#if ARCH_X86 && HAVE_X86ASM
#include "libavutil/x86/cpu.h"
#elif ARCH_AARCH64
#include "libavutil/aarch64/cpu.h"
#elif ARCH_ARM
#include "libavutil/arm/cpu.h"
#elif ARCH_PPC
#include "libavutil/ppc/cpu.h"
#endif

enum FFViveFloatArithmetic {
    FF_VIVE_FLOAT_PORTABLE, FF_VIVE_FLOAT_SPLIT, FF_VIVE_FLOAT_FUSED, FF_VIVE_FLOAT_X86_C, FF_VIVE_FLOAT_SSE, FF_VIVE_FLOAT_AVX, FF_VIVE_FLOAT_FMA3,
    FF_VIVE_FLOAT_ALTIVEC, FF_VIVE_FLOAT_VSX, FF_VIVE_FLOAT_ARM_NEON, FF_VIVE_FLOAT_POWER_C, FF_VIVE_FLOAT_ARM_VFP, FF_VIVE_FLOAT_ARM64_C,
    FF_VIVE_FLOAT_ARM_C = 15, FF_VIVE_FLOAT_SHORT_VFP = 17,
};
#if ARCH_X86_64
#define FF_VIVE_FLOAT_NATIVE FF_VIVE_FLOAT_X86_C
#elif ARCH_PPC
#define FF_VIVE_FLOAT_NATIVE FF_VIVE_FLOAT_POWER_C
#elif ARCH_AARCH64
#define FF_VIVE_FLOAT_NATIVE FF_VIVE_FLOAT_ARM64_C
#elif ARCH_ARM && defined(__ARM_FP)
#define FF_VIVE_FLOAT_NATIVE FF_VIVE_FLOAT_ARM_C
#else
#define FF_VIVE_FLOAT_NATIVE FF_VIVE_FLOAT_PORTABLE
#endif
static inline unsigned ff_vive_float_dsp_features(int flags)
{
#if ARCH_AARCH64
    return !!have_neon(flags);
#elif ARCH_X86 && HAVE_X86ASM
    return (!!EXTERNAL_SSE(flags) << 1) | (!!EXTERNAL_SSE2(flags) << 2) |
           (!!EXTERNAL_AVX_FAST(flags) << 3) | (!!EXTERNAL_AVX2_FAST(flags) << 4) |
           (!!EXTERNAL_FMA3_FAST(flags) << 5);
#elif ARCH_RISCV && HAVE_RVV
    if (flags & AV_CPU_FLAG_RVB)
        return (!!(flags & AV_CPU_FLAG_RVV_F32) << 6) | (!!(flags & AV_CPU_FLAG_RVV_F64) << 7);
#elif ARCH_ARM
    return (!!have_vfp(flags) << 8) | (!!have_neon(flags) << 9) | (!!have_vfp_vm(flags) << 13);
#elif ARCH_PPC
    return (!!PPC_ALTIVEC(flags) << 11) | (!!PPC_VSX(flags) << 12);
#elif ARCH_MIPS && HAVE_INLINE_ASM && HAVE_MIPSFPU && !HAVE_MIPS32R6 && !HAVE_MIPS64R6
    return 1U << 10;
#endif
    return 0;
}

#endif
