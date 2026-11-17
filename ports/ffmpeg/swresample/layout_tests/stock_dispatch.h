/* SPDX-License-Identifier: LGPL-2.1-or-later
 * Test-only comparison with the installed stock callback.
 * Select the calculation order of this context's installed DSP function.
 */
#ifndef VIVE_SWR_STOCK_DISPATCH_H
#define VIVE_SWR_STOCK_DISPATCH_H

#if ARCH_X86 && HAVE_X86ASM
#define SWR_DECLARE_LAYOUT(type, isa) \
    int ff_resample_common_##type##_##isa(ResampleContext *, void *, const void *, int, int)
SWR_DECLARE_LAYOUT(float, sse);
SWR_DECLARE_LAYOUT(double, sse2);
#if HAVE_AVX_EXTERNAL
SWR_DECLARE_LAYOUT(float, avx);
SWR_DECLARE_LAYOUT(double, avx);
#endif
#if HAVE_FMA3_EXTERNAL
SWR_DECLARE_LAYOUT(float, fma3);
SWR_DECLARE_LAYOUT(double, fma3);
#endif
#if HAVE_FMA4_EXTERNAL
SWR_DECLARE_LAYOUT(float, fma4);
#endif
#undef SWR_DECLARE_LAYOUT
#endif

int swri_vive_float_layout(const ResampleContext *c, int linear);
int swri_vive_float_layout(const ResampleContext *c, int linear)
{
#if ARCH_X86 && HAVE_X86ASM
    if (c->dsp.resample_common == ff_resample_common_float_sse ||
        c->dsp.resample_common == ff_resample_common_double_sse2)
        return 3;
#if HAVE_AVX_EXTERNAL
    if (c->dsp.resample_common == ff_resample_common_float_avx ||
        c->dsp.resample_common == ff_resample_common_double_avx)
        return 4;
#endif
#if HAVE_FMA4_EXTERNAL
    if (c->dsp.resample_common == ff_resample_common_float_fma4)
        return 5;
#endif
#if HAVE_FMA3_EXTERNAL
    if (c->dsp.resample_common == ff_resample_common_float_fma3 ||
        c->dsp.resample_common == ff_resample_common_double_fma3)
        return 6;
#endif
#elif ARCH_AARCH64 || ARCH_ARM
    if (!linear && c->format == AV_SAMPLE_FMT_FLTP &&
        c->dsp.resample_common != resample_common_float)
        return ARCH_AARCH64 ? 2 : 1;
#endif
    return 0;
}
#endif
