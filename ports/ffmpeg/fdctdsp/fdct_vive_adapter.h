/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_FDCT_ADAPTER_H
#define VIVE_FFMPEG_FDCT_ADAPTER_H
#include "libavutil/avassert.h"
#include "libavutil/cpu.h"
#include "libavcodec/faandct.h"
#include "fdct_vive.h"

/* MPEG and ASV select their quantization matrices by comparing these
 * function addresses. Keep the original entry points in the dispatch table. */
#define FDCT_INTEGER(name, high, fast, field)                          \
    void name(int16_t *block)                                          \
    {                                                                  \
        av_assert0(vive_fdct_integer((uint8_t *)block, 128, high, fast, \
                                     field, HAVE_BIGENDIAN));          \
    }
FDCT_INTEGER(ff_jpeg_fdct_islow_8,  0, 0, 0)
FDCT_INTEGER(ff_fdct248_islow_8,    0, 0, 1)
FDCT_INTEGER(ff_jpeg_fdct_islow_10, 1, 0, 0)
FDCT_INTEGER(ff_fdct248_islow_10,   1, 0, 1)
FDCT_INTEGER(ff_fdct_ifast,         0, 1, 0)
FDCT_INTEGER(ff_fdct_ifast248,      0, 1, 1)
#undef FDCT_INTEGER

typedef struct ViveFDCTPlatform {
    int option;
    int available;
    void (*square)(int16_t *);
} ViveFDCTPlatform;

#if ARCH_AARCH64
#include "libavcodec/aarch64/fdct.h"
#include "libavutil/aarch64/cpu.h"
#if HAVE_NEON
void ff_fdct_neon(int16_t *block)
{
    av_assert0(vive_fdct_neon((uint8_t *)block, 128, HAVE_BIGENDIAN));
}
#endif
static ViveFDCTPlatform fdct_platform(void)
{
#if HAVE_NEON
    return (ViveFDCTPlatform){ FF_DCT_NEON, !!have_neon(av_get_cpu_flags()), ff_fdct_neon };
#else
    return (ViveFDCTPlatform){ 0 };
#endif
}
#define FDCT_ARCH_INIT ff_fdctdsp_init_aarch64
#elif ARCH_X86
#include "libavcodec/x86/fdct.h"
#include "libavutil/x86/cpu.h"
#if HAVE_SSE2_INLINE
void ff_fdct_sse2(int16_t *block)
{
    av_assert0(vive_fdct_sse2((uint8_t *)block, 128, HAVE_BIGENDIAN));
}
#endif
static ViveFDCTPlatform fdct_platform(void)
{
#if HAVE_SSE2_INLINE
    return (ViveFDCTPlatform){ FF_DCT_MMX, !!INLINE_SSE2(av_get_cpu_flags()), ff_fdct_sse2 };
#else
    return (ViveFDCTPlatform){ 0 };
#endif
}
#define FDCT_ARCH_INIT ff_fdctdsp_init_x86
#elif ARCH_PPC
#include "libavcodec/ppc/fdct.h"
#if HAVE_ALTIVEC
#include "altivec_call.h"
void ff_fdct_altivec(int16_t *block)
{
    av_assert0(fdct_altivec_checked(block, HAVE_BIGENDIAN));
}
#endif
static ViveFDCTPlatform fdct_platform(void)
{
#if HAVE_ALTIVEC
    return (ViveFDCTPlatform){ FF_DCT_ALTIVEC, !!(av_get_cpu_flags() & AV_CPU_FLAG_ALTIVEC),
                               ff_fdct_altivec };
#else
    return (ViveFDCTPlatform){ 0 };
#endif
}
#define FDCT_ARCH_INIT ff_fdctdsp_init_ppc
#else
static ViveFDCTPlatform fdct_platform(void) { return (ViveFDCTPlatform){ 0 }; }
#endif

static uint64_t fdct_choose(unsigned depth, const AVCodecContext *avctx,
                            ViveFDCTPlatform cpu, uint64_t *accelerated)
{
    uint64_t family;
    av_assert0(vive_fdct_selection(depth, avctx->dct_algo, FF_DCT_FASTINT, FF_DCT_FAAN,
                                   CONFIG_FAANDCT, cpu.option, cpu.available, &family, accelerated));
    return family;
}
av_cold void ff_fdctdsp_init(FDCTDSPContext *c, AVCodecContext *avctx)
{
    static const FDCTDSPContext families[] = {
        { ff_jpeg_fdct_islow_8,  ff_fdct248_islow_8 },
        { ff_jpeg_fdct_islow_10, ff_fdct248_islow_10 },
        { ff_fdct_ifast,         ff_fdct_ifast248 },
#if CONFIG_FAANDCT
        { ff_faandct,            ff_faandct248 },
#endif
    };
    ViveFDCTPlatform cpu = fdct_platform();
    uint64_t accelerated;
    *c = families[fdct_choose(avctx->bits_per_raw_sample, avctx, cpu, &accelerated)];
    if (accelerated)
        c->fdct = cpu.square;
}

#ifdef FDCT_ARCH_INIT
av_cold void FDCT_ARCH_INIT(FDCTDSPContext *c, AVCodecContext *avctx, unsigned high_bit_depth)
{
    ViveFDCTPlatform cpu = fdct_platform();
    uint64_t accelerated;
    fdct_choose(high_bit_depth ? 10 : 8, avctx, cpu, &accelerated);
    if (accelerated)
        c->fdct = cpu.square;
}
#undef FDCT_ARCH_INIT
#endif
#endif
