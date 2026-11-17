/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FF_VIVE_AVC_DSP_DISPATCH_H
#define FF_VIVE_AVC_DSP_DISPATCH_H
#include "libavutil/cpu.h"
#if ARCH_X86 && HAVE_X86ASM
#include "libavutil/x86/cpu.h"
void ff_h264_loop_filter_strength_mmxext(int16_t bs[2][4][4], uint8_t nnz[40],
                                         int8_t ref[2][40], int16_t mv[2][40][2],
                                         int bidir, int edges, int step, int mask0, int mask1, int field);
#elif ARCH_ARM
#include "libavutil/arm/cpu.h"
#include "libavcodec/arm/startcode.h"
#elif ARCH_RISCV
#include "libavutil/riscv/cpu.h"
int ff_startcode_find_candidate_rvb(const uint8_t *, int);
int ff_startcode_find_candidate_rvv(const uint8_t *, int);
#elif ARCH_MIPS
#include "libavutil/mips/cpu.h"
#include "libavcodec/mips/h264dsp_mips.h"
#elif ARCH_LOONGARCH
#include "libavutil/loongarch/cpu.h"
#include "libavcodec/loongarch/h264dsp_loongarch.h"
#endif

/* These two H264DSP callbacks have independent implementations. */
static inline void avc_dsp_services(H264DSPContext *c, int chroma)
{
    c->startcode_find_candidate = ff_startcode_find_candidate_c;
    c->loop_filter_strength = NULL;
#if ARCH_X86 && HAVE_X86ASM
    if (chroma <= 1 && EXTERNAL_MMXEXT(av_get_cpu_flags()))
        c->loop_filter_strength = ff_h264_loop_filter_strength_mmxext;
#elif ARCH_ARM && HAVE_ARMV6
    if (have_setend(av_get_cpu_flags())) {
#if CONFIG_LIBVIVE_VIDEO_STARTCODE
        c->startcode_find_candidate = ff_startcode_find_candidate_halfwords;
#else
        c->startcode_find_candidate = ff_startcode_find_candidate_armv6;
#endif
    }
#elif ARCH_RISCV && HAVE_RV
    int flags = av_get_cpu_flags();
    if (flags & AV_CPU_FLAG_RVB_BASIC) {
#if CONFIG_LIBVIVE_VIDEO_STARTCODE
        c->startcode_find_candidate = ff_startcode_find_candidate_aligned;
#else
        c->startcode_find_candidate = ff_startcode_find_candidate_rvb;
#endif
    }
#if HAVE_RVV
    if (flags & AV_CPU_FLAG_RVV_I32) {
#if CONFIG_LIBVIVE_VIDEO_STARTCODE
        c->startcode_find_candidate = ff_startcode_find_candidate_bounded;
#else
        c->startcode_find_candidate = ff_startcode_find_candidate_rvv;
#endif
    }
#endif
#elif ARCH_MIPS
    if (chroma <= 1 && have_msa(av_get_cpu_flags()))
        c->loop_filter_strength = ff_h264_loop_filter_strength_msa;
#elif ARCH_LOONGARCH
    int flags = av_get_cpu_flags();
    if (chroma <= 1 && have_lsx(flags))
        c->loop_filter_strength = ff_h264_loop_filter_strength_lsx;
#if HAVE_LASX
    if (chroma <= 1 && have_lasx(flags))
        c->loop_filter_strength = ff_h264_loop_filter_strength_lasx;
#endif
#endif
}
#endif
