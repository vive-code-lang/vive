/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVFILTER_VOLUME_ROUNDING_H
#define VIVE_AVFILTER_VOLUME_ROUNDING_H

/* FFmpeg's fixed S32 implementations have different numerical semantics.
 * Record the choice for the Surface sample worker when configuring the gain. */
enum { VVOL_HALF_UP, VVOL_AMBIENT, VVOL_SYMMETRIC };

#if ARCH_X86 && HAVE_X86ASM
#include "libavutil/x86/cpu.h"
#endif

static void vvol_select_rounding(VolumeContext *vol)
{
    vol->s32_rounding = VVOL_HALF_UP;
#if ARCH_X86 && HAVE_X86ASM
    if (av_get_packed_sample_fmt(vol->sample_fmt) == AV_SAMPLE_FMT_S32) {
        int flags = av_get_cpu_flags();
        if (EXTERNAL_SSE2(flags))
            vol->s32_rounding = VVOL_AMBIENT;
        if (EXTERNAL_SSSE3(flags) && (flags & AV_CPU_FLAG_ATOM))
            vol->s32_rounding = VVOL_SYMMETRIC;
        if (EXTERNAL_AVX_FAST(flags))
            vol->s32_rounding = VVOL_AMBIENT;
    }
#endif
}
#endif
