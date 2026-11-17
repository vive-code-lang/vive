/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_PLANAR_CPU_H
#define VIVE_FFMPEG_PLANAR_CPU_H
#include "config.h"
#include "libavutil/cpu.h"
#include <stdbool.h>
#include <stdint.h>

#define VIVE_DSP_ARM32_NEON_PROFILE (UINT64_C(1) << 32)

static inline bool vive_arm32_neon(void)
{
#if ARCH_ARM && HAVE_NEON
    return (av_get_cpu_flags() & AV_CPU_FLAG_NEON) != 0;
#else
    return false;
#endif
}
#endif
