/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWS_RGB_ALIAS_AARCH64_H
#define VIVE_SWS_RGB_ALIAS_AARCH64_H
#if ARCH_AARCH64
#include "libavutil/aarch64/cpu.h"
#endif

/* Mirror the assignments installed by rgb2rgb_init_aarch64. */
static inline unsigned vive_rgb_aarch64_profile(unsigned input, unsigned output,
                                              unsigned reverse, unsigned permutation, int flags)
{
#if ARCH_AARCH64
    if (have_neon(flags)) {
        if (permutation < 256)
            return 2 + 4 * HAVE_BIGENDIAN;
        if (reverse && ((input == 24 && (output == 24 || output == 32)) ||
                        (input == 32 && output == 24)))
            return 1 + 4 * HAVE_BIGENDIAN;
    }
#endif
    return 0;
}

static inline unsigned vive_rgb_aarch64_lanes(unsigned profile)
{
    unsigned family = profile & 3;
    return family == 1 ? 16 : family == 2 ? 4 : 0;
}
#endif
