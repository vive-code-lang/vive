/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "config.h"

/* Match the arithmetic order of the selected FFmpeg window callback. */
static inline int mp3_window_order(int scalar, int stride)
{
    if (HAVE_BIGENDIAN)
        return -1;
    if (scalar) {
        if (!MP3_KNOWN_SCALAR_ORDER)
            return -1;
        if (MP3_SCALAR_CONTRACTION)
            return MP3_NEGATIVE_DOT ? 3 : 6;
        return MP3_NEGATIVE_DOT ? 5 : 0;
    }
#if ARCH_AARCH64
    return 4;
#elif ARCH_X86_64
    return stride == 1 ? 1 : 2;
#else
    return -1;
#endif
}
