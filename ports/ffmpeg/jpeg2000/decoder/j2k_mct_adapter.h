/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#include "vive_j2k_decoder.h"

#define COLOR_TRANSFORM(name, transform) \
    static void name(void *l, void *cb, void *cr, int n) \
    { \
        if (n <= 0) return; \
        size_t size = (size_t)n * sizeof(uint32_t); \
        av_assert0(vive_j2kd_mct(l, size, cb, size, cr, size, transform, n, HAVE_BIGENDIAN)); \
    }

COLOR_TRANSFORM(ict_float, FF_DWT97)
COLOR_TRANSFORM(rct_int, FF_DWT53)
COLOR_TRANSFORM(ict_int, FF_DWT97_INT)
#undef COLOR_TRANSFORM
