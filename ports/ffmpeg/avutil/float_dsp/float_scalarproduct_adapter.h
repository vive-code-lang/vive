/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#include "libavutil/avconfig.h"
#include "libavutil/intfloat.h"
#include "vive_float_dsp.h"

float ff_scalarproduct_float_c(const float *a, const float *b, int len)
{
    size_t n = len > 0 ? len : 0;
    size_t bytes = n * sizeof(*a);
    uint64_t bits;
    av_assert0(vive_dsp_dot_bits((const uint8_t *)a, bytes, (const uint8_t *)b,
                                bytes, n, AV_HAVE_BIGENDIAN, 0, sizeof(*a), &bits));
    return av_int2float(bits);
}
