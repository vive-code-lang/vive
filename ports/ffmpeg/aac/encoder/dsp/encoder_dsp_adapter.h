/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "encoder_dsp_abi.h"
#include "libavutil/avassert.h"
#include "libavutil/intfloat.h"

static inline void checked_pow34(float *out, const float *in, int size)
{
    size_t bytes = size * sizeof(float);
    av_assert0(vive_aacd_power((uint8_t *)out, bytes, (const uint8_t *)in, bytes, size, HAVE_BIGENDIAN));
}
static inline void checked_quant_bands(int *out, const float *in, const float *scaled, int size, int is_signed,
                                       int maxval, const float q34, const float rounding)
{
    size_t bytes = size * sizeof(float);
    av_assert0(vive_aacd_quantize((uint8_t *)out, size * sizeof(*out), (const uint8_t *)in, bytes,
                 (const uint8_t *)scaled, bytes, size, is_signed, maxval, av_float2int(q34),
                 av_float2int(rounding), HAVE_BIGENDIAN));
}
static inline void ff_aacenc_dsp_init(AACEncDSPContext *s)
{
    s->abs_pow34 = checked_pow34;
    s->quant_bands = checked_quant_bands;
}
