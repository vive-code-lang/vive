/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVCODEC_CELP_ADAPTER_H
#define VIVE_AVCODEC_CELP_ADAPTER_H
#include <vive_celp.h>
#include "arithmetic.h"
#include "fixed_adapter.h"
#include "fir_adapter.h"
#include "pole_adapter.h"

void ff_celp_circ_addf(float *out, const float *input, const float *lagged, int lag, float gain, int count)
{
    av_assert0(vive_celp_circ_addf(out, input, lagged, lag, gain, count, VIVE_CELP_CIRC_SCHEDULE));
}

void ff_celp_lp_zero_synthesis_filterf(float *out, const float *taps, const float *input, int count, int order)
{
    av_assert0(vive_celp_zero_synthesis_filterf(out, taps, input, count, order,
                                    VIVE_CELP_FIR_SPLIT_GROUP | (VIVE_CELP_FIR_EXPRESSION << 8)));
}
#endif
