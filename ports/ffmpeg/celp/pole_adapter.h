/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_CELP_POLE_ADAPTER_H
#define VIVE_CELP_POLE_ADAPTER_H
#include "arithmetic.h"
#include <overlap_view.h>
#include "pole_api.h"

void ff_celp_lp_synthesis_filterf(float *out, const float *coefficients,
                                  const float *input, int count, int order)
{
    size_t samples = FFMAX(count, 0);
    uint8_t *history = (uint8_t *)(out - order);
    size_t bytes = ((size_t)order + samples) * sizeof(*out);
    FFViveOverlapView signal = ff_vive_overlap_view((const uint8_t *)input,
                                      samples * sizeof(*input), history, bytes);
    FFViveOverlapView taps = ff_vive_overlap_view((const uint8_t *)coefficients,
                                      order * sizeof(*coefficients), history, bytes);
    vive_celp_all_pole(signal.prefix, signal.before, signal.suffix, signal.after,
                       taps.prefix, taps.before, taps.suffix, taps.after, history, bytes,
                       signal.middle, signal.shared, taps.middle, taps.shared, samples, order,
                       HAVE_BIGENDIAN, VIVE_CELP_BLOCK_SCHEDULE, VIVE_CELP_TAIL_GROUP,
                       VIVE_CELP_NEGATIVE_TAIL_PRODUCT);
}
#endif
