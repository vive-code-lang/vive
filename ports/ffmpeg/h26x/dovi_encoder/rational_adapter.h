/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_DOVI_ENCODER_RATIONAL_ADAPTER_H
#define VIVE_DOVI_ENCODER_RATIONAL_ADAPTER_H
#include "vive_dovi_encoder.h"
static inline int dve_q2den(AVRational q, int den)
{
    uint64_t value;
    vive_dovi_encode_q2den((uint64_t)(int64_t)q.num, (uint64_t)(int64_t)q.den, den, &value);
    return (int32_t)value;
}
#endif
