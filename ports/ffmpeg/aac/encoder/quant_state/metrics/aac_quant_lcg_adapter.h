/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg aacenc_utils.h, Copyright (C) 2015 Rostislav Pehlivanov. */
#ifndef VIVE_AAC_QUANT_LCG_ADAPTER_H
#define VIVE_AAC_QUANT_LCG_ADAPTER_H
#include "libavutil/avassert.h"
#include "vive_aac_quant_metrics.h"

static av_always_inline int lcg_random(unsigned previous_val)
{
    uint64_t next;
    av_assert0(vive_aac_qmetric_lcg(previous_val, &next));
    return (int)(uint32_t)next;
}
#endif
