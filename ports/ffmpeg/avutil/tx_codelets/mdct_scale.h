/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_MDCT_SCALE_H
#define VIVE_FFMPEG_MDCT_SCALE_H
#include <stdbool.h>
#include <stdint.h>
#include "libavutil/avassert.h"
#include "libavutil/intfloat.h"

bool VIVE_TX_ROOT(vive_tx_fft_mdct_naive_init)(uint64_t, uint64_t *, uint64_t *);

static inline void vive_tx_mdct_scale(AVTXContext *s, const void *scale)
{
    uint64_t wide, narrow;
#if defined(TX_DOUBLE)
    uint64_t gain = av_double2int(*(const SCALE_TYPE *)scale);
#else
    uint64_t gain = av_float2int(*(const SCALE_TYPE *)scale);
#endif
    av_assert0(VIVE_TX_ROOT(vive_tx_fft_mdct_naive_init)(gain, &wide, &narrow));
    s->scale_d = av_int2double(wide);
    s->scale_f = av_int2float((uint32_t)narrow);
}

#endif
