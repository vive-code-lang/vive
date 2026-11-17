/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MPA_HEADER_FIELDS_H
#define VIVE_MPA_HEADER_FIELDS_H

#include <limits.h>
#include "libavutil/avassert.h"
#include "libavutil/error.h"
#include "libavutil/intreadwrite.h"
#include "libavcodec/mpegaudiodecheader.h"
#include "vive_mpaudio.h"
#include "vive_mpa_header_observer.h"

typedef struct ViveMpaFields {
    uint8_t layer[4], rate[4], bitrate[4], samples[4], channels[4], rate_index[4];
    uint8_t lsf[4], mode[4], mode_ext[4], crc[4], version[4], padding[4];
} ViveMpaFields;

static inline void vive_mpa_trace_fields(const ViveMpaFields *info)
{
#ifdef DEBUG
    av_assert0(vive_mpa_trace_header(VIVE_MPA_HEADER_OBSERVER, (uint8_t *)info, sizeof(*info)));
#endif
}

static inline int vive_mpa_assign_header(MPADecodeHeader *s, const ViveMpaFields *info, uint64_t size)
{
    if (size && (size < 4 || size > INT_MAX))
        return AVERROR_EXTERNAL;
    s->layer            = AV_RL32(info->layer);
    s->sample_rate      = AV_RL32(info->rate);
    s->nb_channels      = AV_RL32(info->channels);
    s->sample_rate_index = AV_RL32(info->rate_index);
    s->lsf              = AV_RL32(info->lsf);
    s->mode             = AV_RL32(info->mode);
    s->mode_ext         = AV_RL32(info->mode_ext);
    s->error_protection = AV_RL32(info->crc);
    if (!size)
        return 1;
    s->frame_size = size;
    s->bit_rate = AV_RL32(info->bitrate);
    vive_mpa_trace_fields(info);
    return 0;
}
#endif
