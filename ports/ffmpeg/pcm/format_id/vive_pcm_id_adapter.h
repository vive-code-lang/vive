/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_PCM_ID_ADAPTER_H
#define VIVE_PCM_ID_ADAPTER_H
#include "vive_pcm_id.h"

static inline enum AVCodecID ff_vive_format_pcm_id(int bps, int flt, int be, int sflags)
{
    static const enum AVCodecID ids[][2] = {
        { AV_CODEC_ID_NONE, AV_CODEC_ID_NONE },
        { AV_CODEC_ID_PCM_U8, AV_CODEC_ID_PCM_U8 },
        { AV_CODEC_ID_PCM_S8, AV_CODEC_ID_PCM_S8 },
        { AV_CODEC_ID_PCM_U16LE, AV_CODEC_ID_PCM_U16BE },
        { AV_CODEC_ID_PCM_S16LE, AV_CODEC_ID_PCM_S16BE },
        { AV_CODEC_ID_PCM_U24LE, AV_CODEC_ID_PCM_U24BE },
        { AV_CODEC_ID_PCM_S24LE, AV_CODEC_ID_PCM_S24BE },
        { AV_CODEC_ID_PCM_U32LE, AV_CODEC_ID_PCM_U32BE },
        { AV_CODEC_ID_PCM_S32LE, AV_CODEC_ID_PCM_S32BE },
        { AV_CODEC_ID_PCM_S64LE, AV_CODEC_ID_PCM_S64BE },
        { AV_CODEC_ID_PCM_F32LE, AV_CODEC_ID_PCM_F32BE },
        { AV_CODEC_ID_PCM_F64LE, AV_CODEC_ID_PCM_F64BE },
    };
    uint64_t slot;
    if (!vive_format_pcm_slot(bps, flt, be, sflags, &slot))
        return AV_CODEC_ID_NONE;
    return ids[slot >> 1][slot & 1];
}
#endif
