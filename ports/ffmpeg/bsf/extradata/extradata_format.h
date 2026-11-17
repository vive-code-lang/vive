/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_EXTRADATA_FORMAT_H
#define VIVE_EXTRADATA_FORMAT_H
#include "libavcodec/codec_id.h"

static int extra_family(enum AVCodecID codec)
{
    switch (codec) {
    case AV_CODEC_ID_AV1: return 1;
    case AV_CODEC_ID_AVS2:
    case AV_CODEC_ID_AVS3:
    case AV_CODEC_ID_CAVS:
    case AV_CODEC_ID_MPEG4: return 2;
    case AV_CODEC_ID_MPEG1VIDEO:
    case AV_CODEC_ID_MPEG2VIDEO: return 3;
    case AV_CODEC_ID_VC1: return 4;
    case AV_CODEC_ID_H264: return 5;
    case AV_CODEC_ID_HEVC: return 6;
    case AV_CODEC_ID_VVC: return 7;
    case AV_CODEC_ID_LCEVC: return 8;
    default: return 0;
    }
}
#endif
