/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_IEC61937_NATIVE_H
#define VIVE_IEC61937_NATIVE_H
#include "vive_spdif.h"
#include "libavcodec/adts_header.h"
static const enum AVCodecID spdif_codec_ids[] = {
    AV_CODEC_ID_NONE, AV_CODEC_ID_AC3, AV_CODEC_ID_MP1, AV_CODEC_ID_MP2, AV_CODEC_ID_MP3,
    AV_CODEC_ID_AAC, AV_CODEC_ID_DTS, AV_CODEC_ID_EAC3, AV_CODEC_ID_TRUEHD, AV_CODEC_ID_MLP,
};
static const int spdif_adts_errors[] = {
    0, AAC_PARSE_ERROR_SYNC, AAC_PARSE_ERROR_SAMPLE_RATE, AAC_PARSE_ERROR_FRAME_SIZE,
};
static inline AVFormatContext *iec_format(uint64_t p) { return (AVFormatContext *)(uintptr_t)p; }
static inline AVIOContext *iec_io(uint64_t p) { return (AVIOContext *)(uintptr_t)p; }
static inline AVPacket *iec_packet(uint64_t p) { return (AVPacket *)(uintptr_t)p; }
#endif
