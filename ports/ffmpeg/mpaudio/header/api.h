/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg's MPEG audio header ABI. The checked fields use little-endian words. */
#include "vive_mpa_header_fields.h"

int avpriv_mpegaudio_decode_header(MPADecodeHeader *s, uint32_t header)
{
    ViveMpaFields info;
    uint64_t size;
    if (!vive_mpa_header_fields(header, (uint8_t *)&info, sizeof(info), &size))
        return -1;

    return vive_mpa_assign_header(s, &info, size);
}

int ff_mpa_decode_header(uint32_t header, int *rate, int *channels, int *samples,
                         int *bitrate, enum AVCodecID *codec)
{
    static const enum AVCodecID types[] = {AV_CODEC_ID_NONE, AV_CODEC_ID_MP1,
                                           AV_CODEC_ID_MP2, AV_CODEC_ID_MP3};
    ViveMpaFields info;
    uint64_t size;
    if (!vive_mpa_header_fields(header, (uint8_t *)&info, sizeof(info), &size) || !size)
        return -1;
    vive_mpa_trace_fields(&info);
    unsigned layer = AV_RL32(info.layer);
    if (layer != 3 || *codec != AV_CODEC_ID_MP3ADU)
        *codec = types[layer];
    *rate = AV_RL32(info.rate);
    *bitrate = AV_RL32(info.bitrate);
    *samples = AV_RL32(info.samples);
    *channels = AV_RL32(info.channels);
    return size;
}
