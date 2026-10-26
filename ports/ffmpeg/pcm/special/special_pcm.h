/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_FFMPEG_SPECIAL_PCM_H
#define VIVE_FFMPEG_SPECIAL_PCM_H

#include "special_vive.h"
#include "libavcodec/avcodec.h"
#include "libavutil/samplefmt.h"
#ifdef VIVE_SPECIAL_PCM_TESTS
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#endif

typedef struct ViveSpecialPCM {
    ViveSpecialMap *decode;
    ViveSpecialMap *encode;
    ViveScaleMap *scale;
    int group_samples;
} ViveSpecialPCM;

#if HAVE_BIGENDIAN
#define VIVE_PCM_NATIVE(name) vive_##name##_b
#else
#define VIVE_PCM_NATIVE(name) vive_##name##_l
#endif

static const ViveSpecialPCM *vive_special_pcm(enum AVCodecID id)
{
    static const ViveSpecialPCM daud = { VIVE_PCM_NATIVE(daud_decode), VIVE_PCM_NATIVE(daud_encode), NULL, 1 };
    static const ViveSpecialPCM vidc = { VIVE_PCM_NATIVE(vidc_decode), VIVE_PCM_NATIVE(vidc_encode), NULL, 1 };
    static const ViveSpecialPCM sga = { vive_sga_decode_u8, NULL, NULL, 1 };
    static const ViveSpecialPCM lxf = { VIVE_PCM_NATIVE(lxf_decode), NULL, NULL, 2 };
    static const ViveSpecialPCM scaled = { NULL, NULL, VIVE_PCM_NATIVE(scale_float), 1 };
    switch (id) {
    case AV_CODEC_ID_PCM_S24DAUD: return &daud;
    case AV_CODEC_ID_PCM_VIDC: return &vidc;
    case AV_CODEC_ID_PCM_SGA: return &sga;
    case AV_CODEC_ID_PCM_LXF: return &lxf;
    case AV_CODEC_ID_PCM_F16LE:
    case AV_CODEC_ID_PCM_F24LE: return &scaled;
    default: return NULL;
    }
}
#undef VIVE_PCM_NATIVE

static int vive_special_transfer(const AVCodecContext *avctx, const ViveSpecialPCM *codec,
                                 const AVFrame *frame, AVPacket *pkt, int block_size,
                                 int packet_bytes, bool encode)
{
    int channels = frame->ch_layout.nb_channels;
    int planes = av_sample_fmt_is_planar(frame->format) ? channels : 1;
    size_t samples = (size_t)frame->nb_samples * (channels / planes);
    size_t wire = samples / codec->group_samples * block_size;
    size_t native = samples * av_get_bytes_per_sample(frame->format);
    if (wire * planes != (size_t)packet_bytes || packet_bytes > pkt->size)
        return AVERROR_INVALIDDATA;
    for (int p = 0; p < planes; ++p) {
        uint8_t *pcm = frame->extended_data[p], *wire_data = pkt->data + p * wire;
        AVBufferRef *buf = av_frame_get_plane_buffer(frame, p);
        uintptr_t at = (uintptr_t)pcm;
        if (!buf || at < (uintptr_t)buf->data || at - (uintptr_t)buf->data > buf->size ||
            native > buf->size - (at - (uintptr_t)buf->data))
            return AVERROR_INVALIDDATA;
        size_t target = encode ? wire : native;
        size_t capacity = target;
#ifdef VIVE_SPECIAL_PCM_TESTS
        const char *direction = encode ? "encode" : "decode";
        const char *shorten = getenv("VIVE_PCM_SHORT");
        if (getenv("VIVE_PCM_TRACE"))
            fprintf(stderr, "VIVE_PCM %s %d %d %zu\n", direction, p, planes, target);
        if (shorten && !strcmp(shorten, direction) && p == planes - 1 && capacity)
            --capacity;
#endif
        uint64_t written;
        bool ok;
        if (codec->scale)
            ok = codec->scale(wire_data, wire, pcm, capacity, avctx->bits_per_coded_sample - 1, &written);
        else if (encode)
            ok = codec->encode(pcm, native, wire_data, capacity, &written);
        else
            ok = codec->decode(wire_data, wire, pcm, capacity, &written);
        if (!ok || written != target)
            return AVERROR_EXTERNAL;
    }
    return 0;
}

#endif
