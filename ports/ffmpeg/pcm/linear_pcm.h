/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_FFMPEG_LINEAR_PCM_H
#define VIVE_FFMPEG_LINEAR_PCM_H

#include "libavcodec/avcodec.h"
#include "libavutil/samplefmt.h"

#include "linear_vive.h"
#ifdef VIVE_LINEAR_PCM_TESTS
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#endif

enum { PCM_LINEAR = 1, PCM_BIG = 2, PCM_BIAS = 4 };
#define PCM_KIND(id, flags) [AV_CODEC_ID_PCM_##id - AV_CODEC_ID_PCM_S16LE] = PCM_LINEAR | (flags)
#define PCM_BOTH(id, flags) PCM_KIND(id##LE, flags), PCM_KIND(id##BE, (flags) | PCM_BIG)

static int vive_pcm_layout(enum AVCodecID id)
{
    static const uint8_t layouts[] = {
        PCM_KIND(S8, PCM_BIAS), PCM_KIND(U8, 0),
        PCM_BOTH(S16, 0), PCM_BOTH(U16, PCM_BIAS),
        PCM_KIND(S24LE, 0),
#if !defined(CONFIG_LIBVIVE_PCM24) || !CONFIG_LIBVIVE_PCM24
        PCM_KIND(S24BE, PCM_BIG),
#endif
        PCM_BOTH(U24, PCM_BIAS), PCM_BOTH(S32, 0), PCM_BOTH(U32, PCM_BIAS),
        PCM_BOTH(S64, 0), PCM_BOTH(F32, 0), PCM_BOTH(F64, 0),
        PCM_KIND(S8_PLANAR, PCM_BIAS), PCM_KIND(S16LE_PLANAR, 0), PCM_KIND(S16BE_PLANAR, PCM_BIG),
        PCM_KIND(S24LE_PLANAR, 0), PCM_KIND(S32LE_PLANAR, 0),
    };
    unsigned key = (unsigned)id - AV_CODEC_ID_PCM_S16LE;
    return key < sizeof(layouts) ? layouts[key] : 0;
}
#undef PCM_KIND
#undef PCM_BOTH

static int vive_pcm_transfer(int layout, const AVFrame *frame, AVPacket *packet,
                             int wire_size, int packet_bytes, bool encode)
{
    static PCMMap *const equal[][4] = {
        [1] = { vive_pcm_u8, vive_pcm_u8, vive_pcm_u8, vive_pcm_u8 },
        [2] = { VIVE_PCM_ORDERS(16) }, [4] = { VIVE_PCM_ORDERS(32) }, [8] = { VIVE_PCM_ORDERS(64) },
    };
    static PCMMap *const expand[] = { VIVE_PCM_ORDERS(unpack24) };
    static PCMMap *const shrink[] = { VIVE_PCM_ORDERS(pack24) };
    int planes = av_sample_fmt_is_planar(frame->format) ? frame->ch_layout.nb_channels : 1;
    size_t samples = (size_t)frame->nb_samples * (frame->ch_layout.nb_channels / planes);
    size_t wire = samples * wire_size, native = samples * av_get_bytes_per_sample(frame->format);
    int big = !!(layout & PCM_BIG);
    int order = encode ? 2 * HAVE_BIGENDIAN + big : 2 * big + HAVE_BIGENDIAN;
    PCMMap *map = wire_size == 3 ? (encode ? shrink[order] : expand[order]) : equal[wire_size][order];
    uint64_t bias = layout & PCM_BIAS ? UINT64_C(1) << (8 * wire_size - 1) : 0;
    if (wire * planes != (size_t)packet_bytes || packet_bytes > packet->size)
        return AVERROR_INVALIDDATA;
    for (int p = 0; p < planes; ++p) {
        uint8_t *pcm = frame->extended_data[p], *wire_data = packet->data + wire * p;
        AVBufferRef *buf = av_frame_get_plane_buffer(frame, p);
        uintptr_t at = (uintptr_t)pcm;
        if (!buf || at < (uintptr_t)buf->data || at - (uintptr_t)buf->data > buf->size ||
            native > buf->size - (at - (uintptr_t)buf->data))
            return AVERROR_INVALIDDATA;
        size_t target_size = encode ? wire : native;
        size_t capacity = target_size;
#ifdef VIVE_LINEAR_PCM_TESTS
        const char *direction = encode ? "encode" : "decode";
        const char *fault = getenv("VIVE_PCM_SHORT");
        if (getenv("VIVE_PCM_TRACE"))
            fprintf(stderr, "VIVE_PCM %s %d %d %zu\n", direction, p, planes, target_size);
        if (fault && !strcmp(fault, direction) && p == planes - 1 && capacity)
            --capacity;
#endif
        uint64_t out;
        if (!map(encode ? pcm : wire_data, encode ? native : wire,
                 encode ? wire_data : pcm, capacity, bias, &out) || out != target_size)
            return AVERROR_EXTERNAL;
    }
    return 0;
}
#undef VIVE_PCM_ORDERS
#endif
