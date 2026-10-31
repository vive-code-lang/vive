/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_DECODER_PLANES_H
#define VIVE_FFMPEG_DECODER_PLANES_H
#include <stdbool.h>
#include "libavutil/buffer_internal.h"

typedef bool (*FFViveDecoderPlane)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                   uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
typedef bool (*FFViveDecoderDisjoint)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                      uint64_t, uint64_t);

static size_t ff_vive_packet_available(const AVPacket *pkt)
{
    uintptr_t offset;
    if (!pkt->data || pkt->size < 0)
        return 0;
    if (!pkt->buf)
        return pkt->size;
    offset = (uintptr_t)pkt->data - (uintptr_t)pkt->buf->data;
    return offset <= pkt->buf->size ? pkt->buf->size - offset : 0;
}

/* Borrowed packets also carry the required decoder padding. An owned packet
 * supplies its own limiting extent. Neither span is read here. */
static size_t ff_vive_decoder_packet_readable(const AVPacket *pkt, size_t available)
{
    const size_t padded = (size_t)pkt->size + AV_INPUT_BUFFER_PADDING_SIZE;
    return pkt->buf ? FFMIN(available, padded) : padded;
}

/* Select a writable reference covering this active plane. The first reference
 * may describe only a prefix of the frame, including with extended buffers. */
static int ff_vive_bind_decoder_plane(const AVFrame *frame, unsigned index, const AVPacket *pkt,
                                      size_t readable, uint64_t width, uint64_t rows,
                                      FFViveDecoderPlane plane, uint64_t *low, uint64_t *step)
{
    const int refs = AV_NUM_DATA_POINTERS + frame->nb_extended_buf;
    for (int j = 0; j < refs; j++) {
        AVBufferRef *ref = j < AV_NUM_DATA_POINTERS ? frame->buf[j] : frame->extended_buf[j - AV_NUM_DATA_POINTERS];
        if (ref && !(ref->buffer->flags & AV_BUFFER_FLAG_READONLY) &&
            plane(ref->size, (uintptr_t)frame->data[index] - (uintptr_t)ref->data,
                  (int64_t)frame->linesize[index], width, rows, (uintptr_t)ref->data,
                  (uintptr_t)pkt->data, readable, low, step))
            return 0;
    }
    return AVERROR_INVALIDDATA;
}

static inline int ff_vive_bind_decoder_planes(const AVFrame *frame, const AVPacket *pkt,
                                       size_t available, const uint64_t widths[3], int rows,
                                       FFViveDecoderPlane plane, FFViveDecoderDisjoint disjoint)
{
    uint64_t low[3], step[3];
    const size_t readable = ff_vive_decoder_packet_readable(pkt, available);
    for (int i = 0; i < 3; i++) {
        int ret = ff_vive_bind_decoder_plane(frame, i, pkt, readable, widths[i], rows, plane, &low[i], &step[i]);
        if (ret < 0)
            return ret;
        for (int k = 0; k < i; k++)
            if (!disjoint(low[i], widths[i], step[i], low[k], widths[k], step[k], rows))
                return AVERROR_INVALIDDATA;
    }
    return 0;
}
#endif
