/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_QTRLE_ENCODE_ADAPTER_H
#define VIVE_QTRLE_ENCODE_ADAPTER_H
#include "qtrle_encode_vive.h"

typedef struct QtrePlane {
    const uint8_t *base;
    size_t length;
    uint64_t pitch, flipped;
} QtrePlane;

/* FFmpeg points data[0] at the first display row. A checked view spans from
 * the lowest-addressed row to the last visible byte in the allocation. */
static int qtre_plane(const AVFrame *f, QtrePlane *v)
{
    AVBufferRef *buffer = av_frame_get_plane_buffer(f, 0);
    int row = av_image_get_linesize(f->format, f->width, 0);
    int64_t stride = f->linesize[0];
    if (!buffer || row <= 0 || f->height <= 0)
        return AVERROR(EINVAL);
    v->flipped = stride < 0;
    v->pitch = v->flipped ? -stride : stride;
    uint64_t spread = (uint64_t)(f->height - 1) * v->pitch;
    uintptr_t first = (uintptr_t)f->data[0], low = (uintptr_t)buffer->data;
    if ((uint64_t)row > v->pitch || first < low)
        return AVERROR(EINVAL);
    uint64_t offset = first - low;
    if (v->flipped) {
        if (offset < spread)
            return AVERROR(EINVAL);
        offset -= spread;
    }
    if (offset > buffer->size || spread + row > buffer->size - offset)
        return AVERROR(EINVAL);
    v->base = buffer->data + offset;
    v->length = spread + row;
    return 0;
}

static int vive_qtre_packet(AVCodecContext *ctx, AVPacket *pkt, const AVFrame *pict,
                            const AVFrame *previous, uint8_t *work, size_t work_size, uint64_t *key)
{
    QtrePlane src, prev = {0};
    uint64_t size;
    int ret = qtre_plane(pict, &src);
    if (ret < 0)
        return ret;
    if (previous->data[0] && (ret = qtre_plane(previous, &prev)) < 0)
        return ret;
    int64_t gop = ctx->gop_size;
    if (!vive_qtrle_encode(src.base, src.length, prev.base, prev.length, work, work_size,
                           pkt->data, pkt->size, ctx->width, ctx->height, src.pitch, src.flipped,
                           prev.pitch, prev.flipped, ctx->bits_per_coded_sample, ctx->frame_num,
                           gop < 0 ? -gop : gop, &size, key))
        return AVERROR_INVALIDDATA;
    pkt->size = (int)size;
    return 0;
}
#endif
