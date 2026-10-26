/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_QTRLE_ADAPTER_H
#define VIVE_QTRLE_ADAPTER_H
#include "libavutil/imgutils.h"
#include "qtrle_vive.h"

/* The checked view starts at the lowest-addressed visible row. FFmpeg's
 * data[0] instead points to the first display row, even for a bottom-up plane. */
static int vive_qtrle_bitmap(AVFrame *frame, uint8_t **base, size_t *n, uint64_t *pitch)
{
    AVBufferRef *backing = av_frame_get_plane_buffer(frame, 0);
    if (!backing || !frame->data[0] || frame->height < 1 || frame->width < 1)
        return AVERROR(EINVAL);
    int64_t stride = frame->linesize[0];
    *pitch = stride < 0 ? -stride : stride;
    int rowbytes = av_image_get_linesize(frame->format, frame->width, 0);
    if (rowbytes <= 0 || (uint64_t)rowbytes > *pitch)
        return AVERROR(EINVAL);
    uint64_t spread = (uint64_t)(frame->height - 1) * *pitch;
    uint64_t extent = spread + rowbytes;
    uintptr_t first = (uintptr_t)frame->data[0], address = (uintptr_t)backing->data;
    if (first < address)
        return AVERROR(EINVAL);
    uint64_t offset = first - address;
    if (stride < 0) {
        if (offset < spread)
            return AVERROR(EINVAL);
        offset -= spread;
    }
    if (offset > backing->size || extent > backing->size - offset)
        return AVERROR(EINVAL);
    *base = backing->data + offset;
    *n = (size_t)extent;
    return 0;
}

static int vive_qtrle_pass(AVCodecContext *avctx, const AVPacket *pkt, uint8_t *base, size_t n,
                           uint64_t pitch, int flipped, int paint, uint64_t *kind)
{
    if (avctx->bits_per_coded_sample == 24)
        return vive_qtrle_rgb24_pass(pkt->data, pkt->size, base, n, avctx->width, avctx->height,
                                     pitch, flipped, paint, kind);
    return vive_qtrle_depth_pass(pkt->data, pkt->size, base, n, avctx->width, avctx->height,
                                 pitch, flipped, avctx->bits_per_coded_sample, HAVE_BIGENDIAN, paint, kind);
}

static int vive_qtrle_frame(AVCodecContext *avctx, AVFrame *frame, const AVPacket *pkt, int *duplicate)
{
    uint64_t kind, applied, pitch;
    uint8_t *base;
    size_t n;
    if (!vive_qtrle_pass(avctx, pkt, NULL, 0, 0, 0, 0, &kind))
        return AVERROR_INVALIDDATA;
    if (kind < 2 && !frame->data[0])
        return AVERROR_INVALIDDATA;
    if (!kind && (avctx->pix_fmt != AV_PIX_FMT_PAL8 || pkt->size < 8)) {
        *duplicate = 1;
        return 0;
    }
    int ret = ff_reget_buffer(avctx, frame, 0);
    if (ret < 0)
        return ret;
    if (!kind)
        return 0;  /* The caller can now copy a new palette into the writable frame. */
    ret = vive_qtrle_bitmap(frame, &base, &n, &pitch);
    if (ret < 0)
        return ret;
    if (!vive_qtrle_pass(avctx, pkt, base, n, pitch, frame->linesize[0] < 0, 1, &applied) ||
        applied != kind)
        return AVERROR_INVALIDDATA;
    return 0;
}
#endif
