/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include "libavutil/buffer_internal.h"
#ifdef VIVE_AURA2_LOCAL
#include VIVE_AURA2_LOCAL
#else
#include "aura2_vive.h"
#endif

typedef struct Aura2Plane {
    uint64_t width, low, step;
} Aura2Plane;

static av_cold int aura_decode_init(AVCodecContext *avctx)
{
    if (!vive_aura2_width(avctx->width))
        return AVERROR(EINVAL);
    avctx->pix_fmt = AV_PIX_FMT_YUV422P;
    return 0;
}

static size_t aura2_available(const AVPacket *pkt)
{
    uintptr_t offset;
    if (!pkt->data || pkt->size < 0)
        return 0;
    if (!pkt->buf)
        return pkt->size;
    offset = (uintptr_t)pkt->data - (uintptr_t)pkt->buf->data;
    return offset <= pkt->buf->size ? pkt->buf->size - offset : 0;
}

static int aura2_bind_plane(const AVFrame *frame, int index, int height, const AVPacket *pkt,
                            size_t readable, Aura2Plane *plane)
{
    for (int i = 0; i < AV_NUM_DATA_POINTERS + frame->nb_extended_buf; i++) {
        AVBufferRef *ref = i < AV_NUM_DATA_POINTERS ? frame->buf[i] : frame->extended_buf[i - AV_NUM_DATA_POINTERS];
        if (ref && !(ref->buffer->flags & AV_BUFFER_FLAG_READONLY) &&
            vive_aura2_plane(ref->size, (uintptr_t)frame->data[index] - (uintptr_t)ref->data,
                             (int64_t)frame->linesize[index], plane->width, height, (uintptr_t)ref->data,
                             (uintptr_t)pkt->data, readable, &plane->low, &plane->step))
            return 0;
    }
    return AVERROR_INVALIDDATA;
}

static int aura_decode_frame(AVCodecContext *avctx, AVFrame *frame, int *got_frame, AVPacket *pkt)
{
    const size_t available = aura2_available(pkt);
    Aura2Plane planes[3];
    uint64_t expected, chroma;
    size_t readable;
    int ret;

    if (!vive_aura2_layout(avctx->width, avctx->height, pkt->size, available, &expected, &chroma))
        return AVERROR_INVALIDDATA;
    if (!chroma) {
        av_log(avctx, AV_LOG_ERROR, "got a buffer with %d bytes when %"PRIu64" were expected\n",
               pkt->size, expected);
        return AVERROR_INVALIDDATA;
    }
    if ((ret = ff_get_buffer(avctx, frame, 0)) < 0)
        return ret;

    /* Borrowed packets also carry the required decoder padding. A refcounted
     * packet supplies its own limiting extent. Neither span is read here. */
    readable = (size_t)pkt->size + AV_INPUT_BUFFER_PADDING_SIZE;
    if (pkt->buf)
        readable = FFMIN(available, readable);
    planes[0].width = avctx->width;
    planes[1].width = planes[2].width = chroma;
    for (int i = 0; i < 3; i++) {
        if ((ret = aura2_bind_plane(frame, i, avctx->height, pkt, readable, &planes[i])) < 0)
            return ret;
        for (int j = 0; j < i; j++)
            if (!vive_aura2_disjoint(planes[i].low, planes[i].width, planes[i].step,
                                     planes[j].low, planes[j].width, planes[j].step, avctx->height))
                return AVERROR_INVALIDDATA;
    }
    for (int y = 0; y < avctx->height; y++) {
        uint8_t *row[3];
        for (int i = 0; i < 3; i++)
            row[i] = frame->data[i] + (ptrdiff_t)y * frame->linesize[i];
        if (!vive_aura2_row(pkt->data, pkt->size, row[0], planes[0].width, row[1], planes[1].width,
                            row[2], planes[2].width, avctx->width, avctx->height, y))
            return AVERROR_INVALIDDATA;
    }
    *got_frame = 1;
    return pkt->size;
}
