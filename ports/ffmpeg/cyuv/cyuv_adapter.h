/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include "libavutil/buffer_internal.h"
#ifdef VIVE_CYUV_LOCAL
#include VIVE_CYUV_LOCAL
#else
#include "cyuv_vive.h"
#endif

typedef struct CYUVPlane {
    uint64_t width, low, step;
    uint8_t *first;
    int pitch;
} CYUVPlane;

static int cyuv_decode_init(AVCodecContext *avctx)
{
    return vive_cyuv_width(avctx->width) ? 0 : AVERROR_INVALIDDATA;
}

static size_t cyuv_packet_available(const AVPacket *packet)
{
    uintptr_t offset;
    if (!packet->data || packet->size < 0)
        return 0;
    if (!packet->buf)
        return packet->size;
    offset = (uintptr_t)packet->data - (uintptr_t)packet->buf->data;
    return offset <= packet->buf->size ? packet->buf->size - offset : 0;
}

static int cyuv_bind_plane(AVFrame *frame, const AVPacket *packet, int index, int rows,
                           size_t packet_span, CYUVPlane *plane)
{
    plane->first = frame->data[index];
    plane->pitch = frame->linesize[index];
    /* A provider can keep multiple overlapping refs. Select one that owns
     * every active row, even when the first matching ref only owns a prefix. */
    for (int i = 0; i < AV_NUM_DATA_POINTERS + frame->nb_extended_buf; i++) {
        AVBufferRef *ref = i < AV_NUM_DATA_POINTERS ? frame->buf[i] : frame->extended_buf[i - AV_NUM_DATA_POINTERS];
        if (ref && !(ref->buffer->flags & AV_BUFFER_FLAG_READONLY) &&
            vive_cyuv_plane(ref->size, (uintptr_t)plane->first - (uintptr_t)ref->data,
                            (int64_t)plane->pitch, plane->width, rows, (uintptr_t)ref->data,
                            (uintptr_t)packet->data, packet_span, &plane->low, &plane->step))
            return 0;
    }
    return AVERROR_INVALIDDATA;
}

static int cyuv_decode_frame(AVCodecContext *avctx, AVFrame *frame, int *got_frame, AVPacket *packet)
{
    CYUVPlane plane[3] = { 0 };
    uint64_t mode, expected, luma, chroma;
    const size_t available = cyuv_packet_available(packet);
    size_t packet_span;
    int count, ret;
    if (!vive_cyuv_layout(avctx->width, avctx->height, packet->size, available, &mode, &expected, &luma, &chroma))
        return AVERROR_INVALIDDATA;
    if (mode == 2) {
        av_log(avctx, AV_LOG_ERROR, "got a buffer with %d bytes when %"PRIu64" were expected\n", packet->size, expected);
        return AVERROR_INVALIDDATA;
    }
    avctx->pix_fmt = mode ? AV_PIX_FMT_UYVY422 : AV_PIX_FMT_YUV411P;
    if ((ret = ff_get_buffer(avctx, frame, 0)) < 0)
        return ret;
    count = chroma ? 3 : 1;
    plane[0].width = luma;
    plane[1].width = plane[2].width = chroma;
    packet_span = packet->buf ? FFMIN(available, (size_t)packet->size + AV_INPUT_BUFFER_PADDING_SIZE) : available;
    for (int i = 0; i < count; i++) {
        if ((ret = cyuv_bind_plane(frame, packet, i, avctx->height, packet_span, &plane[i])) < 0)
            return ret;
        for (int j = 0; j < i; j++)
            if (!vive_cyuv_disjoint(plane[i].low, plane[i].width, plane[i].step,
                                    plane[j].low, plane[j].width, plane[j].step, avctx->height))
                return AVERROR_INVALIDDATA;
    }
    for (int y = 0; y < avctx->height; y++) {
        uint8_t *rows[3] = { 0 };
        for (int i = 0; i < count; i++)
            rows[i] = plane[i].first + (ptrdiff_t)y * plane[i].pitch;
        if (!vive_cyuv_row(packet->data, packet->size, rows[0], luma,
                           rows[1], chroma, rows[2], chroma, avctx->width, avctx->height, y,
                           mode, avctx->codec_id == AV_CODEC_ID_AURA))
            return AVERROR_INVALIDDATA;
    }
    *got_frame = 1;
    return packet->size;
}
