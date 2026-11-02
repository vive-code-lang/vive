/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_PRORES_ALPHA_FRAME_H
#define VIVE_PRORES_ALPHA_FRAME_H
#include <prores_alpha.h>
#define VIVE_PLANE_ROWS vive_prores_alpha_rows
#include <vive_filter_view.h>

static bool prores_alpha_separate(const VivePlaneView *left, uintptr_t right, size_t width,
                                  size_t rows, size_t pitch)
{
    size_t stride = FFABS((int64_t)left->stride);
    uintptr_t end = left->low + (left->rows - 1) * stride + left->width;
    uint64_t relation;
    if (end <= right || right + (rows - 1) * pitch + width <= left->low)
        return true;
    return vive_prores_alpha_relation(left->low, left->width, left->rows, stride,
                                      right, width, rows, pitch, &relation) && relation != 2;
}

static int prores_alpha_slice(AVCodecContext *avctx, const AVPacket *packet,
                              const SliceContext *slice, const uint8_t *data, int size)
{
    const ProresContext *ctx = avctx->priv_data;
    const AVFrame *frame = ctx->frame;
    uint16_t scratch[8 * 256];
    uint64_t used;
    VivePlaneView alpha, color;
    uintptr_t source = (uintptr_t)packet->data;
    uintptr_t at = (uintptr_t)data;
    if (size <= 0 || at < source || at - source > (size_t)packet->size ||
        (size_t)size > (size_t)packet->size - (at - source) || !frame->buf[0] ||
        !ff_vive_project_plane(&alpha, frame, 3, (size_t)frame->width * 2,
                               frame->height, VIVE_PLANE_WRITE) ||
        !prores_alpha_separate(&alpha, source, packet->size, 1, 0))
        return AVERROR_INVALIDDATA;

    /* The three color planes are live during slice-threaded reconstruction. A
     * common allocation permits disjoint rows, including interleaved padding. */
    for (int plane = 0; plane < 3; plane++) {
        int width = av_image_get_linesize(frame->format, frame->width, plane);
        if (width < 0 || !ff_vive_project_plane(&color, frame, plane, width, frame->height, VIVE_PLANE_READ) ||
            !prores_alpha_separate(&alpha, color.low, color.width, color.rows,
                                   FFABS((int64_t)color.stride)))
            return AVERROR_INVALIDDATA;
    }

    size_t span = alpha.width + (alpha.rows - 1) * FFABS((int64_t)alpha.stride);
    uint64_t count;
    if (!vive_prores_alpha_needed(frame->width, frame->height, slice->mb_x, slice->mb_y, slice->mb_count,
                                  !!ctx->frame_type, ctx->first_field, !!(frame->flags & AV_FRAME_FLAG_TOP_FIELD_FIRST), &count) ||
        !vive_prores_alpha_unpack(data, size, (uint8_t *)scratch, sizeof(scratch), count,
                                  ctx->alpha_info == 2 ? 16 : 8, avctx->bits_per_raw_sample,
                                  HAVE_BIGENDIAN, (uint64_t)size * 8, &used) ||
        !vive_prores_alpha_store((const uint8_t *)scratch, count * sizeof(*scratch),
                                 (uint8_t *)alpha.low, span, (uintptr_t)alpha.top - alpha.low,
                                 (int64_t)alpha.stride, frame->width, frame->height,
                                 slice->mb_x, slice->mb_y, slice->mb_count, !!ctx->frame_type,
                                 ctx->first_field, !!(frame->flags & AV_FRAME_FLAG_TOP_FIELD_FIRST)))
        return AVERROR_INVALIDDATA;
    return 0;
}
#endif
