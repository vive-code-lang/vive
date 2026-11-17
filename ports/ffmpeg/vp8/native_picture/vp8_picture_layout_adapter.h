/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vp8_native_picture_vive.h"

static int vive_vp8_reset_dimensions(const VP8Context *s, int width, int height)
{
    uint64_t reset;
    av_assert0(vive_vp8_native_dimension_reset(width, height, s->avctx->width, s->avctx->height,
                                              s->mb_width, s->mb_height, !!s->macroblocks_base, &reset));
    return reset;
}

static void vive_vp8_buffer_layout(VP8Context *s, size_t *blocks, size_t *modes, size_t *borders)
{
    const AVCodecContext *avctx = s->avctx;
    uint64_t cols, rows, full, count, top, edge;
    av_assert0(vive_vp8_native_picture_layout(avctx->coded_width, avctx->coded_height,
                avctx->active_thread_type == FF_THREAD_SLICE, avctx->thread_count,
                &cols, &rows, &full, &count, &top, &edge));
    s->mb_width = cols;
    s->mb_height = rows;
    s->mb_layout = full;
    *blocks = count;
    *modes = top;
    *borders = edge;
}
