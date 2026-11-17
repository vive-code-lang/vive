/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_picture_metadata.h>

static int dv_error_marker_init(AVBSFContext *ctx)
{
    DVErrorMarkerContext *s = ctx->priv_data;
    return vive_dv_marker_init(s->marked_block, sizeof(s->marked_block),
                               s->color_rgba[0], s->color_rgba[1], s->color_rgba[2])
           ? 0 : AVERROR_INVALIDDATA;
}

bool ff_vive_pic_first_match(uint64_t context, uint64_t handle, uint64_t *first)
{
    AVBSFContext *ctx = (AVBSFContext *)(uintptr_t)context;
    AVPacket *p = (AVPacket *)(uintptr_t)handle;
    DVErrorMarkerContext *s = ctx->priv_data;
    return vive_dv_marker_next(p->data, p->size, s->sta, 0, first);
}

bool ff_vive_pic_mark(uint64_t context, uint64_t handle, uint64_t first, uint64_t *count)
{
    AVBSFContext *ctx = (AVBSFContext *)(uintptr_t)context;
    AVPacket *p = (AVPacket *)(uintptr_t)handle;
    DVErrorMarkerContext *s = ctx->priv_data;
    return vive_dv_marker_write(p->data, p->size, s->marked_block, sizeof(s->marked_block),
                                s->sta, first, count);
}

bool ff_vive_pic_report(uint64_t context, uint64_t handle, uint64_t count)
{
    AVBSFContext *ctx = (AVBSFContext *)(uintptr_t)context;
    AVPacket *p = (AVPacket *)(uintptr_t)handle;
    DVErrorMarkerContext *s = ctx->priv_data;
    av_log(ctx, AV_LOG_DEBUG, "%8"PRId64": Replaced %5d blocks by color %X\n",
           p->pts, (int)count, AV_RB32(s->color_rgba));
    return true;
}

static int dv_error_marker_filter(AVBSFContext *ctx, AVPacket *p)
{
    uint64_t error;
    return vive_dv_marker_packet((uintptr_t)ctx, (uintptr_t)p, &error)
           ? -(int)error : AVERROR_INVALIDDATA;
}
