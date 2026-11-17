/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define VIVE_RASTER_ENCODE
#include VIVE_RASTER_FRAME_BODY
#include "raster_encoder_planes.h"
#include "libavcodec/internal.h"
#include "libavutil/imgutils.h"

typedef struct {
    AVCodecContext *ctx;
    AVPacket *pkt;
    const AVFrame *frame;
    int *got;
} RasterEncode;

static inline bool ff_raster_size_error(uint64_t h, uint64_t w, uint64_t rows)
{
    av_log(((RasterEncode *)(uintptr_t)h)->ctx, AV_LOG_ERROR, "Invalid image size %dx%d.\n", (int)w, (int)rows);
    return true;
}

static bool raster_input(RasterEncode *e, const AVPacket *target, size_t bytes)
{
    int row = av_image_get_linesize(e->ctx->pix_fmt, e->ctx->width, 0);
    return row > 0 && ff_vive_bind_encoder_plane(e->frame, 0, row, e->ctx->height, target, bytes, vive_raster_readable) >= 0;
}

static inline bool ff_raster_allocate(uint64_t h, uint64_t bytes, uint64_t *reason)
{
    RasterEncode *e = (void *)(uintptr_t)h;
#ifdef VIVE_RASTER_INTERNAL_BUFFER
    AVCodecInternal *i = e->ctx->internal;
    if (i->byte_buffer) {
        AVPacket reused = {.data=i->byte_buffer};
        if (!raster_input(e, &reused, FFMIN(bytes + AV_INPUT_BUFFER_PADDING_SIZE, i->byte_buffer_size))) {
            *reason = (int64_t)AVERROR_INVALIDDATA;
            return false;
        }
    }
    int ret = ff_alloc_packet(e->ctx, e->pkt, bytes);
#else
    int ret = ff_get_encode_buffer(e->ctx, e->pkt, bytes, 0);
#endif
    if (ret >= 0)
        return true;
    *reason = (int64_t)ret;
    return false;
}

static inline bool ff_raster_write(uint64_t h, uint64_t w, uint64_t rows, uint64_t depth, uint64_t *size)
{
    RasterEncode *e = (void *)(uintptr_t)h;
    const int64_t stride = e->frame->linesize[0];
    const size_t travel = (rows - 1) * FFABS(stride), origin = stride < 0 ? travel : 0;
    const size_t row = av_image_get_linesize(e->ctx->pix_fmt, w, 0);
    return raster_input(e, e->pkt, (size_t)e->pkt->size + AV_INPUT_BUFFER_PADDING_SIZE) &&
           VIVE_RASTER_WORKER(e->frame->data[0] - origin, travel + row, e->pkt->data, e->pkt->size,
                              origin, stride, w, rows, depth, size);
}

static inline bool ff_raster_packet_publish(uint64_t h, uint64_t size)
{
    RasterEncode *e = (void *)(uintptr_t)h;
    av_shrink_packet(e->pkt, size);
    *e->got = 1;
    return true;
}
static inline bool ff_raster_packet_discard(uint64_t h)
{
    av_packet_unref(((RasterEncode *)(uintptr_t)h)->pkt);
    return true;
}

static int VIVE_RASTER_CALLBACK(AVCodecContext *ctx, AVPacket *pkt, const AVFrame *frame, int *got)
{
    RasterEncode e = {ctx,pkt,frame,got};
    int mode = ctx->pix_fmt == AV_PIX_FMT_GRAY8 ? 1 : ctx->pix_fmt == AV_PIX_FMT_BGR24 ? 2 :
               ctx->pix_fmt == AV_PIX_FMT_MONOBLACK ? 3 : 0;
    uint64_t code;
    return VIVE_RASTER_ROOT((uintptr_t)&e, ctx->width, ctx->height, mode, AVERROR_INVALIDDATA,
                            AVERROR(EINVAL), &code) ? (int)(int64_t)code : AVERROR_BUG;
}
