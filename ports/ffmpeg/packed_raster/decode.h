/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define VIVE_RASTER_DECODE
#include VIVE_RASTER_FRAME_BODY
#include "raster_decoder_planes.h"
#include "libavutil/internal.h"

typedef struct {
    AVCodecContext *ctx;
    AVFrame *frame;
    AVPacket *pkt;
    int *got;
    size_t available;
} RasterDecode;

static inline bool ff_raster_format(uint64_t h, uint64_t mode)
{
    static const enum AVPixelFormat formats[] = {
        AV_PIX_FMT_BGR555LE, AV_PIX_FMT_GRAY8, AV_PIX_FMT_BGR24, AV_PIX_FMT_MONOBLACK
    };
    ((RasterDecode *)(uintptr_t)h)->ctx->pix_fmt = formats[mode];
    return true;
}

static bool raster_result(int ret, uint64_t *reason)
{
    if (ret >= 0)
        return true;
    *reason = (int64_t)ret;
    return false;
}

static inline bool ff_raster_dimensions(uint64_t h, uint64_t w, uint64_t rows, uint64_t *reason)
{
    RasterDecode *d = (void *)(uintptr_t)h;
    return raster_result(ff_set_dimensions(d->ctx, (int32_t)w, (int32_t)rows), reason);
}

static inline bool ff_raster_notice(uint64_t h, uint64_t kind, uint64_t a, uint64_t b)
{
    AVCodecContext *ctx = ((RasterDecode *)(uintptr_t)h)->ctx;
    switch (kind) {
    case 1: av_log(ctx, AV_LOG_WARNING, "incomplete packet\n"); break;
    case 2: av_log(ctx, AV_LOG_ERROR, "Ended frame decoding with %d bytes left.\n", (int)a); break;
    case 3: av_log(ctx, AV_LOG_ERROR, "Invalid run length %d.\n", (int)a); break;
    case 4: av_log(ctx, AV_LOG_ERROR, "Picture stopped at %d,%d.\n", (int)a, (int)b); break;
    case 5: avpriv_request_sample(ctx, "Image format not RGB15"); break;
    case 6: avpriv_request_sample(ctx, "offset != 0x2c"); break;
    case 7: av_log(ctx, AV_LOG_ERROR, "Header too small %d.\n", (int)a); break;
    case 8: av_log(ctx, AV_LOG_ERROR, "Invalid pixel format.\n"); break;
    }
    return true;
}

static inline bool ff_raster_acquire(uint64_t h, uint64_t *reason)
{
    RasterDecode *d = (void *)(uintptr_t)h;
    return raster_result(VIVE_RASTER_GET(d->ctx, d->frame, 0), reason);
}

static inline bool ff_raster_render(uint64_t h, uint64_t at, uint64_t width, uint64_t height,
                 uint64_t row, uint64_t option, uint64_t *used, uint64_t *why, uint64_t *a, uint64_t *b)
{
    RasterDecode *d = (void *)(uintptr_t)h;
    const size_t readable = ff_vive_decoder_packet_readable(d->pkt, d->available);
    uint64_t low, pitch;
    if (ff_vive_bind_decoder_plane(d->frame, 0, d->pkt, readable, row, height, vive_raster_writable,
                                   &low, &pitch) < 0)
        return false;
    return VIVE_RASTER_WORKER(d->pkt->data, d->pkt->size, (uint8_t *)(uintptr_t)low,
              (height - 1) * pitch + row, at, (uintptr_t)d->frame->data[0] - low,
              (int64_t)d->frame->linesize[0], width, height, row, option, used, why, a, b);
}

static inline bool ff_raster_publish(uint64_t h, uint64_t is_i)
{
    RasterDecode *d = (void *)(uintptr_t)h;
    if (is_i)
        d->frame->pict_type = AV_PICTURE_TYPE_I;
    *d->got = 1;
    return true;
}

static inline bool ff_raster_discard(uint64_t h)
{
    av_frame_unref(((RasterDecode *)(uintptr_t)h)->frame);
    return true;
}

static int VIVE_RASTER_CALLBACK(AVCodecContext *ctx, AVFrame *frame, int *got, AVPacket *pkt)
{
    RasterDecode d = {ctx, frame, pkt, got, ff_vive_packet_available(pkt)};
    uint64_t code;
    if ((size_t)pkt->size > d.available)
        return AVERROR_INVALIDDATA;
    return VIVE_RASTER_ROOT((uintptr_t)&d, pkt->data, pkt->size, AVERROR_INVALIDDATA, AVERROR_PATCHWELCOME,
                            &code) ? (int)(int64_t)code : AVERROR_BUG;
}
