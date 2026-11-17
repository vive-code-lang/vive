/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define VIVE_TGA_DECODE
#include VIVE_TGA_DECODE_BODY
#include "tga_frame.h"

static inline bool ff_tga_notice(uint64_t handle, uint64_t which, uint64_t a, uint64_t b)
{
    TgaFrame *j = (void *)(uintptr_t)handle;
    switch (which) {
    case 0: av_log(j->ctx, AV_LOG_WARNING, "File without colormap has colormap information set.\n"); break;
    case 1: av_log(j->ctx, AV_LOG_ERROR, "Not enough data available for image\n"); break;
    case 2: av_log(j->ctx, AV_LOG_ERROR, "Ran ouf of data before end-of-image\n"); break;
    case 3: av_log(j->ctx, AV_LOG_ERROR, "Packet went out of bounds\n"); break;
    case 4: av_log(j->ctx, AV_LOG_ERROR, "Not enough data to read header\n"); break;
    case 5: av_log(j->ctx, AV_LOG_ERROR, "Bit depth %i is not supported\n", (int)a); break;
    case 6: av_log(j->ctx, AV_LOG_ERROR, "Incorrect palette: %i colors with offset %i\n", (int)a, (int)b); break;
    case 8: av_log(j->ctx, AV_LOG_ERROR, "Palette entry size %i bits is not supported\n", (int)a); break;
    case 9: av_log(j->ctx, AV_LOG_ERROR, "Not enough data to read palette\n"); break;
    }
    return true;
}

static inline bool ff_tga_format(uint64_t handle, uint64_t fmt)
{
    TgaFrame *j = (void *)(uintptr_t)handle;
    static const enum AVPixelFormat formats[] = {
        [8] = AV_PIX_FMT_PAL8, [16] = AV_PIX_FMT_RGB555LE, [24] = AV_PIX_FMT_BGR24,
        [32] = AV_PIX_FMT_BGRA, [40] = AV_PIX_FMT_GRAY8
    };
    j->ctx->pix_fmt = formats[fmt];
    return true;
}

static inline bool ff_tga_dimensions(uint64_t h, uint64_t w, uint64_t rows, uint64_t *err)
{
    TgaFrame *j = (void *)(uintptr_t)h;
    return tga_result(ff_set_dimensions(j->ctx, w, rows), err);
}

static inline bool ff_tga_acquire(uint64_t h, uint64_t *err)
{
    return tga_get((void *)(uintptr_t)h, err);
}

static bool tga_output(TgaFrame *j, unsigned plane, size_t width, int rows, uint64_t *low, uint64_t *step)
{
    return ff_vive_bind_decoder_plane(j->frame, plane, j->pkt,
             ff_vive_decoder_packet_readable(j->pkt, j->available),
             width, rows, vive_tga_writable, low, step) >= 0;
}

static inline bool ff_tga_palette(uint64_t h, uint64_t at, uint64_t first, uint64_t count, uint64_t bits)
{
    TgaFrame *j = (void *)(uintptr_t)h;
    uint64_t pal, step, pixels, pitch, relation;
    return tga_output(j, 0, j->ctx->width, j->ctx->height, &pixels, &pitch) &&
           tga_output(j, 1, AVPALETTE_SIZE, 1, &pal, &step) &&
           vive_tga_rows_relation(pixels, j->ctx->width, j->ctx->height, pitch, pal, AVPALETTE_SIZE, 1, 0,
                                  &relation) && relation < 2 &&
           vive_tga_palette(j->pkt->data, j->pkt->size, j->frame->data[1], AVPALETTE_SIZE,
                            at, first, count, bits, HAVE_BIGENDIAN);
}

static inline bool ff_tga_pixels(uint64_t h, uint64_t at, uint64_t w, uint64_t rows, uint64_t bits,
                                 uint64_t flags, uint64_t kind, uint64_t *status)
{
    TgaFrame *j = (void *)(uintptr_t)h;
    const size_t width = av_image_get_linesize(j->ctx->pix_fmt, w, 0);
    uint64_t low, pitch;
    if (!tga_output(j, 0, width, rows, &low, &pitch))
        return false;
    return vive_tga_pixels(j->pkt->data, j->pkt->size, (uint8_t *)(uintptr_t)low, (rows - 1) * pitch + width,
                           at, (uintptr_t)j->frame->data[0] - low, (int64_t)j->frame->linesize[0],
                           w, rows, bits, flags, kind, status);
}

static inline bool ff_tga_publish(uint64_t h)
{
    TgaFrame *j = (void *)(uintptr_t)h;
    j->frame->pict_type = AV_PICTURE_TYPE_I;
    return tga_publish(j);
}
static inline bool ff_tga_discard(uint64_t h) { return tga_discard((void *)(uintptr_t)h); }

static int decode_frame(AVCodecContext *ctx, AVFrame *frame, int *got, AVPacket *pkt)
{
    TgaFrame j = {ctx, pkt, frame, got, ff_vive_packet_available(pkt)};
    uint64_t err;
    if ((size_t)pkt->size > j.available)
        return AVERROR_INVALIDDATA;
    if (!vive_tga_decode_frame((uintptr_t)&j, pkt->data, pkt->size, AVERROR_INVALIDDATA, &err))
        return AVERROR_BUG;
    return err ? (int)(int64_t)err : pkt->size;
}
