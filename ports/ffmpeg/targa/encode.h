/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define VIVE_TGA_ENCODE
#include VIVE_TGA_ENCODE_BODY
#include "tga_encoder_planes.h"
#include "libavcodec/internal.h"

typedef struct {
    AVCodecContext *ctx;
    AVPacket *pkt;
    const AVFrame *frame;
    int *got;
} TgaPacket;

static int tga_encoder_format(enum AVPixelFormat format)
{
    switch (format) {
    case AV_PIX_FMT_PAL8: return 8;
    case AV_PIX_FMT_RGB555LE: return 16;
    case AV_PIX_FMT_BGR24: return 24;
    case AV_PIX_FMT_BGRA: return 32;
    case AV_PIX_FMT_GRAY8: return 40;
    default: return 0;
    }
}

static inline bool tga_input(TgaPacket *j, const AVPacket *target, size_t span)
{
    const AVFrame *f = j->frame;
    const int width = av_image_get_linesize(j->ctx->pix_fmt, j->ctx->width, 0);
    return width > 0 &&
           ff_vive_bind_encoder_plane(f, 0, width, j->ctx->height, target, span, vive_tga_readable) >= 0 &&
           (j->ctx->pix_fmt != AV_PIX_FMT_PAL8 ||
            ff_vive_bind_encoder_plane(f, 1, AVPALETTE_SIZE, 1, target, span, vive_tga_readable) >= 0);
}

static inline bool ff_tga_allocate(uint64_t h, uint64_t bytes, uint64_t *err)
{
    TgaPacket *j = (void *)(uintptr_t)h;
    AVCodecInternal *i = j->ctx->internal;
    if (i->byte_buffer) {
        AVPacket existing = {.data = i->byte_buffer};
        if (!tga_input(j, &existing, FFMIN(bytes + AV_INPUT_BUFFER_PADDING_SIZE, i->byte_buffer_size))) {
            *err = (int64_t)AVERROR_INVALIDDATA;
            return false;
        }
    }
    int result = ff_alloc_packet(j->ctx, j->pkt, bytes);
    if (result >= 0)
        return true;
    *err = (int64_t)result;
    return false;
}

static inline bool ff_tga_encode(uint64_t h, uint64_t w, uint64_t rows, uint64_t format,
                                 uint64_t capacity, uint64_t *size)
{
    TgaPacket *j = (void *)(uintptr_t)h;
    const AVFrame *f = j->frame;
    int64_t pitch = f->linesize[0];
    size_t travel = (rows - 1) * FFABS(pitch);
    if (!tga_input(j, j->pkt, (size_t)j->pkt->size + AV_INPUT_BUFFER_PADDING_SIZE))
        return false;
    size_t origin = pitch < 0 ? travel : 0;
    size_t span = travel + av_image_get_linesize(j->ctx->pix_fmt, w, 0);
    bool pal = j->ctx->pix_fmt == AV_PIX_FMT_PAL8;
    return vive_tga_encode_packet(f->data[0] - origin, span, pal ? f->data[1] : NULL, pal ? AVPALETTE_SIZE : 0,
               j->pkt->data, j->pkt->size, origin, pitch, w, rows, format,
               ((TargaContext *)j->ctx->priv_data)->rle, HAVE_BIGENDIAN, capacity, size);
}

static inline bool ff_tga_packet_publish(uint64_t h, uint64_t size, uint64_t format)
{
    TgaPacket *j = (void *)(uintptr_t)h;
    j->ctx->bits_per_coded_sample = format;
    j->pkt->size = size;
    *j->got = 1;
    return true;
}
static inline bool ff_tga_packet_discard(uint64_t h)
{
    av_packet_unref(((TgaPacket *)(uintptr_t)h)->pkt);
    return true;
}

static av_cold int targa_encode_init(AVCodecContext *ctx)
{
    if (vive_tga_encodable(ctx->width, ctx->height))
        return 0;
    av_log(ctx, AV_LOG_ERROR, "image dimensions too large\n");
    return AVERROR(EINVAL);
}

static int targa_encode_frame(AVCodecContext *ctx, AVPacket *pkt, const AVFrame *frame, int *got)
{
    TgaPacket j = {ctx, pkt, frame, got};
    uint64_t err;
    int capacity = av_image_get_buffer_size(ctx->pix_fmt, ctx->width, ctx->height, 1);
    if (capacity < 0)
        return capacity;
    return vive_tga_encode_frame((uintptr_t)&j, ctx->width, ctx->height, tga_encoder_format(ctx->pix_fmt),
                                 capacity, AVERROR_INVALIDDATA, &err) ? (int)(int64_t)err : AVERROR_BUG;
}
