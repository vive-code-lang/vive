/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define VIVE_TGA_ENCODER_HOST
#include VIVE_TGA_ENCODE_BODY
#include "tga_view.h"
#include "libavcodec/internal.h"

typedef struct {
    AVCodecContext *ctx;
    AVPacket *packet;
    const AVFrame *frame;
    int *got;
    VivePlaneView image, palette;
} TgaEncode;

static inline bool ff_tga_input(uint64_t job, uint64_t active, uint64_t h, uint64_t colors)
{
    TgaEncode *s = (TgaEncode *)(uintptr_t)job;
    return ff_vive_project_plane(&s->image, s->frame, 0, active, h, VIVE_PLANE_READ) &&
           (!colors || ff_vive_project_plane(&s->palette, s->frame, 1, colors, 1, VIVE_PLANE_READ));
}

static inline bool tga_output_disjoint(TgaEncode *s, uint8_t *base, size_t bytes)
{
    return tga_disjoint(&s->image, base, bytes) &&
           (!s->palette.width || tga_disjoint(&s->palette, base, bytes));
}

static inline bool ff_tga_get_packet(uint64_t job, uint64_t capacity, uint64_t *reason)
{
    TgaEncode *s = (TgaEncode *)(uintptr_t)job;
    AVCodecInternal *i = s->ctx->internal;
    if (i->byte_buffer && !tga_output_disjoint(s, i->byte_buffer, FFMIN(capacity + AV_INPUT_BUFFER_PADDING_SIZE, i->byte_buffer_size)))
        return tga_error(AVERROR_INVALIDDATA, reason);
    int ret = ff_alloc_packet(s->ctx, s->packet, capacity);
    return ret >= 0 || tga_error(ret, reason);
}

static inline bool ff_tga_packet_header(uint64_t job, uint64_t mode, uint64_t w, uint64_t h, uint64_t bits, uint64_t *start)
{
    TgaEncode *s = (TgaEncode *)(uintptr_t)job;
    s->ctx->bits_per_coded_sample = bits;
    return tga_output_disjoint(s, s->packet->data, (size_t)s->packet->size + AV_INPUT_BUFFER_PADDING_SIZE) &&
           vive_tga_start_image(s->packet->data, s->packet->size, s->palette.top, s->palette.width,
                                mode, w, h, HAVE_BIGENDIAN, start);
}

static inline bool ff_tga_packet_row(uint64_t job, uint64_t y, uint64_t at, uint64_t room,
                                     uint64_t unit, uint64_t packed, uint64_t *count)
{
    TgaEncode *s = (TgaEncode *)(uintptr_t)job;
    VivePlaneView *v = &s->image;
    const uint8_t *src = v->top + (int64_t)y * v->stride;
    return packed ? vive_tga_pack_row(src, v->width, s->packet->data + at, room, unit, count)
                  : vive_tga_copy_row(src, v->width, s->packet->data + at, room, count);
}
static inline bool ff_tga_packet_footer(uint64_t job, uint64_t at, uint64_t packed, uint64_t *count)
{
    TgaEncode *s = (TgaEncode *)(uintptr_t)job;
    return vive_tga_finish_image(s->packet->data, s->packet->size, at, packed, count);
}
static inline bool ff_tga_publish_packet(uint64_t job, uint64_t count)
{
    TgaEncode *s = (TgaEncode *)(uintptr_t)job;
    s->packet->size = count;
    *s->got = 1;
    return true;
}
static inline bool ff_tga_discard_packet(uint64_t job)
{
    av_packet_unref(((TgaEncode *)(uintptr_t)job)->packet);
    return true;
}
static int targa_encode_frame(AVCodecContext *ctx, AVPacket *packet, const AVFrame *frame, int *got)
{
    static const enum AVPixelFormat modes[] = { AV_PIX_FMT_NONE, AV_PIX_FMT_GRAY8, AV_PIX_FMT_PAL8,
                                                  AV_PIX_FMT_RGB555LE, AV_PIX_FMT_BGR24, AV_PIX_FMT_BGRA };
    const TargaContext *options = ctx->priv_data;
    TgaEncode s = { .ctx = ctx, .frame = frame, .packet = packet, .got = got };
    uint64_t code;
    unsigned mode = 1;
    while (mode < FF_ARRAY_ELEMS(modes) && modes[mode] != ctx->pix_fmt)
        ++mode;
    return vive_tga_encode_frame((uintptr_t)&s, ctx->width, ctx->height, mode, options->rle,
                                 AVERROR(EINVAL), &code) ? (int)(int64_t)code : AVERROR_BUG;
}
