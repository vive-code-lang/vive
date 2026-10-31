/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define VIVE_SUN_ENCODER
#include VIVE_SUN_ENCODE_BODY
#include "sun_view.h"
#include "libavcodec/internal.h"
typedef struct {
    AVCodecContext *ctx;
    AVPacket *out;
    const AVFrame *in;
    int *got;
    VivePlaneView image, palette;
} SunEncode;

static inline bool ff_sun_input(uint64_t job, uint64_t width, uint64_t height, uint64_t palette)
{
    SunEncode *s = (SunEncode *)(uintptr_t)job;
    return ff_vive_project_plane(&s->image, s->in, 0, width, height, VIVE_PLANE_READ) &&
           (!palette || ff_vive_project_plane(&s->palette, s->in, 1, palette, 1, VIVE_PLANE_READ));
}
static inline bool sun_packet_disjoint(SunEncode *s, uint8_t *base, size_t size)
{
    return sun_disjoint(&s->image, base, size) && (!s->palette.width || sun_disjoint(&s->palette, base, size));
}
static inline bool ff_sun_packet_get(uint64_t job, uint64_t capacity, uint64_t *reason)
{
    SunEncode *s = (SunEncode *)(uintptr_t)job;
    AVCodecInternal *i = s->ctx->internal;
    if (i->byte_buffer && !sun_packet_disjoint(s, i->byte_buffer, FFMIN(capacity + AV_INPUT_BUFFER_PADDING_SIZE, i->byte_buffer_size)))
        return sun_error(AVERROR_INVALIDDATA, reason);
    int ret = ff_alloc_packet(s->ctx, s->out, capacity);
    return ret >= 0 || sun_error(ret, reason);
}
static inline bool ff_sun_packet_header(uint64_t job, uint64_t w, uint64_t h, uint64_t depth, uint64_t kind)
{
    SunEncode *s = (SunEncode *)(uintptr_t)job;
    return sun_packet_disjoint(s, s->out->data, (size_t)s->out->size + AV_INPUT_BUFFER_PADDING_SIZE) &&
           vive_sun_write_header(s->out->data, s->out->size, s->palette.top, s->palette.width, w, h, depth, kind, HAVE_BIGENDIAN);
}
static inline bool ff_sun_write_row(uint64_t job, uint64_t y, uint64_t at, uint64_t value, uint64_t run, uint64_t rle,
                                    uint64_t *next, uint64_t *saved, uint64_t *held)
{
    SunEncode *s = (SunEncode *)(uintptr_t)job;
    return vive_sun_encode_row(s->image.top + (int64_t)y * s->image.stride, s->image.width,
                               s->out->data, s->out->size, at, value, run, rle, next, saved, held);
}
static inline bool ff_sun_write_token(uint64_t job, uint64_t at, uint64_t value, uint64_t run, uint64_t *next)
{
    SunEncode *s = (SunEncode *)(uintptr_t)job;
    return vive_sun_token(s->out->data, s->out->size, at, value, run, next);
}
static inline bool ff_sun_packet_finish(uint64_t job, uint64_t start, uint64_t end)
{
    SunEncode *s = (SunEncode *)(uintptr_t)job;
    return vive_sun_finish(s->out->data, s->out->size, start, end);
}
static inline bool ff_sun_packet_publish(uint64_t job, uint64_t size)
{
    SunEncode *s = (SunEncode *)(uintptr_t)job;
    s->out->size = size;
    *s->got = 1;
    return true;
}
static inline bool ff_sun_packet_drop(uint64_t job)
{
    av_packet_unref(((SunEncode *)(uintptr_t)job)->out);
    return true;
}
static av_cold int sunrast_encode_init(AVCodecContext *ctx)
{
    uint64_t row, pitch;
    return vive_sun_layout(ctx->width, 24, &row, &pitch) ? 0 : AVERROR(EINVAL);
}
static int sunrast_encode_frame(AVCodecContext *ctx, AVPacket *packet, const AVFrame *frame, int *got)
{
    static const enum AVPixelFormat modes[] = { AV_PIX_FMT_NONE, AV_PIX_FMT_MONOWHITE, AV_PIX_FMT_PAL8, AV_PIX_FMT_GRAY8, AV_PIX_FMT_BGR24 };
    const SUNRASTContext *options = ctx->priv_data;
    SunEncode s = { .ctx = ctx, .out = packet, .in = frame, .got = got };
    unsigned mode = 1;
    while (mode < FF_ARRAY_ELEMS(modes) && modes[mode] != ctx->pix_fmt)
        ++mode;
    uint64_t code;
    return vive_sun_encode_frame((uintptr_t)&s, ctx->width, ctx->height, mode, options->type,
                                 AVERROR_INVALIDDATA, &code) ? (int)(int64_t)code : AVERROR_BUG;
}
