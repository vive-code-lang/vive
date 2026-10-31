/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define VIVE_SUN_DECODER
#include VIVE_SUN_DECODE_BODY
#include "sun_view.h"
typedef struct {
    AVCodecContext *ctx;
    AVFrame *out;
    AVPacket *in;
    int *got;
    VivePlaneView planes[2];
} SunDecode;

static inline bool ff_sun_configure(uint64_t job, uint64_t w, uint64_t h, uint64_t mode, uint64_t *reason)
{
    static const enum AVPixelFormat formats[] = {
        AV_PIX_FMT_NONE, AV_PIX_FMT_MONOWHITE, AV_PIX_FMT_PAL8, AV_PIX_FMT_GRAY8,
        AV_PIX_FMT_BGR24, AV_PIX_FMT_RGB24, AV_PIX_FMT_0BGR, AV_PIX_FMT_0RGB
    };
    SunDecode *s = (SunDecode *)(uintptr_t)job;
    s->ctx->pix_fmt = formats[mode];
    const int ret = ff_set_dimensions(s->ctx, w, h);
    return ret >= 0 || sun_error(ret, reason);
}
static inline bool ff_sun_get(uint64_t job, uint64_t *reason)
{
    SunDecode *s = (SunDecode *)(uintptr_t)job;
    const int ret = ff_get_buffer(s->ctx, s->out, 0);
    return ret >= 0 || sun_error(ret, reason);
}
static inline bool ff_sun_frame_plane(uint64_t job, uint64_t i, uint64_t width, uint64_t height)
{
    SunDecode *s = (SunDecode *)(uintptr_t)job;
    VivePlaneView *v = &s->planes[i];
    return ff_vive_project_plane(v, s->out, i, width, height, VIVE_PLANE_WRITE) &&
           sun_disjoint(v, s->in->data, s->in->size) &&
           (!i || sun_disjoint(&s->planes[0], v->top, width));
}
static inline bool ff_sun_writable(uint64_t job, uint64_t planes, uint64_t *code)
{
    SunDecode *s = (SunDecode *)(uintptr_t)job;
    if (av_frame_is_writable(s->out))
        return true;
    int ret = av_frame_make_writable(s->out);
    if (ret < 0)
        return sun_error(ret, code);
    for (unsigned i = 0; i < planes; i++)
        if (!ff_sun_frame_plane(job, i, s->planes[i].width, s->planes[i].rows))
            return sun_error(AVERROR_INVALIDDATA, code);
    return true;
}
static inline bool ff_sun_colors(uint64_t job, uint64_t count)
{
    SunDecode *s = (SunDecode *)(uintptr_t)job;
    return vive_sun_read_palette(s->in->data + 32, count * 3, s->planes[1].top, s->planes[1].width, count, HAVE_BIGENDIAN);
}
static inline bool ff_sun_raw(uint64_t job, uint64_t start, uint64_t pitch)
{
    SunDecode *s = (SunDecode *)(uintptr_t)job;
    VivePlaneView *v = &s->planes[0];
    return vive_byte_blit_rows(s->in->data + start, v->rows * pitch, (uint8_t *)v->low, sun_span(v),
                               0, pitch, (uintptr_t)v->top - v->low, (int64_t)v->stride, v->width, v->rows);
}
static inline bool ff_sun_read_row(uint64_t job, uint64_t y, uint64_t at, uint64_t held, uint64_t seed, uint64_t width,
                                   uint64_t pitch, uint64_t expand, uint64_t rle, uint64_t *next, uint64_t *left, uint64_t *value)
{
    SunDecode *s = (SunDecode *)(uintptr_t)job;
    VivePlaneView *v = &s->planes[0];
    return vive_sun_decode_row(s->in->data, s->in->size, v->top + (int64_t)y * v->stride, v->width,
                               at, held, seed, width, pitch, expand, rle, next, left, value);
}
static inline bool ff_sun_frame_publish(uint64_t job)
{
    SunDecode *s = (SunDecode *)(uintptr_t)job;
    s->out->pict_type = AV_PICTURE_TYPE_I;
    *s->got = 1;
    return true;
}
static inline bool ff_sun_frame_drop(uint64_t job)
{
    av_frame_unref(((SunDecode *)(uintptr_t)job)->out);
    return true;
}
static int sunrast_decode_frame(AVCodecContext *ctx, AVFrame *out, int *got, AVPacket *in)
{
    if (in->buf) {
        size_t offset = (uintptr_t)in->data - (uintptr_t)in->buf->data;
        if (offset > in->buf->size || (size_t)in->size > in->buf->size - offset)
            return AVERROR_INVALIDDATA;
    }
    SunDecode s = { .ctx = ctx, .out = out, .in = in, .got = got };
    uint64_t code;
    return vive_sun_decode_frame((uintptr_t)&s, in->data, in->size, AVERROR_INVALIDDATA,
                                 AVERROR_PATCHWELCOME, &code) ? (int)(int64_t)code : AVERROR_BUG;
}
