/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define VIVE_XWD_DECODER_HOST
#include VIVE_XWD_DECODE_BODY
#include "xwd_view.h"

typedef struct {
    AVCodecContext *ctx;
    AVFrame *frame;
    AVPacket *packet;
    int *got;
    VivePlaneView image, palette;
} XwdDecoder;

static inline bool ff_xwd_dimensions(uint64_t job, uint64_t w, uint64_t h, uint64_t *code)
{
    XwdDecoder *s = (XwdDecoder *)(uintptr_t)job;
    int ret = ff_set_dimensions(s->ctx, w, h);
    return ret >= 0 || xwd_error(ret, code);
}

static inline bool ff_xwd_format(uint64_t job, uint64_t tag)
{
    XwdDecoder *s = (XwdDecoder *)(uintptr_t)job;
    s->ctx->pix_fmt = xwd_formats[tag];
    return true;
}

static inline bool ff_xwd_get_frame(uint64_t job, uint64_t *code)
{
    XwdDecoder *s = (XwdDecoder *)(uintptr_t)job;
    int ret = ff_get_buffer(s->ctx, s->frame, 0);
    return ret >= 0 || xwd_error(ret, code);
}

static inline bool ff_xwd_output(uint64_t job, uint64_t width, uint64_t h, uint64_t indexed)
{
    XwdDecoder *s = (XwdDecoder *)(uintptr_t)job;
    return ff_vive_project_plane(&s->image, s->frame, 0, width, h, VIVE_PLANE_WRITE) &&
           xwd_disjoint(&s->image, s->packet->data, s->packet->size) &&
           (!indexed || (ff_vive_project_plane(&s->palette, s->frame, 1, 1024, 1, VIVE_PLANE_WRITE) &&
                         xwd_disjoint(&s->palette, s->packet->data, s->packet->size) &&
                         xwd_disjoint(&s->image, s->palette.top, 1024)));
}

static inline bool ff_xwd_read_map(uint64_t job, uint64_t head, uint64_t count)
{
    XwdDecoder *s = (XwdDecoder *)(uintptr_t)job;
    return vive_xwd_read_palette(s->packet->data + head, count * 12, s->palette.top, s->palette.width,
                                 count, HAVE_BIGENDIAN);
}

static inline bool ff_xwd_read_image(uint64_t job, uint64_t offset, uint64_t pitch)
{
    XwdDecoder *s = (XwdDecoder *)(uintptr_t)job;
    VivePlaneView *v = &s->image;
    return xwd_blit(s->packet->data + offset, pitch * v->rows, 0, pitch,
                    (uint8_t *)v->low, xwd_extent(v), (uintptr_t)v->top - v->low, v->stride,
                    v->width, v->rows);
}

static inline bool ff_xwd_read_row(uint64_t job, uint64_t y, uint64_t at, uint64_t pitch, uint64_t mode)
{
    XwdDecoder *s = (XwdDecoder *)(uintptr_t)job;
    uint8_t *row = s->image.top + (int64_t)y * s->image.stride;
    return vive_xwd_decode_row(s->packet->data + at, pitch, row, s->image.width, mode);
}

static inline bool ff_xwd_publish_frame(uint64_t job)
{
    XwdDecoder *s = (XwdDecoder *)(uintptr_t)job;
    *s->got = 1;
    return true;
}

static inline bool ff_xwd_discard_frame(uint64_t job)
{
    XwdDecoder *s = (XwdDecoder *)(uintptr_t)job;
    av_frame_unref(s->frame);
    return true;
}

static int xwd_decode_frame(AVCodecContext *ctx, AVFrame *frame, int *got, AVPacket *pkt)
{
    XwdDecoder s = { .ctx = ctx, .frame = frame, .packet = pkt, .got = got };
    uint64_t code;
    if (pkt->buf) {
        size_t offset = (uintptr_t)pkt->data - (uintptr_t)pkt->buf->data;
        if (offset > pkt->buf->size || (size_t)pkt->size > pkt->buf->size - offset)
            return AVERROR_INVALIDDATA;
    }
    return vive_xwd_decode_frame((uintptr_t)&s, pkt->data, pkt->size, ctx->skip_frame >= AVDISCARD_ALL,
                                 AVERROR_INVALIDDATA, AVERROR_PATCHWELCOME, &code) ? (int)(int64_t)code : AVERROR_BUG;
}
