/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define VIVE_XWD_ENCODER_HOST
#include VIVE_XWD_ENCODE_BODY
#include "xwd_view.h"

typedef struct {
    AVCodecContext *ctx;
    const AVFrame *frame;
    AVPacket *packet;
    int *got;
    VivePlaneView image, palette;
} XwdEncoder;

static inline bool ff_xwd_input(uint64_t job, uint64_t active, uint64_t h, uint64_t indexed)
{
    XwdEncoder *s = (XwdEncoder *)(uintptr_t)job;
    return ff_vive_project_plane(&s->image, s->frame, 0, active, h, VIVE_PLANE_READ) &&
           (!indexed || ff_vive_project_plane(&s->palette, s->frame, 1, 1024, 1, VIVE_PLANE_READ));
}

static inline bool ff_xwd_get_packet(uint64_t job, uint64_t count, uint64_t *code)
{
    XwdEncoder *s = (XwdEncoder *)(uintptr_t)job;
    AVPacket *pkt = s->packet;
    size_t offset, extent = count + AV_INPUT_BUFFER_PADDING_SIZE;
    int ret;

    pkt->size = count;
    ret = s->ctx->get_encode_buffer(s->ctx, pkt, 0);
    if (ret < 0)
        goto fail;
    ret = AVERROR(EINVAL);
    if (!pkt->buf || !pkt->data || pkt->size != count || (pkt->buf->buffer->flags & AV_BUFFER_FLAG_READONLY))
        goto fail;
    offset = (uintptr_t)pkt->data - (uintptr_t)pkt->buf->data;
    if (offset > pkt->buf->size || extent > pkt->buf->size - offset ||
        !xwd_disjoint(&s->image, pkt->data, extent) ||
        (s->palette.width && !xwd_disjoint(&s->palette, pkt->data, extent)))
        goto fail;
    memset(pkt->data + count, 0, AV_INPUT_BUFFER_PADDING_SIZE);
    return true;

fail:
    av_packet_unref(pkt);
    return xwd_error(ret, code);
}

static inline bool ff_xwd_put_header(uint64_t job, uint64_t w, uint64_t h, uint64_t tag, uint64_t pitch)
{
    XwdEncoder *s = (XwdEncoder *)(uintptr_t)job;
    return vive_xwd_write_header(s->packet->data, s->packet->size, w, h, tag, pitch);
}

static inline bool ff_xwd_put_map(uint64_t job, uint64_t tag)
{
    XwdEncoder *s = (XwdEncoder *)(uintptr_t)job;
    return vive_xwd_write_palette(s->palette.top, s->palette.width, s->packet->data + 111, 3072, tag, HAVE_BIGENDIAN);
}

static inline bool ff_xwd_put_image(uint64_t job, uint64_t offset, uint64_t pitch)
{
    XwdEncoder *s = (XwdEncoder *)(uintptr_t)job;
    const VivePlaneView *v = &s->image;
    return xwd_blit((const uint8_t *)v->low, xwd_extent(v), (uintptr_t)v->top - v->low, v->stride,
                    s->packet->data + offset, pitch * v->rows, 0, pitch, v->width, v->rows);
}

static inline bool ff_xwd_put_row(uint64_t job, uint64_t y, uint64_t at, uint64_t pitch)
{
    XwdEncoder *s = (XwdEncoder *)(uintptr_t)job;
    const uint8_t *row = s->image.top + (int64_t)y * s->image.stride;
    return vive_xwd_encode_row(row, s->image.width, s->packet->data + at, pitch);
}

static inline bool ff_xwd_publish_packet(uint64_t job)
{
    XwdEncoder *s = (XwdEncoder *)(uintptr_t)job;
    *s->got = 1;
    return true;
}

static inline bool ff_xwd_discard_packet(uint64_t job)
{
    XwdEncoder *s = (XwdEncoder *)(uintptr_t)job;
    av_packet_unref(s->packet);
    return true;
}

static int xwd_encode_frame(AVCodecContext *ctx, AVPacket *pkt, const AVFrame *frame, int *got)
{
    XwdEncoder s = { .ctx = ctx, .frame = frame, .packet = pkt, .got = got };
    uint64_t code;
    unsigned tag = 0;
    while (tag < FF_ARRAY_ELEMS(xwd_formats) && xwd_formats[tag] != ctx->pix_fmt)
        tag++;
    return vive_xwd_encode_frame((uintptr_t)&s, ctx->width, ctx->height, tag, AVERROR(EINVAL),
                                 INT_MAX - AV_INPUT_BUFFER_PADDING_SIZE, &code) ? (int)(int64_t)code : AVERROR_BUG;
}
