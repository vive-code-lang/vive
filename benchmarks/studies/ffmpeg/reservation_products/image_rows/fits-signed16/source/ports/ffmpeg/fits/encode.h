/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define VIVE_FITS_ENCODER
#include VIVE_FITS_OWNER_BODY
#include "fits_view.h"
#include "fits_formats.h"

typedef struct FITSEncode {
    AVCodecContext *ctx;
    const AVFrame *in;
    AVPacket *out;
    int *got;
    VivePlaneView plane[4];
} FITSEncode;

static inline bool ff_fits_project(uint64_t job, uint64_t wire, uint64_t plane, uint64_t width, uint64_t rows)
{
    FITSEncode *s = (FITSEncode *)(uintptr_t)job;
    return ff_vive_project_plane(&s->plane[wire], s->in, plane, width, rows, VIVE_PLANE_READ);
}

static inline bool ff_fits_acquire(uint64_t job, uint64_t size, uint64_t *reason)
{
    FITSEncode *s = (FITSEncode *)(uintptr_t)job;
    AVPacket *out = s->out;
    out->size = size;
    int ret = s->ctx->get_encode_buffer(s->ctx, out, 0);
    if (ret >= 0)
        return true;
    av_packet_unref(out);
    *reason = (int64_t)ret;
    return false;
}

static inline size_t fits_span(const VivePlaneView *v)
{
    return (v->rows - 1) * FFABS((int64_t)v->stride) + v->width;
}

static inline bool ff_fits_validate(uint64_t job, uint64_t planes, uint64_t size)
{
    FITSEncode *s = (FITSEncode *)(uintptr_t)job;
    const AVPacket *pkt = s->out;
    if (pkt->size != size || !pkt->data || !pkt->buf ||
        (pkt->buf->buffer->flags & AV_BUFFER_FLAG_READONLY))
        return false;
    uintptr_t cur = (uintptr_t)pkt->data, base = (uintptr_t)pkt->buf->data;
    size_t span = size + AV_INPUT_BUFFER_PADDING_SIZE;
    if (cur < base || cur - base > pkt->buf->size || span > pkt->buf->size - (cur - base))
        return false;
    for (unsigned i = 0; i < planes; ++i) {
        const VivePlaneView *v = &s->plane[i];
        FFViveOverlapView common = ff_vive_overlap_view((const uint8_t *)v->low, fits_span(v), pkt->data, span);
        if (common.shared && !vive_byte_rows_readable((uintptr_t)v->top - v->low, common.before,
                           common.before + common.shared, common.after, v->width, v->rows, (int64_t)v->stride))
            return false;
    }
    return true;
}

static inline bool ff_fits_plane(uint64_t job, uint64_t index, uint64_t start, uint64_t span, uint64_t depth)
{
    FITSEncode *s = (FITSEncode *)(uintptr_t)job;
    const VivePlaneView *v = &s->plane[index];
    return vive_fits_encode_plane((const uint8_t *)v->low, fits_span(v), s->out->data + start, span,
                                  (uintptr_t)v->top - v->low, (int64_t)v->stride, v->width, v->rows, depth);
}

static inline bool ff_fits_pad(uint64_t job, uint64_t used, uint64_t size)
{
    FITSEncode *s = (FITSEncode *)(uintptr_t)job;
    return vive_fits_zero_tail(s->out->data, size + AV_INPUT_BUFFER_PADDING_SIZE, used);
}

static inline bool ff_fits_publish(uint64_t job)
{
    FITSEncode *s = (FITSEncode *)(uintptr_t)job;
    s->out->flags |= AV_PKT_FLAG_KEY;
    *s->got = 1;
    return true;
}

static inline bool ff_fits_discard(uint64_t job)
{
    av_packet_unref(((FITSEncode *)(uintptr_t)job)->out);
    return true;
}

static int fits_encode_frame(AVCodecContext *ctx, AVPacket *packet, const AVFrame *frame, int *got)
{
    FITSEncode s = { .ctx = ctx, .in = frame, .out = packet, .got = got };
    uint64_t code;
    unsigned planes, depth;
    if (!fits_planes(ctx->pix_fmt, &planes, &depth))
        return AVERROR(EINVAL);
    return vive_fits_encode_frame((uintptr_t)&s, ctx->width, ctx->height, planes, depth,
                                  AVERROR_INVALIDDATA, &code) ? (int)(int64_t)code : AVERROR_BUG;
}
