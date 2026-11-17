/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define VIVE_SGI_DECODER_HOST
#include VIVE_SGI_DECODE_BODY
#include "sgi_view.h"

typedef struct {
    AVCodecContext *ctx;
    AVFrame *frame;
    AVPacket *pkt;
    int *got;
    VivePlaneView planes[4];
} SgiDecode;

static inline bool ff_sgi_get_frame(uint64_t job, uint64_t w, uint64_t h, uint64_t channels, uint64_t unit, uint64_t *code)
{
    SgiDecode *s = (SgiDecode *)(uintptr_t)job;
    const enum AVPixelFormat fmt[][2] = {
        { AV_PIX_FMT_GRAY8, AV_PIX_FMT_GRAY16BE }, { AV_PIX_FMT_GBRP, AV_PIX_FMT_GBRP16BE },
        { AV_PIX_FMT_GBRAP, AV_PIX_FMT_GBRAP16BE }
    };
    s->ctx->pix_fmt = fmt[channels == 1 ? 0 : channels - 2][unit - 1];
    int ret = ff_set_dimensions(s->ctx, w, h);
    if (ret >= 0) ret = ff_get_buffer(s->ctx, s->frame, 0);
    return ret >= 0 || sgi_error(ret, code);
}

static inline bool ff_sgi_output(uint64_t job, uint64_t p, uint64_t host, uint64_t width, uint64_t height)
{
    SgiDecode *s = (SgiDecode *)(uintptr_t)job;
    VivePlaneView *v = &s->planes[p];
    if (!ff_vive_project_plane(v, s->frame, host, width, height, VIVE_PLANE_WRITE) ||
        !sgi_disjoint(v, s->pkt->data, s->pkt->size))
        return false;
    for (unsigned i = 0; i < p; i++) {
        const VivePlaneView *prev = &s->planes[i];
        const uint64_t x = FFMIN(v->low, prev->low);
        uint64_t rel;
        if (!vive_byte_rows_relation(v->low - x, v->width, v->rows, FFABS((int64_t)v->stride),
                                     prev->low - x, prev->width, prev->rows, FFABS((int64_t)prev->stride), &rel) || rel == 2)
            return false;
    }
    return true;
}

static inline bool ff_sgi_decode_row(uint64_t job, uint64_t p, uint64_t y, uint64_t index, uint64_t rows, uint64_t unit, uint64_t rle)
{
    SgiDecode *s = (SgiDecode *)(uintptr_t)job;
    const VivePlaneView *v = &s->planes[p];
    return vive_sgi_decode_row(s->pkt->data, s->pkt->size, v->top + (int64_t)y * v->stride, v->width,
                               index, rows, unit, rle);
}
static inline bool ff_sgi_publish_frame(uint64_t job) { *((SgiDecode *)(uintptr_t)job)->got = 1; return true; }
static inline bool ff_sgi_discard_frame(uint64_t job) { av_frame_unref(((SgiDecode *)(uintptr_t)job)->frame); return true; }
static int decode_frame(AVCodecContext *ctx, AVFrame *frame, int *got, AVPacket *pkt)
{
    if (pkt->buf) {
        size_t at = (uintptr_t)pkt->data - (uintptr_t)pkt->buf->data;
        if (at > pkt->buf->size || (size_t)pkt->size > pkt->buf->size - at) return AVERROR_INVALIDDATA;
    }
    SgiDecode s = { .ctx = ctx, .frame = frame, .pkt = pkt, .got = got };
    uint64_t code;
    return vive_sgi_decode_frame((uintptr_t)&s, pkt->data, pkt->size, AVERROR_INVALIDDATA, &code) ? (int)(int64_t)code : AVERROR_BUG;
}
