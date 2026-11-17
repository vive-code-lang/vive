/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define VIVE_PCX_DECODER_HOST
#include VIVE_PCX_DECODE_BODY
#include "pcx_view.h"

typedef struct {
    AVCodecContext *ctx;
    AVFrame *frame;
    int *got;
    AVPacket *packet;
    VivePlaneView image, palette;
} PcxDecoder;

static inline bool ff_vive_pcx_get_frame(uint64_t job, uint64_t width, uint64_t height,
                                         uint64_t rgb, uint64_t xdpi, uint64_t ydpi, uint64_t *code)
{
    PcxDecoder *s = (PcxDecoder *)(uintptr_t)job;
    s->ctx->sample_aspect_ratio = (AVRational){ xdpi, ydpi };
    s->ctx->pix_fmt = rgb ? AV_PIX_FMT_RGB24 : AV_PIX_FMT_PAL8;
    int ret = ff_set_dimensions(s->ctx, width, height);
    if (ret >= 0)
        ret = ff_get_buffer(s->ctx, s->frame, 0);
    return ret >= 0 || pcx_error(ret, code);
}

static inline bool ff_vive_pcx_project_frame(uint64_t job, uint64_t active, uint64_t height,
                                             uint64_t palette_bytes)
{
    PcxDecoder *s = (PcxDecoder *)(uintptr_t)job;
    AVPacket *pkt = s->packet;
    return ff_vive_project_plane(&s->image, s->frame, 0, active, height, VIVE_PLANE_WRITE) &&
           pcx_plane_disjoint(&s->image, pkt->data, pkt->size) &&
           (!palette_bytes || (ff_vive_project_plane(&s->palette, s->frame, 1, palette_bytes, 1, VIVE_PLANE_WRITE) &&
                        pcx_plane_disjoint(&s->palette, pkt->data, pkt->size) &&
                        pcx_plane_disjoint(&s->image, s->palette.top, s->palette.width)));
}

static inline bool ff_vive_pcx_frame_rows(uint64_t job, uint64_t start, uint64_t end, uint64_t scratch,
                                          uint64_t w, uint64_t h, uint64_t bits, uint64_t planes,
                                          uint64_t pitch, uint64_t *used, uint64_t *code)
{
    PcxDecoder *s = (PcxDecoder *)(uintptr_t)job;
    AVPacket *pkt = s->packet;
    const VivePlaneView *v = &s->image;
    if (start > end || end > pkt->size)
        return pcx_error(AVERROR_INVALIDDATA, code);
    uint8_t *line = scratch ? av_malloc(scratch) : NULL;
    if (scratch && !line)
        return pcx_error(AVERROR(ENOMEM), code);
    FFViveOverlapView r = pcx_split_plane(v, pkt->data, pkt->size);
    bool ok = vive_pcx_decode_rows(pkt->data + start, end - start,
                                  (uint8_t *)r.prefix, r.before, (uint8_t *)r.suffix, r.after, line, scratch,
                                  (uintptr_t)v->top - v->low, v->stride, r.before + r.shared,
                                  w, h, bits, planes, pitch, v->width, used);
    av_free(line);
    return ok || pcx_error(AVERROR_INVALIDDATA, code);
}

static inline bool ff_vive_pcx_frame_palette(uint64_t job, uint64_t at, uint64_t length, uint64_t count)
{
    PcxDecoder *s = (PcxDecoder *)(uintptr_t)job;
    return at <= s->packet->size && length <= s->packet->size - at &&
           vive_pcx_read_palette(s->packet->data + at, length, s->palette.top, s->palette.width, count, HAVE_BIGENDIAN);
}

static inline bool ff_vive_pcx_publish_frame(uint64_t job)
{
    PcxDecoder *s = (PcxDecoder *)(uintptr_t)job;
    s->frame->pict_type = AV_PICTURE_TYPE_I;
    *s->got = 1;
    return true;
}

static inline bool ff_vive_pcx_discard_frame(uint64_t job)
{
    PcxDecoder *s = (PcxDecoder *)(uintptr_t)job;
    av_frame_unref(s->frame);
    return true;
}

static int pcx_decode_frame(AVCodecContext *ctx, AVFrame *frame, int *got, AVPacket *pkt)
{
    if (pkt->buf) {
        size_t start = (uintptr_t)pkt->data - (uintptr_t)pkt->buf->data;
        if (start > pkt->buf->size || (size_t)pkt->size > pkt->buf->size - start)
            return AVERROR_INVALIDDATA;
    }
    PcxDecoder job = { .ctx = ctx, .frame = frame, .got = got, .packet = pkt };
    uint64_t code;
    return vive_pcx_decode_frame_checked((uintptr_t)&job, pkt->data, pkt->size,
                                         ctx->err_recognition & AV_EF_EXPLODE, AVERROR_INVALIDDATA, &code)
           ? (int)(int64_t)code : AVERROR_BUG;
}
