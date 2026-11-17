/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define VIVE_SGI_ENCODER_HOST
#include VIVE_SGI_ENCODE_BODY
#include "sgi_view.h"
#include "libavcodec/internal.h"

typedef struct {
    AVCodecContext *ctx;
    const AVFrame *frame;
    AVPacket *pkt;
    int *got;
    VivePlaneView image;
    uint8_t *scratch;
    size_t scratch_size;
} SgiEncode;

static inline bool ff_sgi_input(uint64_t job, uint64_t active, uint64_t height)
{
    SgiEncode *s = (SgiEncode *)(uintptr_t)job;
    return ff_vive_project_plane(&s->image, s->frame, 0, active, height, VIVE_PLANE_READ);
}
static inline bool ff_sgi_get_packet(uint64_t job, uint64_t capacity, uint64_t scratch, uint64_t *code)
{
    SgiEncode *s = (SgiEncode *)(uintptr_t)job;
    AVCodecInternal *internal = s->ctx->internal;
    if (internal->byte_buffer &&
        !sgi_disjoint(&s->image, internal->byte_buffer, FFMIN(capacity + AV_INPUT_BUFFER_PADDING_SIZE, internal->byte_buffer_size)))
        return sgi_error(AVERROR_INVALIDDATA, code);
    if (scratch && !(s->scratch = av_malloc(scratch))) return sgi_error(AVERROR(ENOMEM), code);
    s->scratch_size = scratch;
    int ret = ff_alloc_packet(s->ctx, s->pkt, capacity);
    if (ret >= 0) return true;
    av_freep(&s->scratch);
    return sgi_error(ret, code);
}
static inline bool ff_sgi_header(uint64_t job, uint64_t w, uint64_t h, uint64_t channels, uint64_t unit, uint64_t rle)
{
    SgiEncode *s = (SgiEncode *)(uintptr_t)job;
    return sgi_disjoint(&s->image, s->pkt->data, (size_t)s->pkt->size + AV_INPUT_BUFFER_PADDING_SIZE) &&
           vive_sgi_start_image(s->pkt->data, s->pkt->size, w, h, channels, unit, rle);
}
static inline bool ff_sgi_encode_row(uint64_t job, uint64_t y, uint64_t at, uint64_t w, uint64_t unit, uint64_t channels, uint64_t z, uint64_t little, uint64_t packed, uint64_t index, uint64_t rows, uint64_t *after)
{
    SgiEncode *s = (SgiEncode *)(uintptr_t)job;
    return vive_sgi_encode_row(s->image.top + (int64_t)y * s->image.stride, s->image.width,
                               s->pkt->data, s->pkt->size, s->scratch, s->scratch_size,
                               at, w, unit, channels, z, little, packed, index, rows, after);
}
static inline bool ff_sgi_publish_packet(uint64_t job, uint64_t size)
{
    SgiEncode *s = (SgiEncode *)(uintptr_t)job;
    av_freep(&s->scratch);
    s->pkt->size = size;
    *s->got = 1;
    return true;
}
static inline bool ff_sgi_discard_packet(uint64_t job)
{
    SgiEncode *s = (SgiEncode *)(uintptr_t)job;
    av_freep(&s->scratch);
    av_packet_unref(s->pkt);
    return true;
}
static int encode_frame(AVCodecContext *ctx, AVPacket *pkt, const AVFrame *frame, int *got)
{
    const SgiContext *options = ctx->priv_data;
    const AVPixFmtDescriptor *format = av_pix_fmt_desc_get(ctx->pix_fmt);
    const unsigned unit = format->comp[0].depth / 8;
    SgiEncode s = { .ctx = ctx, .frame = frame, .pkt = pkt, .got = got };
    uint64_t code;
    return vive_sgi_encode_frame((uintptr_t)&s,ctx->width,ctx->height,format->nb_components,unit,
                                 !(format->flags & AV_PIX_FMT_FLAG_BE),options->rle,AVERROR_INVALIDDATA,&code)
           ? (int)(int64_t)code : AVERROR_BUG;
}
