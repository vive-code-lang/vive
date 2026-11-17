/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define VIVE_PCX_ENCODER_HOST
#include VIVE_PCX_ENCODE_BODY
#include "pcx_view.h"
#include "libavcodec/internal.h"

typedef struct {
    AVCodecContext *ctx;
    AVPacket *packet;
    const AVFrame *frame;
    int *got;
    VivePlaneView image, palette;
} PcxEncoder;

static inline bool ff_vive_pcx_project_input(uint64_t job, uint64_t active, uint64_t height,
                                             uint64_t palette_bytes)
{
    PcxEncoder *s = (PcxEncoder *)(uintptr_t)job;
    return ff_vive_project_plane(&s->image, s->frame, 0, active, height, VIVE_PLANE_READ) &&
           (!palette_bytes || ff_vive_project_plane(&s->palette, s->frame, 1, palette_bytes, 1, VIVE_PLANE_READ));
}

static inline bool ff_vive_pcx_get_packet(uint64_t job, uint64_t capacity, uint64_t *code)
{
    PcxEncoder *s = (PcxEncoder *)(uintptr_t)job;
    /* FFmpeg clears the cached packet's padding before returning it. A grow
     * also frees the old allocation. Protect live input in either region. */
    AVCodecInternal *internal = s->ctx->internal;
    if (internal->byte_buffer) {
        size_t touched = FFMIN(capacity + AV_INPUT_BUFFER_PADDING_SIZE, internal->byte_buffer_size);
        if (!pcx_plane_disjoint(&s->image, internal->byte_buffer, touched) ||
            (s->palette.width && !pcx_plane_disjoint(&s->palette, internal->byte_buffer, touched)))
            return pcx_error(AVERROR_INVALIDDATA, code);
    }
    int ret = ff_alloc_packet(s->ctx, s->packet, capacity);
    return ret >= 0 || pcx_error(ret, code);
}

static inline bool ff_vive_pcx_packet_header(uint64_t job, uint64_t fmt, uint64_t w, uint64_t h,
                                             uint64_t bits, uint64_t planes, uint64_t pitch, uint64_t xdpi, uint64_t ydpi)
{
    PcxEncoder *s = (PcxEncoder *)(uintptr_t)job;
    AVPacket *pkt = s->packet;
    size_t owned = pkt->size + (size_t)AV_INPUT_BUFFER_PADDING_SIZE;
    return pcx_plane_disjoint(&s->image, pkt->data, owned) &&
           (!s->palette.width || pcx_plane_disjoint(&s->palette, pkt->data, owned)) &&
           vive_pcx_begin_image(pkt->data, pkt->size, fmt, w, h, bits, planes, pitch, xdpi, ydpi);
}

static inline bool ff_vive_pcx_pack_row(uint64_t job, uint64_t y, uint64_t at,
                                        uint64_t active, uint64_t pitch, uint64_t planes, uint64_t *written)
{
    PcxEncoder *s = (PcxEncoder *)(uintptr_t)job;
    AVPacket *pkt = s->packet;
    const VivePlaneView *v = &s->image;
    return y < v->rows && at <= pkt->size &&
           vive_pcx_pack_line(v->top + (int64_t)y * v->stride, v->width,
                              pkt->data + at, pkt->size - at, active, pitch, planes, written);
}

static inline bool ff_vive_pcx_packet_palette(uint64_t job, uint64_t fmt, uint64_t at, uint64_t *written)
{
    PcxEncoder *s = (PcxEncoder *)(uintptr_t)job;
    return vive_pcx_finish_palette(s->palette.top, s->palette.width, s->packet->data,
                                   s->packet->size, fmt, at, HAVE_BIGENDIAN, written);
}

static inline bool ff_vive_pcx_publish_packet(uint64_t job, uint64_t used)
{
    PcxEncoder *s = (PcxEncoder *)(uintptr_t)job;
    s->packet->size = used;
    *s->got = 1;
    return true;
}

static inline bool ff_vive_pcx_discard_packet(uint64_t job)
{
    PcxEncoder *s = (PcxEncoder *)(uintptr_t)job;
    av_packet_unref(s->packet);
    return true;
}

/* Translate the host's AVPixelFormat enum to the checked codec's format tags. */
static unsigned pcx_input_format(enum AVPixelFormat fmt)
{
    switch (fmt) {
    case AV_PIX_FMT_RGB8:      return 0;
    case AV_PIX_FMT_BGR8:      return 1;
    case AV_PIX_FMT_RGB4_BYTE: return 2;
    case AV_PIX_FMT_BGR4_BYTE: return 3;
    case AV_PIX_FMT_GRAY8:     return 4;
    case AV_PIX_FMT_RGB24:     return 5;
    case AV_PIX_FMT_PAL8:      return 6;
    case AV_PIX_FMT_MONOBLACK: return 7;
    default:                   return 8;
    }
}

static int pcx_encode_frame(AVCodecContext *ctx, AVPacket *pkt, const AVFrame *frame, int *got)
{
    PcxEncoder job = { .ctx = ctx, .packet = pkt, .frame = frame, .got = got };
    uint64_t code;
    return vive_pcx_encode_frame_checked((uintptr_t)&job, pcx_input_format(ctx->pix_fmt), ctx->width,
                                         ctx->height, ctx->sample_aspect_ratio.num, ctx->sample_aspect_ratio.den,
                                         AVERROR(EINVAL), AVERROR_INVALIDDATA, &code)
           ? (int)(int64_t)code : AVERROR_BUG;
}
