/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define VIVE_XBM_DECODE
#include VIVE_XBM_DECODE_BODY
#include "xbm_decoder_planes.h"
#include <limits.h>

typedef struct {
    AVCodecContext *ctx;
    AVFrame *frame;
    AVPacket *packet;
    size_t readable;
    int *got;
} XbmDecode;

static inline bool ff_xbm_dimensions(uint64_t job, uint64_t w, uint64_t h, uint64_t *err)
{
    XbmDecode *s = (void *)(uintptr_t)job;
    int ret = ff_set_dimensions(s->ctx, (int32_t)w, (int32_t)h);
    if (ret >= 0) return true;
    *err = (int64_t)ret;
    return false;
}

static inline bool ff_xbm_get_frame(uint64_t job, uint64_t *err)
{
    XbmDecode *s = (void *)(uintptr_t)job;
    int ret = ff_get_buffer(s->ctx, s->frame, 0);
    if (ret >= 0) return true;
    *err = (int64_t)ret;
    return false;
}

static inline bool ff_xbm_output(uint64_t job, uint64_t width, uint64_t h)
{
    XbmDecode *s = (void *)(uintptr_t)job;
    uint64_t low, step;
    return ff_vive_bind_decoder_plane(s->frame, 0, s->packet, s->readable, width, h, vive_xbm_writable,
                                      &low, &step) >= 0 && (h == 1 || width <= step);
}

static inline bool ff_xbm_decode_row(uint64_t job, uint64_t y, uint64_t width, uint64_t at,
                                     uint64_t *next, uint64_t *valid)
{
    XbmDecode *s = (void *)(uintptr_t)job;
    return vive_xbm_read_row(s->packet->data, s->packet->size,
                             s->frame->data[0] + (ptrdiff_t)y * s->frame->linesize[0], width, at, next, valid);
}

static inline bool ff_xbm_invalid_byte(uint64_t job, uint64_t at)
{
    XbmDecode *s = (void *)(uintptr_t)job;
    int size = FFMIN(8, s->packet->size - at);
    av_log(s->ctx, AV_LOG_ERROR, "Unexpected data at %.*s.\n", size, s->packet->data + at);
    return true;
}

static inline bool ff_xbm_publish_frame(uint64_t job)
{
    XbmDecode *s = (void *)(uintptr_t)job;
    *s->got = 1;
    return true;
}

static inline bool ff_xbm_discard_frame(uint64_t job)
{
    XbmDecode *s = (void *)(uintptr_t)job;
    av_frame_unref(s->frame);
    return true;
}

static int xbm_decode_frame(AVCodecContext *ctx, AVFrame *frame, int *got, AVPacket *packet)
{
    const size_t available = ff_vive_packet_available(packet);
    XbmDecode s = {ctx, frame, packet, ff_vive_decoder_packet_readable(packet, available), got};
    uint64_t code;
    ctx->pix_fmt = AV_PIX_FMT_MONOWHITE;
    if ((size_t)packet->size > available)
        return AVERROR_INVALIDDATA;
    return vive_xbm_decode_frame((uintptr_t)&s, packet->data, packet->size, LONG_MAX,
                                 ctx->skip_frame >= AVDISCARD_ALL, AVERROR_INVALIDDATA, &code)
           ? (int)(int64_t)code : AVERROR_BUG;
}
