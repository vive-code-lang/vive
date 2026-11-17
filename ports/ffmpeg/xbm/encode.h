/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define VIVE_XBM_ENCODE
#include VIVE_XBM_ENCODE_BODY
#include "xbm_encoder_planes.h"
#include "libavcodec/internal.h"

typedef struct {
    AVCodecContext *ctx;
    AVPacket *packet;
    const AVFrame *frame;
    int *got;
} XbmEncode;

static inline bool ff_xbm_get_packet(uint64_t job, uint64_t capacity, uint64_t width, uint64_t h, uint64_t *err)
{
    XbmEncode *s = (void *)(uintptr_t)job;
    AVCodecInternal *internal = s->ctx->internal;
    AVPacket reserve = {.data = internal->byte_buffer};
    size_t span = FFMIN(capacity + AV_INPUT_BUFFER_PADDING_SIZE, internal->byte_buffer_size);
    int ret = ff_vive_bind_encoder_plane(s->frame, 0, width, h, &reserve, internal->byte_buffer ? span : 0,
                                         vive_xbm_readable);
    if (ret >= 0) ret = ff_alloc_packet(s->ctx, s->packet, capacity);
    if (ret >= 0) {
        ret = ff_vive_bind_encoder_plane(s->frame, 0, width, h, s->packet,
                                         (size_t)s->packet->size + AV_INPUT_BUFFER_PADDING_SIZE, vive_xbm_readable);
        if (ret >= 0) return true;
        av_packet_unref(s->packet);
    }
    *err = (int64_t)ret;
    return false;
}

static inline bool ff_xbm_header(uint64_t job, uint64_t w, uint64_t h, uint64_t *at)
{
    XbmEncode *s = (void *)(uintptr_t)job;
    return vive_xbm_write_header(s->packet->data, s->packet->size, w, h, at);
}

static inline bool ff_xbm_encode_row(uint64_t job, uint64_t y, uint64_t width, uint64_t at, uint64_t group,
                                     uint64_t room, uint64_t last, uint64_t *next, uint64_t *remaining)
{
    XbmEncode *s = (void *)(uintptr_t)job;
    return vive_xbm_write_row(s->frame->data[0] + (ptrdiff_t)y * s->frame->linesize[0], width,
                              s->packet->data, s->packet->size, at, group, room, last, next, remaining);
}

static inline bool ff_xbm_finish(uint64_t job, uint64_t at, uint64_t *size)
{
    AVPacket *pkt = ((XbmEncode *)(uintptr_t)job)->packet;
    return vive_xbm_write_end(pkt->data, pkt->size, at, size);
}

static inline bool ff_xbm_publish_packet(uint64_t job, uint64_t size)
{
    XbmEncode *s = (void *)(uintptr_t)job;
    s->packet->size = size;
    *s->got = 1;
    return true;
}

static inline bool ff_xbm_discard_packet(uint64_t job)
{
    av_packet_unref(((XbmEncode *)(uintptr_t)job)->packet);
    return true;
}

static int xbm_encode_frame(AVCodecContext *ctx, AVPacket *packet, const AVFrame *frame, int *got)
{
    XbmEncode s = { ctx, packet, frame, got };
    uint64_t code;
    return vive_xbm_encode_frame((uintptr_t)&s, ctx->width, ctx->height, AVERROR_INVALIDDATA, &code)
           ? (int)(int64_t)code : AVERROR_BUG;
}
