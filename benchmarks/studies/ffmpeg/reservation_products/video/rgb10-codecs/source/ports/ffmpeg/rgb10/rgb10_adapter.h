/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/buffer_internal.h"
#include <overlap_view.h>
#ifdef VIVE_RGB10_LOCAL
#include VIVE_RGB10_LOCAL
#else
#include <rgb10.h>
#endif

typedef struct Rgb10Span {
    uint8_t *data;
    size_t size;
} Rgb10Span;

static unsigned rgb10_kind(enum AVCodecID id)
{
    return id == AV_CODEC_ID_R210 ? 0 : id == AV_CODEC_ID_R10K ? 1 : 2;
}

static size_t rgb10_packet_bytes(const AVPacket *packet)
{
    if (!packet->buf)
        return packet->size;
    size_t at = (uintptr_t)packet->data - (uintptr_t)packet->buf->data;
    return at <= packet->buf->size ? FFMIN((size_t)packet->size, packet->buf->size - at) : 0;
}

static bool rgb10_plane(const AVFrame *f, unsigned index, uint64_t y, size_t active,
                        bool writing, Rgb10Span *span)
{
    uint64_t address;
    if (!vive_rgb10_plane_offset((uintptr_t)f->data[index], UINTPTR_MAX, (int64_t)f->linesize[index], y, &address))
        return false;
    *span = (Rgb10Span){0};
    for (unsigned i = 0; i < AV_NUM_DATA_POINTERS + f->nb_extended_buf; ++i) {
        const AVBufferRef *owner = i < AV_NUM_DATA_POINTERS ? f->buf[i] : f->extended_buf[i - AV_NUM_DATA_POINTERS];
        if (!owner || (writing && (owner->buffer->flags & AV_BUFFER_FLAG_READONLY)))
            continue;
        size_t offset = (uintptr_t)address - (uintptr_t)owner->data;
        if (offset >= owner->size)
            continue;
        size_t size = FFMIN(active, owner->size - offset);
        if (size > span->size) {
            span->data = owner->data + offset;
            span->size = size;
            if (size == active)
                break;
        }
    }
    return span->size != 0;
}

static bool rgb10_overlap(Rgb10Span a, Rgb10Span b)
{
    return ff_vive_overlap_view(a.data, a.size, b.data, b.size).shared != 0;
}

#ifdef VIVE_RGB10_DECODER
typedef struct Rgb10Decode {
    AVCodecContext *ctx;
    AVFrame *out;
    AVPacket *packet;
} Rgb10Decode;

bool ff_vive_rgb10_get_frame(uint64_t job, uint64_t *status)
{
    Rgb10Decode *j = (void *)(uintptr_t)job;
    *status = (int64_t)ff_get_buffer(j->ctx, j->out, 0);
    return true;
}

bool ff_vive_rgb10_short_packet(uint64_t job)
{
    Rgb10Decode *j = (void *)(uintptr_t)job;
    av_log(j->ctx, AV_LOG_ERROR, "packet too small\n");
    return true;
}

bool ff_vive_rgb10_decode_row(uint64_t job, uint64_t y, uint64_t pitch, uint64_t wire,
                              uint64_t rs, uint64_t gs, uint64_t bs)
{
    Rgb10Decode *j = (void *)(uintptr_t)job;
    const size_t w = j->ctx->width;
    Rgb10Span src = {j->packet->data + y * pitch, 4 * w}, p[3];
    bool whole = true;
    for (int i = 0; i < 3; ++i) {
        if (!rgb10_plane(j->out, i, y, 2 * w, true, &p[i]))
            return false;
        whole &= p[i].size == 2 * w && !rgb10_overlap(src, p[i]);
        for (int k = 0; k < i; ++k)
            whole &= !rgb10_overlap(p[k], p[i]);
    }
    if (whole)
        return vive_rgb10_decode_row(src.data, src.size, p[2].data, p[2].size, p[0].data,
                                     p[0].size, p[1].data, p[1].size, w, wire, AV_HAVE_BIGENDIAN, rs, gs, bs);

    /* The native decoder reads a word, then stores R, G and B in that order.
     * One-sample loans preserve that order for physically intersecting views. */
    for (size_t x = 0; x < w; ++x) {
        uint8_t r[2], g[2], b[2];
        if (!vive_rgb10_decode_row(src.data + 4*x, 4, r, 2, g, 2, b, 2, 1, wire, AV_HAVE_BIGENDIAN, rs, gs, bs) ||
            !vive_rgb10_copy_sample(r, 2, 0, p[2].data, p[2].size, 2*x) ||
            !vive_rgb10_copy_sample(g, 2, 0, p[0].data, p[0].size, 2*x) ||
            !vive_rgb10_copy_sample(b, 2, 0, p[1].data, p[1].size, 2*x))
            return false;
    }
    return true;
}

static int decode_frame(AVCodecContext *ctx, AVFrame *frame, int *got, AVPacket *packet)
{
    Rgb10Decode j = {ctx, frame, packet};
    uint64_t result;
    if (!vive_rgb10_decode_frame((uintptr_t)&j, ctx->width, ctx->height, rgb10_kind(ctx->codec_id),
                                 ctx->codec_tag, ctx->extradata, ctx->extradata_size, packet->size,
                                 rgb10_packet_bytes(packet), (int64_t)AVERROR_INVALIDDATA, &result))
        return AVERROR_INVALIDDATA;
    if ((int64_t)result >= 0)
        *got = 1;
    return (int)result;
}
#else
typedef struct Rgb10Encode {
    AVCodecContext *ctx;
    AVPacket *packet;
    const AVFrame *frame;
    unsigned kind;
} Rgb10Encode;

bool ff_vive_rgb10_get_packet(uint64_t job, uint64_t size, uint64_t *status)
{
    Rgb10Encode *j = (void *)(uintptr_t)job;
    AVPacket *pkt = j->packet;
    int ret = ff_alloc_encode_buffer(j->ctx, pkt, size, 0);
    if (ret >= 0 && (pkt->size != size || (pkt->buf->buffer->flags & AV_BUFFER_FLAG_READONLY) ||
        !vive_encode_packet_padding(pkt->buf->data, pkt->buf->size,
                                    (uintptr_t)pkt->data - (uintptr_t)pkt->buf->data,
                                    size, AV_INPUT_BUFFER_PADDING_SIZE))) {
        av_packet_unref(pkt);
        ret = AVERROR_INVALIDDATA;
    }
    *status = (int64_t)ret;
    return true;
}

bool ff_vive_rgb10_encode_row(uint64_t job, uint64_t y, uint64_t pitch)
{
    Rgb10Encode *j = (void *)(uintptr_t)job;
    const size_t w = j->ctx->width, cap = rgb10_packet_bytes(j->packet), offset = y * pitch;
    if (offset > cap)
        return false;
    Rgb10Span dst = {j->packet->data + offset, FFMIN(pitch, cap - offset)}, p[3];
    bool whole = dst.size >= 4*w;
    for (int i = 0; i < 3; ++i) {
        if (!rgb10_plane(j->frame, i, y, 2*w, false, &p[i]))
            return false;
        whole &= p[i].size == 2*w && !rgb10_overlap(p[i], dst);
    }
    if (whole) {
        if (!vive_rgb10_encode_row(p[2].data, p[2].size, p[0].data, p[0].size,
                                   p[1].data, p[1].size, dst.data, dst.size, w, j->kind, AV_HAVE_BIGENDIAN))
            return false;
    } else {
        for (size_t x = 0; x < w; ++x) {
            uint8_t r[2], g[2], b[2];
            if (!vive_rgb10_copy_sample(p[2].data, p[2].size, 2*x, r, 2, 0) ||
                !vive_rgb10_copy_sample(p[0].data, p[0].size, 2*x, g, 2, 0) ||
                !vive_rgb10_copy_sample(p[1].data, p[1].size, 2*x, b, 2, 0) ||
                dst.size < 4*x + 4 ||
                !vive_rgb10_encode_row(r, 2, g, 2, b, 2, dst.data+4*x, 4, 1, j->kind, AV_HAVE_BIGENDIAN))
                return false;
        }
    }
    return dst.size == pitch && vive_encode_packet_padding(dst.data, dst.size, 0, 4*w, pitch - 4*w);
}

static av_cold int encode_init(AVCodecContext *ctx)
{
    ctx->bits_per_coded_sample = 32;
    if (ctx->width > 0) {
        uint64_t pitch, size;
        if (!vive_rgb10_geometry(ctx->width, 1, ctx->codec_id == AV_CODEC_ID_R10K, &pitch, &size))
            return AVERROR(EINVAL);
        ctx->bit_rate = av_rescale(ff_guess_coded_bitrate(ctx), pitch / 4, ctx->width);
    }
    return 0;
}

static int encode_frame(AVCodecContext *ctx, AVPacket *packet, const AVFrame *frame, int *got)
{
    Rgb10Encode j = {ctx, packet, frame, rgb10_kind(ctx->codec_id)};
    uint64_t result;
    if (!vive_rgb10_encode_frame((uintptr_t)&j, ctx->width, ctx->height, j.kind,
                                 (int64_t)AVERROR_INVALIDDATA, &result))
        return AVERROR_INVALIDDATA;
    if (!(int)result)
        *got = 1;
    return (int)result;
}
#endif
