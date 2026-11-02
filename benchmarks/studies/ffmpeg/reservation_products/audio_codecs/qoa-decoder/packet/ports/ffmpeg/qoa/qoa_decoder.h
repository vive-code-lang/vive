/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_qoa.h>

typedef struct {
    AVCodecContext *ctx;
    AVFrame *frame;
    AVPacket *packet;
    int *got, result;
} QoaDecoder;

static bool qoa_buffer_contains(const AVBufferRef *buf, const uint8_t *start, size_t count)
{
    uintptr_t at = (uintptr_t)start - (uintptr_t)buf->data;
    return at <= buf->size && count <= buf->size - at;
}

bool ff_vive_qoa_acquire(uint64_t owner, uint64_t channels, uint64_t rate, uint64_t count)
{
    QoaDecoder *s = (QoaDecoder *)(uintptr_t)owner;
    AVCodecContext *ctx = s->ctx;
    AVFrame *frame = s->frame;
    if (channels != ctx->ch_layout.nb_channels) {
        av_channel_layout_uninit(&ctx->ch_layout);
        av_channel_layout_default(&ctx->ch_layout, channels);
        int ret = av_channel_layout_copy(&frame->ch_layout, &ctx->ch_layout);
        if (ret < 0) {
            s->result = ret;
            return false;
        }
    }
    frame->sample_rate = ctx->sample_rate = rate;
    frame->nb_samples = count;
    int ret = ff_get_buffer(ctx, frame, 0);
    if (ret < 0)
        s->result = ret;
    return ret >= 0;
}

bool ff_vive_qoa_reconstruct(uint64_t owner, uint64_t channels, uint64_t count, uint64_t size)
{
    QoaDecoder *s = (QoaDecoder *)(uintptr_t)owner;
    uint8_t *pcm = s->frame->data[0];
    AVBufferRef *buf = av_frame_get_plane_buffer(s->frame, 0);
    size_t out = channels * count * sizeof(int16_t);
    if (!buf || !av_buffer_is_writable(buf) || !qoa_buffer_contains(buf, pcm, out))
        return false;
    uintptr_t a = (uintptr_t)pcm, b = (uintptr_t)s->packet->data;
    if (a <= b ? b - a < out : a - b < s->packet->size)
        return false;
    return vive_qoa_samples(s->packet->data, size, pcm, out, channels, count, HAVE_BIGENDIAN);
}

bool ff_vive_qoa_publish_frame(uint64_t owner)
{
    QoaDecoder *s = (QoaDecoder *)(uintptr_t)owner;
    *s->got = 1;
    return true;
}

bool ff_vive_qoa_discard_frame(uint64_t owner)
{
    QoaDecoder *s = (QoaDecoder *)(uintptr_t)owner;
    av_frame_unref(s->frame);
    return true;
}

static av_cold int qoa_decode_init(AVCodecContext *ctx)
{
    ctx->sample_fmt = AV_SAMPLE_FMT_S16;
    return 0;
}

static int qoa_decode_frame(AVCodecContext *ctx, AVFrame *frame, int *got, AVPacket *packet)
{
    if (packet->buf && !qoa_buffer_contains(packet->buf, packet->data, packet->size))
        return AVERROR_INVALIDDATA;
    QoaDecoder job = { .ctx = ctx, .frame = frame, .packet = packet, .got = got,
                       .result = AVERROR_INVALIDDATA };
    return vive_qoa_decode_frame((uintptr_t)&job, packet->data, packet->size) ? packet->size : job.result;
}
