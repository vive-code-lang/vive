/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "tta_encode_exports.h"
#include "libavcodec/internal.h"
#ifdef VIVE_TTA_ENCODER_TESTS
#include <stdlib.h>
#endif

typedef struct {
    uint8_t *channels;
    unsigned depth;
} TTAEncContext;

typedef struct {
    TTAEncContext *context;
    uint8_t *pending;
    AVCodecContext *codec;
} TTAChannelJob;

typedef struct {
    AVCodecContext *ctx;
    const AVFrame *frame;
    AVPacket *packet;
    int *got;
} TTAEncodeJob;

bool ff_vive_tta_enc_channels(uint64_t raw, uint64_t channels, uint64_t *status)
{
    TTAChannelJob *job = (void *)(uintptr_t)raw;
    job->pending = av_malloc_array(channels, 120);
    *status = job->pending ? 0 : AVERROR(ENOMEM);
    return true;
}

bool ff_vive_tta_enc_save(uint64_t raw)
{
    TTAChannelJob *job = (void *)(uintptr_t)raw;
    job->context->channels = job->pending;
    job->pending = NULL;
    return true;
}

bool ff_vive_tta_enc_free(uint64_t raw)
{
    TTAChannelJob *job = (void *)(uintptr_t)raw;
    av_freep(&job->pending);
    return true;
}

bool ff_vive_tta_enc_precision(uint64_t raw)
{
    TTAChannelJob *job = (void *)(uintptr_t)raw;
    av_log(job->codec, AV_LOG_WARNING, "encoding as 24 bits-per-sample\n");
    return true;
}

bool ff_vive_tta_enc_configure(uint64_t raw, uint64_t depth, uint64_t frame)
{
    TTAChannelJob *job = (void *)(uintptr_t)raw;
    job->codec->bits_per_raw_sample = 8 * depth;
    job->codec->frame_size = frame;
    job->context->depth = depth;
    return true;
}

static av_cold int tta_encode_init(AVCodecContext *ctx)
{
    TTAChannelJob job = { .context = ctx->priv_data, .codec = ctx };
    uint64_t status;
    if (!vive_tta_encoder_start((uintptr_t)&job, ctx->sample_fmt, ctx->sample_rate,
                                ctx->ch_layout.nb_channels, ctx->bits_per_raw_sample, AVERROR(EINVAL), &status))
        return AVERROR_EXTERNAL;
    return (int)(int64_t)status;
}

static av_cold int tta_encode_close(AVCodecContext *ctx)
{
    TTAEncContext *s = ctx->priv_data;
    TTAChannelJob job = { s, s->channels };
    uint64_t status;
    s->channels = NULL;
    return vive_tta_encoder_close((uintptr_t)&job, &status) ? (int)(int64_t)status : AVERROR_EXTERNAL;
}

bool ff_vive_tta_enc_alloc(uint64_t raw, uint64_t size, uint64_t *status)
{
    TTAEncodeJob *job = (void *)(uintptr_t)raw;
    *status = ff_alloc_packet(job->ctx, job->packet, size);
    return true;
}

static bool tta_input_span(const AVBufferRef *ref, const uint8_t *data, size_t size)
{
    if (!ref) return !size || data;
    uintptr_t at = (uintptr_t)data, base = (uintptr_t)ref->data;
    return at >= base && at-base <= ref->size && size <= ref->size-(at-base);
}

bool ff_vive_tta_enc_fill(uint64_t raw, uint64_t *written, uint64_t *retry, uint64_t *status)
{
    TTAEncodeJob *job = (void *)(uintptr_t)raw;
    AVCodecContext *ctx = job->ctx;
    TTAEncContext *s = ctx->priv_data;
    const AVFrame *f = job->frame;
    AVPacket *p = job->packet;
    uint64_t channels = ctx->ch_layout.nb_channels;
    size_t input = (uint64_t)f->nb_samples * channels * (s->depth == 3 ? 4 : s->depth);
    const AVBufferRef *owner = av_frame_get_plane_buffer(f, 0);
    *written = *retry = 0;
    *status = AVERROR_INVALIDDATA;
    if (!tta_input_span(owner, f->data[0], input) || p->data != ctx->internal->byte_buffer ||
        p->size < 0 || (unsigned)p->size > ctx->internal->byte_buffer_size)
        return true;
#ifdef VIVE_TTA_ENCODER_TESTS
    if (input && getenv("VIVE_TTA_ENC_NARROW")) input--;
#endif
    *status = vive_tta_pack(f->data[0], input, s->channels, channels * 120, p->data, p->size,
                            channels, s->depth, f->nb_samples, HAVE_BIGENDIAN, written, retry)
            ? 0 : AVERROR_EXTERNAL;
    return true;
}

bool ff_vive_tta_enc_publish(uint64_t raw, uint64_t written)
{
    TTAEncodeJob *job = (void *)(uintptr_t)raw;
    job->packet->size = written;
    *job->got = 1;
    return true;
}

bool ff_vive_tta_enc_discard(uint64_t raw)
{
    TTAEncodeJob *job = (void *)(uintptr_t)raw;
    av_packet_unref(job->packet);
    return true;
}

static int tta_encode_frame(AVCodecContext *ctx, AVPacket *packet, const AVFrame *frame, int *got)
{
    TTAEncodeJob job = { ctx, frame, packet, got };
    TTAEncContext *s = ctx->priv_data;
    uint64_t status;
    *got = 0;
    return vive_tta_send((uintptr_t)&job, frame->nb_samples, ctx->ch_layout.nb_channels, s->depth,
                         AVERROR(EINVAL), AVERROR(ENOMEM), AVERROR_EXTERNAL, &status)
           ? (int)(int64_t)status : AVERROR_EXTERNAL;
}
