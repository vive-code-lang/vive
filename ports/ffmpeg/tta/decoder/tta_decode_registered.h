/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "tta_decode_exports.h"
#ifdef VIVE_TTA_TESTS
#include <stdlib.h>
#endif

typedef struct TTABuffers {
    uint8_t *words, *channels;
} TTABuffers;

typedef struct TTAContext {
    const AVClass *class;
    uint8_t *pass;
    unsigned channels, depth, frame, tail;
    uint64_t key;
    TTABuffers buffers;
} TTAContext;

typedef struct {
    TTAContext *context;
    TTABuffers pending;
    AVCodecContext *codec;
} TTASetup;

typedef struct {
    AVCodecContext *ctx;
    AVFrame *frame;
    const AVPacket *packet;
    int *got;
} TTAJob;

bool ff_vive_tta_words(uint64_t raw, uint64_t channels, uint64_t frame, uint64_t *status)
{
    TTASetup *job = (void *)(uintptr_t)raw;
    job->pending.words = av_calloc(frame, 4 * channels);
    *status = job->pending.words ? 0 : AVERROR(ENOMEM);
    return true;
}

bool ff_vive_tta_channels(uint64_t raw, uint64_t channels, uint64_t *status)
{
    TTASetup *job = (void *)(uintptr_t)raw;
    job->pending.channels = av_malloc_array(channels, 120);
    *status = job->pending.channels ? 0 : AVERROR(ENOMEM);
    return true;
}

bool ff_vive_tta_transfer(uint64_t raw)
{
    TTASetup *job = (void *)(uintptr_t)raw;
    job->context->buffers = job->pending;
    job->pending = (TTABuffers){ 0 };
    return true;
}

bool ff_vive_tta_release(uint64_t raw)
{
    TTASetup *job = (void *)(uintptr_t)raw;
    av_freep(&job->pending.words);
    av_freep(&job->pending.channels);
    return true;
}

bool ff_vive_tta_init_message(uint64_t raw, uint64_t reason)
{
    static const char *const messages[] = {
        NULL, "Wrong extradata present", "Invalid format",
        "Missing password for encrypted stream. Please use the -password option",
        "Invalid number of channels", "Invalid samplerate", "Invalid/unsupported sample format.",
        "sample_rate too large", "frame_length too large"
    };
    TTASetup *job = (void *)(uintptr_t)raw;
    av_log(job->codec, AV_LOG_ERROR, "%s\n", messages[reason]);
    return true;
}

bool ff_vive_tta_stream_info(uint64_t raw, uint64_t channels, uint64_t layout, uint64_t bits,
                             uint64_t rate, uint64_t depth)
{
    static const uint64_t masks[] = {
        0, AV_CH_LAYOUT_STEREO, AV_CH_LAYOUT_STEREO | AV_CH_LOW_FREQUENCY, AV_CH_LAYOUT_QUAD,
        0, AV_CH_LAYOUT_5POINT1_BACK, AV_CH_LAYOUT_5POINT1_BACK | AV_CH_BACK_CENTER, AV_CH_LAYOUT_7POINT1_WIDE
    };
    TTASetup *job = (void *)(uintptr_t)raw;
    AVCodecContext *ctx = job->codec;
    av_channel_layout_uninit(&ctx->ch_layout);
    if (layout)
        av_channel_layout_from_mask(&ctx->ch_layout, masks[layout]);
    else {
        ctx->ch_layout.order = AV_CHANNEL_ORDER_UNSPEC;
        ctx->ch_layout.nb_channels = channels;
    }
    ctx->bits_per_raw_sample = bits;
    ctx->sample_rate = (int)rate;
    job->context->channels = channels;
    job->context->depth = depth;
    return true;
}

bool ff_vive_tta_sample_format(uint64_t raw, uint64_t depth)
{
    static const enum AVSampleFormat formats[] = {
        AV_SAMPLE_FMT_NONE, AV_SAMPLE_FMT_U8, AV_SAMPLE_FMT_S16, AV_SAMPLE_FMT_S32
    };
    TTASetup *job = (void *)(uintptr_t)raw;
    job->codec->sample_fmt = formats[depth];
    return true;
}

bool ff_vive_tta_geometry(uint64_t raw, uint64_t format, uint64_t samples, uint64_t frame,
                          uint64_t tail, uint64_t total)
{
    TTASetup *job = (void *)(uintptr_t)raw;
    AVCodecContext *ctx = job->codec;
    av_log(ctx, AV_LOG_DEBUG, "format: %d chans: %d bps: %d rate: %d block: %d\n",
           (int)format, ctx->ch_layout.nb_channels, ctx->bits_per_coded_sample, ctx->sample_rate, ctx->block_align);
    av_log(ctx, AV_LOG_DEBUG, "data_length: %d frame_length: %d last: %d total: %d\n",
           (int)samples, (int)frame, (int)tail, (int)total);
    return true;
}

bool ff_vive_tta_install(uint64_t raw, uint64_t frame, uint64_t tail, uint64_t key)
{
    TTASetup *job = (void *)(uintptr_t)raw;
    job->context->frame = frame;
    job->context->tail = tail;
    job->context->key = key;
    return true;
}

static av_cold int tta_decode_init(AVCodecContext *ctx)
{
    TTAContext *s = ctx->priv_data;
    TTASetup job = { .context = s, .codec = ctx };
    uint64_t status;
    if (!vive_tta_decoder_open((uintptr_t)&job, ctx->extradata, ctx->extradata_size,
                               s->pass, s->pass ? strlen((const char *)s->pass) : 0, s->pass != NULL,
                               AVERROR_INVALIDDATA, AVERROR(EINVAL), AVERROR_EXTERNAL, &status))
        return AVERROR_EXTERNAL;
    return (int)(int64_t)status;
}

static av_cold int tta_decode_close(AVCodecContext *ctx)
{
    TTAContext *s = ctx->priv_data;
    TTASetup job = { s, s->buffers };
    uint64_t status;
    s->buffers = (TTABuffers){ 0 };
    return vive_tta_close_buffers((uintptr_t)&job, &status) ? (int)(int64_t)status : AVERROR_EXTERNAL;
}

static bool tta_span(const AVBufferRef *ref, const uint8_t *data, size_t bytes)
{
    if (!ref) return !bytes || data;
    uintptr_t start = (uintptr_t)data, base = (uintptr_t)ref->data;
    return start >= base && start - base <= ref->size && bytes <= ref->size - (start - base);
}

bool ff_vive_tta_allocate(uint64_t raw, uint64_t samples, uint64_t *status)
{
    TTAJob *job = (void *)(uintptr_t)raw;
    job->frame->nb_samples = samples;
    *status = ff_thread_get_buffer(job->ctx, job->frame, 0);
    return true;
}

bool ff_vive_tta_fill(uint64_t raw, uint64_t *samples, uint64_t *status, uint64_t *retain)
{
    TTAJob *job = (void *)(uintptr_t)raw;
    TTAContext *s = job->ctx->priv_data;
    AVFrame *frame = job->frame;
    const AVPacket *pkt = job->packet;
    const size_t count = (size_t)s->frame * s->channels;
    const size_t wide = count * 4;
    size_t capacity = count * (s->depth == 3 ? 4 : s->depth);
    const AVBufferRef *owner = av_frame_get_plane_buffer(frame, 0);
    int failure = AVERROR_INVALIDDATA;
    if (!owner || !tta_span(owner, frame->data[0], capacity)) {
        *samples = *retain = 0;
        *status = failure;
        return true;
    }
#ifdef VIVE_TTA_TESTS
    if (getenv("VIVE_TTA_NARROW") && capacity) {
        failure = AVERROR_EXTERNAL;
        capacity--;
    }
#endif
    return vive_tta_decode_plane(pkt->data, pkt->size, s->buffers.channels, s->channels * 120,
                                 s->buffers.words, s->buffers.words ? wide : 0,
                                 frame->data[0], capacity, s->channels, s->depth, s->frame,
                                 s->tail, s->key, HAVE_BIGENDIAN, failure, AVERROR_INVALIDDATA,
                                 samples, status, retain);
}

bool ff_vive_tta_publish(uint64_t raw, uint64_t samples)
{
    TTAJob *job = (void *)(uintptr_t)raw;
    job->frame->nb_samples = samples;
    *job->got = 1;
    return true;
}

bool ff_vive_tta_discard(uint64_t raw)
{
    TTAJob *job = (void *)(uintptr_t)raw;
    av_frame_unref(job->frame);
    return true;
}

static int tta_decode_frame(AVCodecContext *ctx, AVFrame *frame, int *got, AVPacket *pkt)
{
    TTAContext *s = ctx->priv_data;
    TTAJob job = { ctx, frame, pkt, got };
    uint64_t status, warning;
    *got = 0;
    if (!pkt->data || !tta_span(pkt->buf, pkt->data, pkt->size)) return AVERROR_INVALIDDATA;
    if (!vive_tta_receive((uintptr_t)&job, pkt->data, pkt->size, s->frame,
                          !!(ctx->err_recognition & AV_EF_CRCCHECK), !!(ctx->err_recognition & AV_EF_EXPLODE),
                          AVERROR_INVALIDDATA, AVERROR_EXTERNAL, &status, &warning))
        return AVERROR_EXTERNAL;
    if (warning) av_log(ctx, AV_LOG_ERROR, "CRC error\n");
    return (int)(int64_t)status;
}
