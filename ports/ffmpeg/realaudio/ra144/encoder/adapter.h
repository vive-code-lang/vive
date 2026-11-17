/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_RA144_ENCODER_LOCAL
#include VIVE_RA144_ENCODER_LOCAL
#else
#include "ra144_encoder_exports.h"
#endif
#include "libavcodec/audio_frame_queue.h"
#include "libavcodec/lpc.h"
#include "lpc_arithmetic.h"
#include "vive_celp/arithmetic.h"

typedef struct RA144Context {
    LPCContext lpc;
    AudioFrameQueue times;
    uint8_t state[444], held[320];
    unsigned arithmetic;
    int drained;
} RA144Context;

typedef struct RA144EncodeJob {
    AVCodecContext *ctx;
    AVPacket *packet;
    const AVFrame *frame;
} RA144EncodeJob;

static av_cold int ra144_encode_init(AVCodecContext *ctx)
{
    RA144Context *s = ctx->priv_data;
    ctx->frame_size = ctx->initial_padding = 160;
    ctx->bit_rate = 8000;
    int ret = ff_lpc_init(&s->lpc, ctx->frame_size, 10, FF_LPC_TYPE_LEVINSON);
    if (ret < 0)
        return ret;
    s->arithmetic = vive_lpc_arithmetic(10);
    ff_af_queue_init(ctx, &s->times);
    return 0;
}

static av_cold int ra144_encode_close(AVCodecContext *ctx)
{
    RA144Context *s = ctx->priv_data;
    ff_lpc_end(&s->lpc);
    ff_af_queue_close(&s->times);
    return 0;
}

bool ff_vive_ra144_encoder_allocate(uint64_t handle, uint64_t size, uint64_t *status)
{
    RA144EncodeJob *job = (RA144EncodeJob *)(uintptr_t)handle;
    *status = ff_get_encode_buffer(job->ctx, job->packet, size, 0);
    return true;
}

bool ff_vive_ra144_encoder_analyze(uint64_t handle, uint64_t *status)
{
    RA144EncodeJob *job = (RA144EncodeJob *)(uintptr_t)handle;
    RA144Context *s = job->ctx->priv_data;
    const uint8_t *pcm = job->frame ? job->frame->data[0] : NULL;
    int count = job->frame ? job->frame->nb_samples : 0;
    uint8_t scratch[1960];
    uint64_t warnings;
    bool ok = vive_ra144_encode(s->state, sizeof(s->state), s->held, sizeof(s->held),
            pcm, count * sizeof(int16_t), job->packet->data, job->packet->size,
            (uint8_t *)s->lpc.lls_models, sizeof(s->lpc.lls_models),
            (uint8_t *)s->lpc.windowed_samples, s->lpc.blocksize * sizeof(double),
            scratch, sizeof(scratch), count, HAVE_BIGENDIAN, s->arithmetic,
            VIVE_CELP_BLOCK_SCHEDULE, CONFIG_FTRAPV, &warnings);
    if (ok)
        for (; warnings; warnings >>= 1)
            if (warnings & 1)
                av_log(job->ctx, AV_LOG_ERROR, "Overflow. Broken sample?\n");
    *status = ok ? 0 : AVERROR_INVALIDDATA;
    return true;
}

bool ff_vive_ra144_encoder_append(uint64_t handle, uint64_t *status)
{
    RA144EncodeJob *job = (RA144EncodeJob *)(uintptr_t)handle;
    RA144Context *s = job->ctx->priv_data;
    *status = ff_af_queue_add(&s->times, job->frame);
    return true;
}

bool ff_vive_ra144_encoder_remove(uint64_t handle, uint64_t count)
{
    RA144EncodeJob *job = (RA144EncodeJob *)(uintptr_t)handle;
    RA144Context *s = job->ctx->priv_data;
    ff_af_queue_remove(&s->times, count, &job->packet->pts, &job->packet->duration);
    return true;
}

static int ra144_encode_frame(AVCodecContext *ctx, AVPacket *pkt, const AVFrame *frame, int *got)
{
    RA144Context *s = ctx->priv_data;
    RA144EncodeJob job = {ctx, pkt, frame};
    uint64_t status, produced, last;
    if (!vive_ra144_submit((uintptr_t)&job, s->drained, !!frame, &status, &produced, &last))
        return AVERROR_INVALIDDATA;
    s->drained = last;
    *got = produced;
    return (int)status;
}
