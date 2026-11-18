/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_RA144_DECODER_LOCAL
#include VIVE_RA144_DECODER_LOCAL
#else
#include "ra144_decoder_exports.h"
#endif

typedef struct RA144Context {
    uint8_t state[444];
} RA144Context;

typedef struct RA144DecodeJob {
    AVCodecContext *ctx;
    AVFrame *frame;
    const AVPacket *packet;
} RA144DecodeJob;

bool ff_vive_ra144_decoder_note(uint64_t handle, uint64_t event, uint64_t size)
{
    RA144DecodeJob *job = (RA144DecodeJob *)(uintptr_t)handle;
    if (event)
        av_log(job->ctx, AV_LOG_ERROR, "Overflow. Broken sample?\n");
    else
        av_log(job->ctx, AV_LOG_ERROR, "Frame too small (%d bytes). Truncated file?\n", (int)size);
    return true;
}

bool ff_vive_ra144_decoder_frame(uint64_t handle, uint64_t samples, uint64_t *status)
{
    RA144DecodeJob *job = (RA144DecodeJob *)(uintptr_t)handle;
    RA144Context *s = job->ctx->priv_data;
    uint8_t coefs[80], rms[16], refl[40], scratch[160];
    job->frame->nb_samples = samples;
    *status = ff_get_buffer(job->ctx, job->frame, 0);
    if (*status)
        return true;
    if (!vive_ra144_samples(handle, job->packet->data, job->packet->size, s->state, sizeof(s->state),
                            coefs, sizeof(coefs), rms, sizeof(rms), refl, sizeof(refl), scratch, sizeof(scratch),
                            job->frame->data[0], job->frame->linesize[0], HAVE_BIGENDIAN, CONFIG_FTRAPV))
        *status = AVERROR_INVALIDDATA;
    return true;
}

static av_cold int ra144_decode_init(AVCodecContext *ctx)
{
    av_channel_layout_uninit(&ctx->ch_layout);
    ctx->ch_layout = (AVChannelLayout)AV_CHANNEL_LAYOUT_MONO;
    ctx->sample_fmt = AV_SAMPLE_FMT_S16;
    return 0;
}

static int ra144_decode_frame(AVCodecContext *ctx, AVFrame *frame, int *got, AVPacket *packet)
{
    RA144DecodeJob job = { ctx, frame, packet };
    uint64_t status, produced;
    if (!vive_ra144_receive((uintptr_t)&job, packet->size, AVERROR_INVALIDDATA, &status, &produced))
        return AVERROR_INVALIDDATA;
    *got = produced;
    return (int)status;
}
