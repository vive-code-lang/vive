/* SPDX-License-Identifier: LGPL-2.1-or-later
 * Adapted from FFmpeg libavcodec/bsf/pcm_rechunk.c, Copyright (c) 2020 Marton Balint. */
#ifndef VIVE_PCM_RECHUNK_ROOTS
#define VIVE_PCM_RECHUNK_ROOTS <rechunk_vive.h>
#endif
#include VIVE_PCM_RECHUNK_ROOTS

typedef struct RechunkJob {
    AVBSFContext *ctx;
    PCMContext *s;
    AVPacket *output;
} RechunkJob;

static RechunkJob *rechunk_job(uint64_t raw)
{
    return (RechunkJob *)(uintptr_t)raw;
}

bool ff_vive_rechunk_sizes(uint64_t raw, uint64_t *input, uint64_t *staged)
{
    PCMContext *s = rechunk_job(raw)->s;
    *input = s->in_pkt->size;
    *staged = s->out_pkt->size;
    return true;
}

static bool rechunk_status(int ret, uint64_t *status)
{
    if (ret < 0)
        *status = ret;
    return ret >= 0;
}

bool ff_vive_rechunk_allocate(uint64_t raw, uint64_t size, uint64_t *handle, uint64_t *status)
{
    AVPacket *pkt = rechunk_job(raw)->s->out_pkt;
    int ret = av_new_packet(pkt, size);
    if (ret >= 0)
        *handle = (uintptr_t)pkt;
    return rechunk_status(ret, status);
}

bool ff_vive_rechunk_properties(uint64_t raw, uint64_t handle, uint64_t *status)
{
    return rechunk_status(av_packet_copy_props((AVPacket *)(uintptr_t)handle,
                                               rechunk_job(raw)->s->in_pkt), status);
}

bool ff_vive_rechunk_empty(uint64_t handle)
{
    ((AVPacket *)(uintptr_t)handle)->size = 0;
    return true;
}

bool ff_vive_rechunk_unref(uint64_t handle)
{
    av_packet_unref((AVPacket *)(uintptr_t)handle);
    return true;
}

bool ff_vive_rechunk_append(uint64_t raw, uint64_t count)
{
    PCMContext *s = rechunk_job(raw)->s;
    memcpy(s->out_pkt->data + s->out_pkt->size, s->in_pkt->data, count);
    s->out_pkt->size += count;
    return true;
}

bool ff_vive_rechunk_drain(uint64_t raw, uint64_t count, uint64_t samples)
{
    AVPacket *pkt = rechunk_job(raw)->s->in_pkt;
    uint64_t pts, dts;
    if (!vive_rechunk_advance(pkt->pts, pkt->dts, samples, &pts, &dts))
        return false;
    pkt->size -= count;
    pkt->data += count;
    pkt->pts = pts;
    pkt->dts = dts;
    return true;
}

bool ff_vive_rechunk_unref_input(uint64_t raw)
{
    av_packet_unref(rechunk_job(raw)->s->in_pkt);
    return true;
}

bool ff_vive_rechunk_fetch(uint64_t raw, uint64_t *status)
{
    RechunkJob *job = rechunk_job(raw);
    return rechunk_status(ff_bsf_get_packet_ref(job->ctx, job->s->in_pkt), status);
}

bool ff_vive_rechunk_rescale(uint64_t raw)
{
    RechunkJob *job = rechunk_job(raw);
    av_packet_rescale_ts(job->s->in_pkt, job->ctx->time_base_in, job->ctx->time_base_out);
    return true;
}

bool ff_vive_rechunk_ref(uint64_t raw, uint64_t count, uint64_t *status)
{
    RechunkJob *job = rechunk_job(raw);
    int ret = av_packet_ref(job->output, job->s->in_pkt);
    if (ret >= 0)
        job->output->size = count;
    return rechunk_status(ret, status);
}

bool ff_vive_rechunk_move_input(uint64_t raw)
{
    RechunkJob *job = rechunk_job(raw);
    av_packet_move_ref(job->output, job->s->in_pkt);
    return true;
}

bool ff_vive_rechunk_move_staged(uint64_t raw)
{
    RechunkJob *job = rechunk_job(raw);
    av_packet_move_ref(job->output, job->s->out_pkt);
    return true;
}

bool ff_vive_rechunk_pad(uint64_t raw, uint64_t target, uint64_t value)
{
    AVPacket *pkt = rechunk_job(raw)->s->out_pkt;
    memset(pkt->data + pkt->size, value, target - pkt->size);
    pkt->size = target;
    return true;
}

bool ff_vive_rechunk_deliver(uint64_t raw, uint64_t samples)
{
    RechunkJob *job = rechunk_job(raw);
    job->output->duration = samples;
    job->s->n++;
    return true;
}

static int init(AVBSFContext *ctx)
{
    PCMContext *s = ctx->priv_data;
    AVCodecParameters *par = ctx->par_in;
    uint64_t width;
    if (par->ch_layout.nb_channels > 0 && par->sample_rate > 0)
        ctx->time_base_out = (AVRational){1, par->sample_rate};
    if (!vive_rechunk_setup(par->ch_layout.nb_channels, par->sample_rate,
                            av_get_bits_per_sample(par->codec_id), s->nb_out_samples,
                            s->frame_rate.num, s->frame_rate.den, &width))
        return AVERROR(EINVAL);
    s->sample_size = width;
    s->in_pkt = av_packet_alloc();
    s->out_pkt = av_packet_alloc();
    return s->in_pkt && s->out_pkt ? 0 : AVERROR(ENOMEM);
}

static int rechunk_filter(AVBSFContext *ctx, AVPacket *pkt)
{
    PCMContext *s = ctx->priv_data;
    RechunkJob job = { ctx, s, pkt };
    uint64_t samples, status;
    int kind = 0;
    switch (ctx->par_in->codec_id) {
    case AV_CODEC_ID_PCM_ALAW:  kind = 1; break;
    case AV_CODEC_ID_PCM_MULAW:
    case AV_CODEC_ID_PCM_VIDC:  kind = 2; break;
    case AV_CODEC_ID_PCM_U8:    kind = 3; break;
    }
    if (!vive_rechunk_clock(s->n, ctx->par_in->sample_rate, s->nb_out_samples,
                            s->frame_rate.num, s->frame_rate.den, &samples) ||
        !vive_rechunk_filter((uintptr_t)&job, samples, s->sample_size, s->pad, kind,
                             AVERROR_EOF, &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}
