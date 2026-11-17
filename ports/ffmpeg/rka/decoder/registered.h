/* SPDX-License-Identifier: LGPL-2.1-or-later
 * RK Audio decoder, FFmpeg, copyright 2023 Paul B Mahol. */
#include "rka_decoder.h"

typedef struct RKAChannel {
    uint8_t model[2192 + 44 * 284], config[20];
    uint8_t signal[(131072 + 2560) * 4], delta[(131072 + 2560) * 4];
} RKAChannel;

typedef struct RKAContext {
    const AVClass *class;
    uint8_t shared[1168 + 514 * 4], ac[16], coefficients[257 * 4];
    RKAChannel channel[2];
    uint32_t frame, final, correlated;
} RKAContext;

typedef struct RKAFrame {
    AVCodecContext *av;
    AVFrame *frame;
    AVPacket *packet;
    RKAContext *rka;
} RKAFrame;

static av_cold int rka_decode_init(AVCodecContext *av)
{
    RKAContext *s = av->priv_data;
    uint8_t fields[28];
    uint64_t mask, ok, q;
    if (!vive_rka_header(av->extradata, av->extradata_size, fields, sizeof(fields), &mask, &ok, &q))
        return AVERROR_INVALIDDATA;
    if (mask & 1)
        av->bits_per_raw_sample = AV_RL32(fields);
    if (mask & 2) {
        av->sample_fmt = av->bits_per_raw_sample == 8 ? AV_SAMPLE_FMT_U8P : AV_SAMPLE_FMT_S16P;
        av_channel_layout_uninit(&av->ch_layout);
        av->ch_layout.nb_channels = AV_RL32(fields+4);
    }
    if (!ok)
        return AVERROR_INVALIDDATA;
    s->frame = AV_RL32(fields+8);
    s->final = AV_RL32(fields+12);
    s->correlated = AV_RL32(fields+16);
    for (int ch=0; ch < 2; ch++) {
        AV_WL32(s->channel[ch].config, AV_RL32(fields+20));
        AV_WL32(s->channel[ch].config + 4, AV_RL32(fields+24));
    }
    av_log(av, AV_LOG_DEBUG, "qfactor: %d\n", (int)q);
    return 0;
}

bool ff_vive_rka_channel_start(uint64_t h, uint64_t channel)
{
    RKAFrame *j = (void *)(uintptr_t)h;
    RKAContext *s = j->rka;
    RKAChannel *c = &s->channel[channel];
    return vive_rka_reset_channel(s->shared,sizeof(s->shared),c->model,sizeof(c->model),
                                  c->config,sizeof(c->config),c->signal,sizeof(c->signal),
                                  c->delta,sizeof(c->delta),j->av->sample_rate);
}
bool ff_vive_rka_channel_run(uint64_t h, uint64_t channel, uint64_t *count)
{
    RKAFrame *j = (void *)(uintptr_t)h;
    RKAContext *s = j->rka;
    RKAChannel *c = &s->channel[channel];
    if (!vive_rka_channel(j->packet->data,j->packet->size,s->ac,sizeof(s->ac),s->shared,sizeof(s->shared),
                          c->model,sizeof(c->model),c->config,sizeof(c->config),s->coefficients,sizeof(s->coefficients),
                          c->signal,sizeof(c->signal),c->delta,sizeof(c->delta),j->av->bits_per_raw_sample,count))
        *count = UINT64_MAX;
    return true;
}
bool ff_vive_rka_frame_acquire(uint64_t h, uint64_t samples, uint64_t *code)
{
    RKAFrame *j = (void *)(uintptr_t)h;
    j->frame->nb_samples = samples;
    *code = (int64_t)ff_get_buffer(j->av, j->frame, 0);
    return true;
}
bool ff_vive_rka_frame_output(uint64_t h, uint64_t channel, uint64_t at, uint64_t count, uint64_t pair)
{
    RKAFrame *j = (void *)(uintptr_t)h;
    RKAContext *s = j->rka;
    RKAChannel *left = &s->channel[channel], *right = &s->channel[1];
    size_t bytes = (size_t)j->frame->nb_samples * (j->av->bits_per_raw_sample >> 3);
    return vive_rka_emit(left->signal,sizeof(left->signal),right->signal,pair ? sizeof(right->signal) : 0,
                         j->frame->extended_data[channel],bytes,pair ? j->frame->extended_data[1] : NULL,
                         pair ? bytes : 0,at,count,j->av->bits_per_raw_sample,pair,HAVE_BIGENDIAN);
}

static int rka_decode_frame(AVCodecContext *av, AVFrame *frame, int *got, AVPacket *pkt)
{
    RKAContext *s = av->priv_data;
    RKAFrame j = { av, frame, pkt, s };
    uint64_t status, emitted, samples;
    if (!vive_rka_range_start(pkt->data, pkt->size, s->ac, sizeof(s->ac)) ||
        !vive_rka_packet((uintptr_t)&j,pkt->size,s->frame,s->final,av->ch_layout.nb_channels,s->correlated,
                         (int64_t)AVERROR_INVALIDDATA,&status,&emitted,&samples))
        return AVERROR_INVALIDDATA;
    if (emitted) {
        *got = 1;
        frame->nb_samples = samples;
    }
    return (int)status;
}
