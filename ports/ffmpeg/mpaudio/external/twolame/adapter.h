/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/intfloat.h"
#include "vive_mpa_twolame_api.h"

typedef struct TwoLameCall {
    AVCodecContext *avctx;
    TWOLAMEContext *s;
    AVPacket *pkt;
    const AVFrame *frame;
} TwoLameCall;
static TwoLameCall *tw_call(uint64_t job) { return (TwoLameCall *)(uintptr_t)job; }

bool ff_vive_tw_frame_shape(uint64_t job, uint64_t size, uint64_t padding)
{
    AVCodecContext *avctx = tw_call(job)->avctx;
    avctx->frame_size = size;
    avctx->initial_padding = padding;
    return true;
}

bool ff_vive_tw_create(uint64_t job, uint64_t *exists)
{
    TWOLAMEContext *s = tw_call(job)->s;
    s->glopts = twolame_init();
    *exists = !!s->glopts;
    return true;
}

#define TW_SETTER(name, method)                                   \
    bool ff_vive_tw_##name(uint64_t job, uint64_t value)          \
    {                                                             \
        twolame_set_##method(tw_call(job)->s->glopts, (int)value); \
        return true;                                              \
    }
TW_SETTER(mode, mode)
TW_SETTER(verbosity, verbosity)
TW_SETTER(psymodel, psymodel)
TW_SETTER(energy_levels, energy_levels)
TW_SETTER(error_protection, error_protection)
TW_SETTER(copyright, copyright)
TW_SETTER(original, original)
TW_SETTER(num_channels, num_channels)
TW_SETTER(in_samplerate, in_samplerate)
TW_SETTER(out_samplerate, out_samplerate)
TW_SETTER(bitrate, bitrate)
TW_SETTER(vbr, VBR)
#undef TW_SETTER

bool ff_vive_tw_vbr_level(uint64_t job, uint64_t bits)
{
    twolame_set_VBR_level(tw_call(job)->s->glopts, av_int2float(bits));
    return true;
}
bool ff_vive_tw_remember_rate(uint64_t job, uint64_t value)
{
    tw_call(job)->avctx->bit_rate = value;
    return true;
}
bool ff_vive_tw_configure(uint64_t job, uint64_t *rc)
{
    *rc = twolame_init_params(tw_call(job)->s->glopts);
    return true;
}
bool ff_vive_tw_release(uint64_t job)
{
    twolame_close(&tw_call(job)->s->glopts);
    return true;
}
bool ff_vive_tw_log_warning(uint64_t job)
{
    av_log(tw_call(job)->avctx, AV_LOG_WARNING, "VBR in MP2 is a hack, use another codec that supports it.\n");
    return true;
}
bool ff_vive_tw_allocate(uint64_t job, uint64_t size, uint64_t *rc)
{
    TwoLameCall *c = tw_call(job);
    *rc = ff_alloc_packet(c->avctx, c->pkt, size);
    return true;
}

#define TW_PACKED(name, method, sample)                                          \
    bool ff_vive_tw_##name(uint64_t job, uint64_t *rc)                           \
    {                                                                            \
        TwoLameCall *c = tw_call(job);                                            \
        *rc = method(c->s->glopts, (const sample *)c->frame->data[0],             \
                     c->frame->nb_samples, c->pkt->data, c->pkt->size);           \
        return true;                                                             \
    }
TW_PACKED(float_stereo, twolame_encode_buffer_float32_interleaved, float)
TW_PACKED(short_stereo, twolame_encode_buffer_interleaved, int16_t)
#undef TW_PACKED
#define TW_PLANES(name, method, sample)                                          \
    bool ff_vive_tw_##name(uint64_t job, uint64_t *rc)                           \
    {                                                                            \
        TwoLameCall *c = tw_call(job);                                            \
        *rc = method(c->s->glopts, (const sample *)c->frame->data[0],             \
                     (const sample *)c->frame->data[1], c->frame->nb_samples,     \
                     c->pkt->data, c->pkt->size);                                 \
        return true;                                                             \
    }
TW_PLANES(float_planes, twolame_encode_buffer_float32, float)
TW_PLANES(short_planes, twolame_encode_buffer, int16_t)
#undef TW_PLANES

bool ff_vive_tw_flush(uint64_t job, uint64_t *rc)
{
    TwoLameCall *c = tw_call(job);
    *rc = twolame_encode_flush(c->s->glopts, c->pkt->data, c->pkt->size);
    return true;
}
bool ff_vive_tw_bad_format(uint64_t job, uint64_t type)
{
    av_log(tw_call(job)->avctx, AV_LOG_ERROR, "Unsupported sample format %d.\n", (int)type);
    return true;
}
bool ff_vive_tw_sample_time(uint64_t job, uint64_t samples, uint64_t *stamp)
{
    *stamp = ff_samples_to_time_base(tw_call(job)->avctx, samples);
    return true;
}
bool ff_vive_tw_packet_duration(uint64_t job, uint64_t duration)
{
    tw_call(job)->pkt->duration = duration;
    return true;
}
bool ff_vive_tw_packet_pts(uint64_t job, uint64_t pts)
{
    tw_call(job)->pkt->pts = pts;
    return true;
}
bool ff_vive_tw_packet_time(uint64_t job, uint64_t *pts, uint64_t *duration)
{
    AVPacket *pkt = tw_call(job)->pkt;
    *pts = pkt->pts;
    *duration = pkt->duration;
    return true;
}
bool ff_vive_tw_next_pts(uint64_t job, uint64_t stamp)
{
    tw_call(job)->s->next_pts = stamp;
    return true;
}
bool ff_vive_tw_shrink(uint64_t job, uint64_t bytes)
{
    av_shrink_packet(tw_call(job)->pkt, bytes);
    return true;
}

static av_cold int twolame_encode_init(AVCodecContext *avctx)
{
    TWOLAMEContext *s = avctx->priv_data;
    TwoLameCall call = { avctx, s };
    uint64_t rc;
    if (!vive_mpa_twolame_open((uintptr_t)&call, TWOLAME_SAMPLES_PER_FRAME, avctx->ch_layout.nb_channels,
                              avctx->sample_rate, avctx->bit_rate, s->mode, s->psymodel, s->energy,
                              s->error_protection, s->copyright, s->original, s->verbosity,
                              avctx->flags & AV_CODEC_FLAG_QSCALE, avctx->global_quality, AVERROR_UNKNOWN, &rc))
        return AVERROR_EXTERNAL;
    return (int)rc;
}

static int twolame_encode_frame(AVCodecContext *avctx, AVPacket *avpkt, const AVFrame *frame, int *got)
{
    TwoLameCall call = { avctx, avctx->priv_data, avpkt, frame };
    uint64_t rc, produced;
    if (!vive_mpa_twolame_encode((uintptr_t)&call, !!frame, avctx->sample_fmt, AV_SAMPLE_FMT_FLT,
                                AV_SAMPLE_FMT_FLTP, AV_SAMPLE_FMT_S16, AV_SAMPLE_FMT_S16P,
                                frame ? frame->nb_samples : 0, avctx->initial_padding, frame ? frame->pts : 0,
                                call.s->next_pts, AV_NOPTS_VALUE, MPA_MAX_CODED_FRAME_SIZE, AVERROR_UNKNOWN,
                                AVERROR_BUG, &rc, &produced)) return AVERROR_EXTERNAL;
    if (produced) *got = 1;
    return (int)rc;
}

static av_cold int twolame_encode_close(AVCodecContext *avctx)
{
    TwoLameCall call = { avctx, avctx->priv_data };
    return vive_mpa_twolame_close((uintptr_t)&call) ? 0 : AVERROR_EXTERNAL;
}
