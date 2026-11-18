/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/intfloat.h"
#include "vive_mpa_lame_api.h"
#include "vive_mpa_header_observer.h"

typedef struct LameFrame {
    AVCodecContext *avctx;
    LAMEContext *s;
    AVPacket *pkt;
    const AVFrame *frame;
    uint8_t *side;
} LameFrame;

static LameFrame *lm_call(uint64_t job) { return (LameFrame *)(uintptr_t)job; }

bool ff_vive_lm_create(uint64_t job, uint64_t *exists)
{
    LameFrame *c = lm_call(job);
    c->s->avctx = c->avctx;
    c->s->gfp = lame_init();
    *exists = !!c->s->gfp;
    return true;
}

#define LM_SET(name, method)                                   \
    bool ff_vive_lm_##name(uint64_t job, uint64_t value)       \
    {                                                          \
        lame_set_##method(lm_call(job)->s->gfp, (int)value);   \
        return true;                                           \
    }
LM_SET(channels, num_channels)
LM_SET(mode, mode)
LM_SET(in_rate, in_samplerate)
LM_SET(out_rate, out_samplerate)
LM_SET(quality, quality)
LM_SET(vbr, VBR)
LM_SET(abr, VBR_mean_bitrate_kbps)
LM_SET(brate, brate)
LM_SET(lowpass, lowpassfreq)
LM_SET(write_tag, bWriteVbrTag)
LM_SET(no_reservoir, disable_reservoir)
LM_SET(copyright, copyright)
LM_SET(original, original)
#undef LM_SET

bool ff_vive_lm_vbr_quality(uint64_t job, uint64_t raw)
{
    lame_set_VBR_quality(lm_call(job)->s->gfp, av_int2float(raw));
    return true;
}

#define LM_GET(name, method)                                      \
    bool ff_vive_lm_##name(uint64_t job, uint64_t *value)         \
    {                                                             \
        *value = method(lm_call(job)->s->gfp);                    \
        return true;                                              \
    }
LM_GET(configure, lame_init_params)
LM_GET(delay, lame_get_encoder_delay)
LM_GET(frame_size, lame_get_framesize)
#undef LM_GET

bool ff_vive_lm_queue_init(uint64_t job, uint64_t padding)
{
    LameFrame *c = lm_call(job);
    c->avctx->initial_padding = padding;
    ff_af_queue_init(c->avctx, &c->s->afq);
    return true;
}

bool ff_vive_lm_remember_size(uint64_t job, uint64_t size)
{
    lm_call(job)->avctx->frame_size = size;
    return true;
}

bool ff_vive_lm_alloc_plane(uint64_t job, uint64_t ch, uint64_t samples, uint64_t *exists)
{
    LAMEContext *s = lm_call(job)->s;
    s->samples_flt[ch] = av_malloc_array(samples, sizeof(float));
    *exists = !!s->samples_flt[ch];
    return true;
}

bool ff_vive_lm_buffer(uint64_t job, uint64_t *has, uint64_t *capacity, uint64_t *used)
{
    LAMEContext *s = lm_call(job)->s;
    *has = !!s->buffer;
    *capacity = s->buffer_size;
    *used = s->buffer_index;
    return true;
}

bool ff_vive_lm_realloc(uint64_t job, uint64_t bytes, uint64_t *status)
{
    *status = av_reallocp(&lm_call(job)->s->buffer, (int)bytes);
    return true;
}
bool ff_vive_lm_capacity(uint64_t job, uint64_t size)
{
    lm_call(job)->s->buffer_size = size;
    return true;
}
bool ff_vive_lm_used(uint64_t job, uint64_t used)
{
    lm_call(job)->s->buffer_index = used;
    return true;
}
bool ff_vive_lm_dsp(uint64_t job, uint64_t exact, uint64_t *exists)
{
    LAMEContext *s = lm_call(job)->s;
    s->fdsp = avpriv_float_dsp_alloc(exact);
    *exists = !!s->fdsp;
    return true;
}
bool ff_vive_lm_plane_free(uint64_t job, uint64_t ch)
{
    av_freep(&lm_call(job)->s->samples_flt[ch]);
    return true;
}
bool ff_vive_lm_buffer_free(uint64_t job)
{
    av_freep(&lm_call(job)->s->buffer);
    return true;
}
bool ff_vive_lm_dsp_free(uint64_t job)
{
    av_freep(&lm_call(job)->s->fdsp);
    return true;
}
bool ff_vive_lm_queue_close(uint64_t job)
{
    ff_af_queue_close(&lm_call(job)->s->afq);
    return true;
}
bool ff_vive_lm_release(uint64_t job)
{
    lame_close(lm_call(job)->s->gfp);
    return true;
}

#define LM_ENCODE(name, method, sample, planes)                                           \
    bool ff_vive_lm_##name(uint64_t job, uint64_t used, uint64_t room, uint64_t *rc)       \
    {                                                                                     \
        LameFrame *c = lm_call(job);                                                       \
        *rc = method(c->s->gfp, (const sample *)c->planes[0], (const sample *)c->planes[1], \
                     c->frame->nb_samples, c->s->buffer + used, room);                     \
        return true;                                                                      \
    }
LM_ENCODE(short, lame_encode_buffer, int16_t, frame->data)
LM_ENCODE(int, lame_encode_buffer_int, int32_t, frame->data)
LM_ENCODE(float, lame_encode_buffer_float, float, s->samples_flt)
#undef LM_ENCODE

bool ff_vive_lm_scale(uint64_t job, uint64_t ch, uint64_t samples)
{
    LameFrame *c = lm_call(job);
    return vive_mpa_lame_scale(c->frame->data[ch], c->frame->linesize[0], (uint8_t *)c->s->samples_flt[ch],
                               c->avctx->frame_size * sizeof(float), samples, HAVE_BIGENDIAN);
}
bool ff_vive_lm_queue_alloc(uint64_t job, uint64_t *allocated)
{
    *allocated = lm_call(job)->s->afq.frame_alloc;
    return true;
}
bool ff_vive_lm_queue_add(uint64_t job, uint64_t *rc)
{
    LameFrame *c = lm_call(job);
    *rc = ff_af_queue_add(&c->s->afq, c->frame);
    return true;
}
bool ff_vive_lm_flush(uint64_t job, uint64_t used, uint64_t room, uint64_t *rc)
{
    LAMEContext *s = lm_call(job)->s;
    *rc = lame_encode_flush(s->gfp, s->buffer + used, room);
    return true;
}
bool ff_vive_lm_header(uint64_t job, uint64_t *value)
{
    *value = AV_RB32(lm_call(job)->s->buffer);
    return true;
}
bool ff_vive_lm_packet(uint64_t job, uint64_t size, uint64_t *rc)
{
    LameFrame *c = lm_call(job);
    *rc = ff_get_encode_buffer(c->avctx, c->pkt, size, 0);
    return true;
}
bool ff_vive_lm_move(uint64_t job, uint64_t len, uint64_t remaining)
{
    LameFrame *c = lm_call(job);
    memcpy(c->pkt->data, c->s->buffer, len);
    c->s->buffer_index = remaining;
    memmove(c->s->buffer, c->s->buffer + len, remaining);
    return true;
}
bool ff_vive_lm_queue_remove(uint64_t job, uint64_t samples, uint64_t *duration)
{
    LameFrame *c = lm_call(job);
    ff_af_queue_remove(&c->s->afq, samples, &c->pkt->pts, &c->pkt->duration);
    *duration = c->pkt->duration;
    return true;
}
bool ff_vive_lm_from_time(uint64_t job, uint64_t duration, uint64_t *samples)
{
    *samples = ff_samples_from_time_base(lm_call(job)->avctx, duration);
    return true;
}
bool ff_vive_lm_side(uint64_t job, uint64_t size, uint64_t *exists)
{
    LameFrame *c = lm_call(job);
    c->side = av_packet_new_side_data(c->pkt, AV_PKT_DATA_SKIP_SAMPLES, size);
    *exists = !!c->side;
    return true;
}
bool ff_vive_lm_side_word(uint64_t job, uint64_t offset, uint64_t value)
{
    AV_WL32(lm_call(job)->side + offset, value);
    return true;
}
bool ff_vive_lm_delay_sent(uint64_t job, uint64_t sent)
{
    lm_call(job)->s->delay_sent = sent;
    return true;
}
bool ff_vive_lm_log(uint64_t job, uint64_t reason, uint64_t a, uint64_t b, uint64_t c)
{
    AVCodecContext *avctx = lm_call(job)->avctx;
    switch (reason) {
    case 0: ff_dlog(avctx, "resizing output buffer: %d -> %d\n", (int)a, (int)b); break;
    case 1: av_log(avctx, AV_LOG_ERROR, "inadequate AVFrame plane padding\n"); break;
    case 2: av_log(avctx, AV_LOG_ERROR, "lame: output buffer too small (buffer index: %d, free bytes: %d)\n", (int)a, (int)b); break;
    case 3: av_log(avctx, AV_LOG_ERROR, "error reallocating output buffer\n"); break;
    case 4: av_log(avctx, AV_LOG_ERROR, "Invalid mp3 header at start of buffer\n"); break;
    case 5: av_log(avctx, AV_LOG_ERROR, "free format output not supported\n"); break;
    case 6: ff_dlog(avctx, "in:%d packet-len:%d index:%d\n", (int)a, (int)b, (int)c); break;
    case 7: av_log(avctx, AV_LOG_ERROR, "discard padding overflow\n"); break;
    }
    return true;
}

static av_cold int mp3lame_encode_init(AVCodecContext *avctx)
{
    LAMEContext *s = avctx->priv_data;
    LameFrame call = { avctx, s };
    uint64_t rc;
    if (!vive_mpa_lame_open((uintptr_t)&call, avctx->ch_layout.nb_channels, s->joint_stereo, avctx->sample_rate,
                            avctx->compression_level, FF_COMPRESSION_DEFAULT, avctx->flags & AV_CODEC_FLAG_QSCALE,
                            avctx->global_quality, avctx->bit_rate, s->abr, vbr_default, vbr_abr, avctx->cutoff,
                            s->reservoir, s->copyright, s->original, avctx->sample_fmt == AV_SAMPLE_FMT_FLTP,
                            avctx->flags & AV_CODEC_FLAG_BITEXACT, BUFFER_SIZE, AVERROR_EXTERNAL, &rc))
        return AVERROR_EXTERNAL;
    return (int)rc;
}

static int mp3lame_encode_frame(AVCodecContext *avctx, AVPacket *avpkt, const AVFrame *frame, int *got)
{
    LameFrame call = { avctx, avctx->priv_data, avpkt, frame };
    uint8_t fields[48];
    uint64_t rc, produced;
    if (!vive_mpa_lame_encode(VIVE_MPA_HEADER_OBSERVER, (uintptr_t)&call, !!frame, avctx->sample_fmt, AV_SAMPLE_FMT_S16P, AV_SAMPLE_FMT_S32P,
                              AV_SAMPLE_FMT_FLTP, frame ? frame->nb_samples : 0, frame ? frame->linesize[0] : 0,
                              avctx->ch_layout.nb_channels, avctx->frame_size, avctx->initial_padding, call.s->delay_sent,
                              BUFFER_SIZE, AVERROR_INVALIDDATA, AVERROR_BUG, fields, sizeof(fields), &rc, &produced))
        return AVERROR_EXTERNAL;
    if (produced) *got = 1;
    return (int)rc;
}

static av_cold int mp3lame_encode_close(AVCodecContext *avctx)
{
    LameFrame call = { avctx, avctx->priv_data };
    return vive_mpa_lame_close((uintptr_t)&call) ? 0 : AVERROR_EXTERNAL;
}
