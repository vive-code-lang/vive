/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_WAVELET_ADAPTER_H
#define VIVE_WAVELET_ADAPTER_H
#include "transform_adapter.h"

static AVFrame **vwt_stat_frame(AudioFWTDNContext *s, unsigned bank)
{
    switch (bank) {
    case 0: return &s->stddev;
    case 1: return &s->new_stddev;
    case 2: return &s->filter;
    case 3: return &s->absmean;
    default: return &s->new_absmean;
    }
}
bool vwt_dimensions(uint64_t job, uint64_t taps, uint64_t levels, uint64_t history)
{
    AudioFWTDNContext *s = vwt_priv(job);
    if (!vive_afwtdn_coefficients((uint8_t *)s->wavelet_bank, 4 * taps * sizeof(double),
                                  s->wavelet_type, HAVE_BIGENDIAN))
        return false;
    s->wavelet_length = taps;
    s->lp = s->wavelet_bank;
    s->hp = s->lp + taps;
    s->ilp = s->hp + taps;
    s->ihp = s->ilp + taps;
    s->levels = levels;
    s->prev_length = s->drop_samples = s->padd_samples = s->overlap_length = history;
    s->sn = 1;
    av_log(vwt_job(job)->ctx, AV_LOG_VERBOSE, "levels: %d\n", s->levels);
    return true;
}
bool vwt_frame_storage(uint64_t job, uint64_t bank, uint64_t count)
{
    AVFrame **frame = vwt_stat_frame(vwt_priv(job), bank);
    *frame = ff_get_audio_buffer(vwt_job(job)->ctx->outputs[0], count);
    return *frame != NULL;
}
bool vwt_channels(uint64_t job, uint64_t count)
{
    AudioFWTDNContext *s = vwt_priv(job);
    s->channels = count;
    s->cp = av_calloc(count, sizeof(*s->cp));
    return s->cp != NULL;
}
bool vwt_channel_limits(uint64_t job, uint64_t ch, uint64_t longest, uint64_t minimum, uint64_t ring)
{
    ChannelParams *cp = vwt_priv(job)->cp + ch;
    cp->max_left_ext = longest;
    cp->min_left_ext = minimum;
    cp->buffer_length = ring;
    return true;
}
bool vwt_channel_storage(uint64_t job, uint64_t ch, uint64_t bank, uint64_t count)
{
    ChannelParams *cp = vwt_priv(job)->cp + ch;
#define VWT_ALLOC(field) ((cp->field = av_calloc(count, sizeof(*cp->field))) != NULL)
    switch (bank) {
    case 0: return VWT_ALLOC(output_coefs);
    case 1: return VWT_ALLOC(filter_coefs);
    case 2: return VWT_ALLOC(output_length);
    case 3: return VWT_ALLOC(filter_length);
    case 4: return VWT_ALLOC(buffer);
    case 5: return VWT_ALLOC(buffer2);
    case 6: return VWT_ALLOC(subbands_to_free);
    case 7: return VWT_ALLOC(prev);
    default: return VWT_ALLOC(overlap);
    }
#undef VWT_ALLOC
}
bool vwt_drop_frame(uint64_t job, uint64_t bank)
{
    av_frame_free(vwt_stat_frame(vwt_priv(job), bank));
    return true;
}
bool vwt_drop_channel(uint64_t job, uint64_t ch, uint64_t bank, uint64_t level)
{
    ChannelParams *cp = vwt_priv(job)->cp + ch;
    switch (bank) {
    case 0: av_freep(&cp->output_coefs); break;
    case 1: av_freep(&cp->filter_coefs); break;
    case 2: av_freep(&cp->output_length); break;
    case 3: av_freep(&cp->filter_length); break;
    case 4: av_freep(&cp->buffer); break;
    case 5: av_freep(&cp->buffer2); break;
    case 6: av_freep(&cp->subbands_to_free); break;
    case 7: av_freep(&cp->prev); break;
    case 8: av_freep(&cp->overlap); break;
    case 9: if (cp->output_coefs) av_freep(&cp->output_coefs[level]); break;
    case 10: if (cp->subbands_to_free) av_freep(&cp->subbands_to_free[level]); break;
    case 11: av_freep(&cp->tempa); break;
    case 12: av_freep(&cp->tempd); break;
    case 13: av_freep(&cp->temp_in); break;
    }
    return true;
}
bool vwt_drop_channels(uint64_t job)
{
    av_freep(&vwt_priv(job)->cp);
    return true;
}
static int filter_channel(AVFilterContext *ctx, void *arg, int ch, int jobs)
{
    WaveletJob data = *(WaveletJob *)arg;
    AudioFWTDNContext *s = ctx->priv;
    uint64_t code;
    data.ch = ch;
    return vive_afwtdn_channel((uintptr_t)&data, data.frame[0]->nb_samples, s->wavelet_length,
                               s->levels, s->sn, data.frame[0]->sample_rate, s->adaptive, &code)
        ? -(int)code : AVERROR_BUG;
}
static int config_output(AVFilterLink *outlink)
{
    WaveletJob data = { .ctx = outlink->src };
    AudioFWTDNContext *s = data.ctx->priv;
    uint64_t code;
    return vive_afwtdn_config((uintptr_t)&data, s->wavelet_type, s->nb_samples, s->levels,
                              outlink->ch_layout.nb_channels, &code) ? -(int)code : AVERROR_BUG;
}
static av_cold void uninit(AVFilterContext *ctx)
{
    AudioFWTDNContext *s = ctx->priv;
    WaveletJob data = { .ctx = ctx };
    vive_afwtdn_release((uintptr_t)&data, s->cp ? s->channels : 0, s->levels);
}
bool vwt_audio(uint64_t job, uint64_t slot, uint64_t count, uint64_t *valid)
{
    WaveletJob *j = vwt_job(job);
    j->frame[slot] = ff_get_audio_buffer(j->ctx->outputs[0], count);
    *valid = j->frame[slot] != NULL;
    return true;
}
bool vwt_props(uint64_t job, uint64_t dest, uint64_t src)
{
    WaveletJob *j = vwt_job(job);
    av_frame_copy_props(j->frame[dest], j->frame[src]);
    return true;
}
bool vwt_free(uint64_t job, uint64_t slot)
{
    av_frame_free(&vwt_job(job)->frame[slot]);
    return true;
}
bool vwt_copy_input(uint64_t job, uint64_t count)
{
    WaveletJob *j = vwt_job(job);
    AVFrame *in = j->frame[0];
    av_samples_copy(j->frame[2]->extended_data, in->extended_data, 0, 0, count, in->ch_layout.nb_channels, in->format);
    return true;
}
bool vwt_promote(uint64_t job)
{
    WaveletJob *j = vwt_job(job);
    j->frame[0] = j->frame[2];
    j->frame[2] = NULL;
    return true;
}
bool vwt_get_frame(uint64_t job, uint64_t slot, uint64_t *pts, uint64_t *count)
{
    AVFrame *f = vwt_job(job)->frame[slot];
    *pts = f->pts;
    *count = f->nb_samples;
    return true;
}
bool vwt_pts(uint64_t job, uint64_t pts)
{
    vwt_job(job)->frame[1]->pts = pts;
    return true;
}
bool vwt_samples(uint64_t job, uint64_t count)
{
    vwt_job(job)->frame[1]->nb_samples = count;
    return true;
}
bool vwt_rescale(uint64_t job, uint64_t delay, uint64_t *ticks)
{
    AVFilterLink *out = vwt_job(job)->ctx->outputs[0];
    *ticks = av_rescale_q(delay, (AVRational){1, out->sample_rate}, out->time_base);
    return true;
}
bool vwt_state(uint64_t job, uint64_t sn, uint64_t pts, uint64_t padding,
               uint64_t drop, uint64_t delay, uint64_t profile)
{
    AudioFWTDNContext *s = vwt_priv(job);
    s->sn = sn;
    s->eof_pts = pts;
    s->padd_samples = (int64_t)padding;
    s->drop_samples = drop;
    s->delay = delay;
    if (profile) s->got_profile = 1;
    return true;
}
bool vwt_slice(uint64_t job)
{
    WaveletJob *j = vwt_job(job);
    ff_filter_execute(j->ctx, filter_channel, j, NULL, j->frame[0]->ch_layout.nb_channels);
    return true;
}
bool vwt_shift(uint64_t job, uint64_t discard, uint64_t keep)
{
    AVFrame *out = vwt_job(job)->frame[1];
    for (int ch = 0; ch < out->ch_layout.nb_channels; ++ch)
        memmove(out->extended_data[ch], out->extended_data[ch] + discard * sizeof(double), keep * sizeof(double));
    return true;
}
bool vwt_send(uint64_t job, uint64_t *status)
{
    WaveletJob *j = vwt_job(job);
    *status = ff_filter_frame(j->ctx->outputs[0], j->frame[1]);
    j->frame[1] = NULL;
    return true;
}
bool vwt_back(uint64_t job, uint64_t *done)
{
    AVFilterContext *ctx = vwt_job(job)->ctx;
    int status = ff_outlink_get_status(ctx->outputs[0]);
    if (status) ff_inlink_set_status(ctx->inputs[0], status);
    *done = status != 0;
    return true;
}
bool vwt_consume(uint64_t job, uint64_t count, uint64_t *status)
{
    WaveletJob *j = vwt_job(job);
    *status = ff_inlink_consume_samples(j->ctx->inputs[0], count, count, &j->frame[0]);
    return true;
}
bool vwt_ack(uint64_t job, uint64_t *got, uint64_t *code)
{
    int status = 0;
    int64_t pts;
    *got = ff_inlink_acknowledge_status(vwt_job(job)->ctx->inputs[0], &status, &pts);
    *code = status;
    return true;
}
bool vwt_set_eof(uint64_t job)
{
    vwt_priv(job)->eof = 1;
    return true;
}
bool vwt_finish(uint64_t job, uint64_t pts)
{
    ff_outlink_set_status(vwt_job(job)->ctx->outputs[0], AVERROR_EOF, pts);
    return true;
}
bool vwt_forward_status(uint64_t job, uint64_t *forwarded)
{
    AVFilterContext *ctx = vwt_job(job)->ctx;
    int status;
    int64_t pts;
    *forwarded = ff_inlink_acknowledge_status(ctx->inputs[0], &status, &pts);
    if (*forwarded)
        ff_outlink_set_status(ctx->outputs[0], status, pts);
    return true;
}
bool vwt_forward_wanted(uint64_t job, uint64_t *requested)
{
    AVFilterContext *ctx = vwt_job(job)->ctx;
    *requested = ff_outlink_frame_wanted(ctx->outputs[0]);
    if (*requested)
        ff_inlink_request_frame(ctx->inputs[0]);
    return true;
}
static int activate(AVFilterContext *ctx)
{
    AudioFWTDNContext *s = ctx->priv;
    WaveletJob job = { .ctx=ctx };
    uint64_t status;
    return vive_afwtdn_activate((uintptr_t)&job, s->nb_samples, s->sn, s->eof, s->eof_pts, s->padd_samples,
                                s->drop_samples, s->delay, s->need_profile, AVERROR_EOF, FFERROR_NOT_READY, &status)
        ? (int)status : AVERROR_BUG;
}
static int process_command(AVFilterContext *ctx, const char *cmd, const char *args,
                           char *res, int res_len, int flags)
{
    AudioFWTDNContext *s = ctx->priv;
    int status = ff_filter_process_command(ctx, cmd, args, res, res_len, flags);
    uint64_t profile;
    if (status < 0) return status;
    if (!vive_afwtdn_command(!strcmp(cmd, "profile"), s->need_profile, s->got_profile, &profile))
        return AVERROR_BUG;
    s->got_profile = profile;
    return 0;
}
#endif
