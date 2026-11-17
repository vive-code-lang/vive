/* SPDX-License-Identifier: BSD-2-Clause; see COPYING.rnnoise. */
#include "rnn_denoise.h"
#include "rn_pitch.h"
#include "network_adapter.h"

typedef struct RNChannel {
    AudioRNNContext *s;
    DenoiseState *st;
    const float *in;
    float *out;
    DECLARE_ALIGNED(32, float, high)[FRAME_SIZE];
    DECLARE_ALIGNED(32, float, window)[WINDOW_SIZE];
    DECLARE_ALIGNED(32, float, pitch_work)[1590];
    DECLARE_ALIGNED(32, AVComplexFloat, fft_in)[WINDOW_SIZE];
    DECLARE_ALIGNED(32, AVComplexFloat, fft_out)[WINDOW_SIZE];
    DECLARE_ALIGNED(32, AVComplexFloat, spectrum)[FREQ_SIZE];
    DECLARE_ALIGNED(32, AVComplexFloat, pitch)[FREQ_SIZE];
    DECLARE_ALIGNED(32, float, power)[4][24];
    DECLARE_ALIGNED(32, float, logbands)[24];
    DECLARE_ALIGNED(32, float, cepstrum)[24];
    DECLARE_ALIGNED(32, float, feature)[44];
    DECLARE_ALIGNED(32, float, gains)[24];
    DECLARE_ALIGNED(32, float, coeff)[24];
    DECLARE_ALIGNED(32, float, bins)[FREQ_SIZE];
} RNChannel;

typedef struct RNFrame {
    AVFilterContext *ctx;
    AVFrame *in, *out;
} RNFrame;

#define RN_BYTES(array) (uint8_t *)(array), sizeof(array)
#define RN_IN(array) (const uint8_t *)(array), sizeof(array)
#define RN_PLANE(ptr) (uint8_t *)(ptr), (size_t)FRAME_SIZE * sizeof(float)
#define RN_INPLANE(ptr) (const uint8_t *)(ptr), (size_t)FRAME_SIZE * sizeof(float)

static RNChannel *vrn_channel(uint64_t h) { return (RNChannel *)(uintptr_t)h; }
static RNFrame *vrn_frame(uint64_t h) { return (RNFrame *)(uintptr_t)h; }
static AVFrame *vrn_shell(uint64_t h) { return (AVFrame *)(uintptr_t)h; }
static uint32_t vrn_bits(float v) { uint32_t u; memcpy(&u, &v, sizeof(u)); return u; }

bool vrn_highpass(uint64_t h)
{
    RNChannel *r = vrn_channel(h);
    return vive_rn_highpass(RN_INPLANE(r->in), RN_BYTES(r->high), RN_BYTES(r->st->mem_hp_x), HAVE_BIGENDIAN);
}
bool vrn_join_audio(uint64_t h)
{
    RNChannel *r = vrn_channel(h);
    return vive_rn_window(RN_IN(r->high), RN_BYTES(r->st->analysis_mem), RN_BYTES(r->window), HAVE_BIGENDIAN);
}
bool vrn_period(uint64_t h)
{
    RNChannel *r = vrn_channel(h);
    uint64_t period, gain;
    if (!vive_rn_pitch(RN_IN(r->high), RN_BYTES(r->st->pitch_buf), RN_BYTES(r->pitch_work),
                       r->st->last_period, vrn_bits(r->st->last_gain), HAVE_BIGENDIAN, &period, &gain))
        return false;
    r->st->last_period = period;
    uint32_t bits = gain;
    memcpy(&r->st->last_gain, &bits, sizeof(bits));
    return true;
}
bool vrn_window_spectrum(uint64_t h, uint64_t which)
{
    RNChannel *r = vrn_channel(h);
    const float *source = which ? r->st->pitch_buf + PITCH_MAX_PERIOD - r->st->last_period : r->window;
    AVComplexFloat *spectrum = which ? r->pitch : r->spectrum;
    r->s->fdsp->vector_fmul(r->window, source, r->s->window, WINDOW_SIZE);
    if (!vive_rn_fft_pack(RN_IN(r->window), RN_BYTES(r->fft_in), 0, HAVE_BIGENDIAN)) return false;
    r->st->tx_fn(r->st->tx, r->fft_out, r->fft_in, sizeof(AVComplexFloat));
    memcpy(spectrum, r->fft_out, FREQ_SIZE * sizeof(*spectrum));
    return true;
}
bool vrn_band_power(uint64_t h, uint64_t which)
{
    RNChannel *r = vrn_channel(h);
    const AVComplexFloat *left = which == 1 ? r->pitch : r->spectrum;
    const AVComplexFloat *right = which == 1 || which == 2 ? r->pitch : r->spectrum;
    return vive_rn_bands((const uint8_t *)left, sizeof(r->spectrum), (const uint8_t *)right, sizeof(r->spectrum),
                         RN_BYTES(r->power[which]), HAVE_BIGENDIAN);
}
bool vrn_normalize_corr(uint64_t h)
{
    RNChannel *r = vrn_channel(h);
    return vive_rn_correlations(RN_IN(r->power[0]), RN_IN(r->power[1]), RN_BYTES(r->power[2]), HAVE_BIGENDIAN);
}
bool vrn_dct(uint64_t h, uint64_t which)
{
    RNChannel *r = vrn_channel(h);
    const float *src = which ? r->logbands : r->power[2];
    float *dst = which ? r->feature : r->cepstrum;
    float sums[NB_BANDS];
    for (int i = 0; i < NB_BANDS; i++)
        sums[i] = r->s->fdsp->scalarproduct_float(src, r->s->dct_table[i], FFALIGN(NB_BANDS, 4));
    return vive_rn_dct_scale(RN_IN(sums), (uint8_t *)dst, NB_BANDS * sizeof(*dst), HAVE_BIGENDIAN);
}
bool vrn_log_bands(uint64_t h, uint64_t *quiet)
{
    RNChannel *r = vrn_channel(h);
    return vive_rn_log_bands(RN_IN(r->power[0]), RN_IN(r->cepstrum), RN_BYTES(r->logbands),
                             RN_BYTES(r->feature), r->st->last_period, HAVE_BIGENDIAN, quiet);
}
bool vrn_cepstra(uint64_t h)
{
    RNChannel *r = vrn_channel(h);
    uint64_t next;
    if (!vive_rn_cepstra(RN_BYTES(r->feature), RN_BYTES(r->st->cepstral_mem),
                         r->st->memid, HAVE_BIGENDIAN, &next)) return false;
    r->st->memid = next;
    return true;
}
bool vrn_network(uint64_t h)
{
    RNChannel *r = vrn_channel(h);
    float vad;
    vive_arnndn_compute_network(r->s, &r->st->rnn[0], r->gains, &vad, r->feature);
    return true;
}
bool vrn_pitch_coeff(uint64_t h)
{
    RNChannel *r = vrn_channel(h);
    return vive_rn_pitch_coeff(RN_IN(r->power[0]), RN_IN(r->power[1]), RN_IN(r->power[2]),
                               RN_IN(r->gains), RN_BYTES(r->coeff), HAVE_BIGENDIAN);
}
bool vrn_interp(uint64_t h, uint64_t gains)
{
    RNChannel *r = vrn_channel(h);
    const float *values = gains ? r->gains : r->coeff;
    return vive_rn_interpolate((const uint8_t *)values, sizeof(r->gains), RN_BYTES(r->bins), HAVE_BIGENDIAN);
}
bool vrn_add_pitch(uint64_t h)
{
    RNChannel *r = vrn_channel(h);
    return vive_rn_pitch_combine(RN_BYTES(r->spectrum), RN_IN(r->pitch), RN_IN(r->bins), HAVE_BIGENDIAN);
}
bool vrn_pitch_norm(uint64_t h)
{
    RNChannel *r = vrn_channel(h);
    return vive_rn_pitch_norm(RN_IN(r->power[0]), RN_IN(r->power[3]), RN_BYTES(r->coeff), HAVE_BIGENDIAN);
}
bool vrn_scale_spectrum(uint64_t h)
{
    RNChannel *r = vrn_channel(h);
    return vive_rn_gain_apply(RN_BYTES(r->spectrum), RN_IN(r->bins), HAVE_BIGENDIAN);
}
bool vrn_smooth_gains(uint64_t h)
{
    RNChannel *r = vrn_channel(h);
    return vive_rn_gain_smooth(RN_BYTES(r->gains), RN_BYTES(r->st->lastg), HAVE_BIGENDIAN);
}
bool vrn_synthesize(uint64_t h)
{
    RNChannel *r = vrn_channel(h);
    if (!vive_rn_fft_pack(RN_IN(r->spectrum), RN_BYTES(r->fft_in), 1, HAVE_BIGENDIAN)) return false;
    r->st->txi_fn(r->st->txi, r->fft_out, r->fft_in, sizeof(AVComplexFloat));
    if (!vive_rn_fft_real(RN_IN(r->fft_out), RN_BYTES(r->window), HAVE_BIGENDIAN)) return false;
    r->s->fdsp->vector_fmul(r->window, r->window, r->s->window, WINDOW_SIZE);
    r->s->fdsp->vector_fmac_scalar(r->window, r->st->synthesis_mem, 1.f, FRAME_SIZE);
    return true;
}
bool vrn_mix_output(uint64_t h)
{
    RNChannel *r = vrn_channel(h);
    return vive_rn_mix(RN_INPLANE(r->in), RN_IN(r->window), RN_PLANE(r->out), RN_BYTES(r->st->synthesis_mem),
                       RN_BYTES(r->st->history), vrn_bits(r->s->mix), HAVE_BIGENDIAN);
}
bool vrn_downstream(uint64_t h, uint64_t *code) { *code = ff_outlink_get_status(vrn_frame(h)->ctx->outputs[0]); return true; }
bool vrn_stop(uint64_t h, uint64_t code) { ff_inlink_set_status(vrn_frame(h)->ctx->inputs[0], (int)(int64_t)code); return true; }
bool vrn_consume(uint64_t h, uint64_t n, uint64_t *code, uint64_t *ptr)
{
    RNFrame *run = vrn_frame(h);
    *code = ff_inlink_consume_samples(run->ctx->inputs[0], n, n, &run->in);
    *ptr = (uintptr_t)run->in;
    return true;
}
bool vrn_frame_new(uint64_t h, uint64_t n, uint64_t *ptr)
{
    RNFrame *run = vrn_frame(h);
    run->out = ff_get_audio_buffer(run->ctx->outputs[0], n);
    *ptr = (uintptr_t)run->out;
    return run->out != NULL;
}
bool vrn_copy_props(uint64_t in, uint64_t out) { av_frame_copy_props(vrn_shell(out), vrn_shell(in)); return true; }
bool vrn_frame_free(uint64_t h) { AVFrame *f = vrn_shell(h); av_frame_free(&f); return true; }
bool vrn_frame_send(uint64_t h, uint64_t out, uint64_t *code)
{
    *code = ff_filter_frame(vrn_frame(h)->ctx->outputs[0], vrn_shell(out));
    return true;
}
bool vrn_input_status(uint64_t h, uint64_t *code, uint64_t *stamp)
{
    int value; int64_t pts;
    if (!ff_inlink_acknowledge_status(vrn_frame(h)->ctx->inputs[0], &value, &pts)) return false;
    *code = value; *stamp = pts; return true;
}
bool vrn_set_status(uint64_t h, uint64_t code, uint64_t pts)
{
    ff_outlink_set_status(vrn_frame(h)->ctx->outputs[0], (int)(int64_t)code, (int64_t)pts);
    return true;
}
bool vrn_wanted(uint64_t h, uint64_t *out) { *out = ff_outlink_frame_wanted(vrn_frame(h)->ctx->outputs[0]); return true; }
bool vrn_request(uint64_t h) { ff_inlink_request_frame(vrn_frame(h)->ctx->inputs[0]); return true; }
bool vrn_run_channel(uint64_t h, uint64_t i)
{
    RNFrame *run = vrn_frame(h);
    AudioRNNContext *s = run->ctx->priv;
    RNChannel r = {.s=s, .st=&s->st[i], .in=(const float *)run->in->extended_data[i],
                   .out=(float *)run->out->extended_data[i]};
    return vive_rn_channel((uintptr_t)&r, run->ctx->is_disabled);
}
static int rnnoise_channels(AVFilterContext *ctx, void *opaque, int job, int jobs)
{
    RNFrame *r = opaque;
    return vive_rn_slice((uintptr_t)r, job, jobs, r->out->ch_layout.nb_channels) ? 0 : AVERROR_BUG;
}
bool vrn_execute(uint64_t h, uint64_t in, uint64_t out, uint64_t jobs)
{
    RNFrame *run = vrn_frame(h);
    ff_filter_execute(run->ctx, rnnoise_channels, run, NULL, jobs);
    return true;
}
static int activate(AVFilterContext *ctx)
{
    RNFrame run = {.ctx=ctx};
    uint64_t status; AVFilterLink *out = ctx->outputs[0];
    return vive_rn_activate((uintptr_t)&run, out->ch_layout.nb_channels, ff_filter_get_nb_threads(ctx),
                            AVERROR(ENOMEM), FFERROR_NOT_READY, &status) ? (int)(int64_t)status : AVERROR_BUG;
}
#undef RN_BYTES
#undef RN_IN
#undef RN_PLANE
#undef RN_INPLANE
