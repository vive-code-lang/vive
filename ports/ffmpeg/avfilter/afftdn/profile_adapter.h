/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AFFTDN_PROFILE_ADAPTER_H
#define VIVE_AFFTDN_PROFILE_ADAPTER_H
#include "profile.h"
#include "libavutil/intfloat.h"

#define VAP_READ(p, n) ((const uint8_t *)(p)), (size_t)(n)
#define VAP_WRITE(p, n) ((uint8_t *)(p)), (size_t)(n)
#define VAP_RARRAY(p) VAP_READ(p, sizeof(p))
#define VAP_WARRAY(p) VAP_WRITE(p, sizeof(p))

typedef struct ViveAfftdnNoiseList {
    AVFilterContext *ctx;
    char *copy, *next, *save;
} ViveAfftdnNoiseList;

bool vap_custom_start(uint64_t host, uint64_t *present)
{
    ViveAfftdnNoiseList *list = (ViveAfftdnNoiseList *)(uintptr_t)host;
    AudioFFTDeNoiseContext *s = list->ctx->priv;
    list->next = list->copy = av_strdup(s->band_noise_str);
    *present = list->copy != NULL;
    return true;
}

bool vap_custom_next(uint64_t host, uint64_t *found, uint64_t *bits)
{
    ViveAfftdnNoiseList *list = (ViveAfftdnNoiseList *)(uintptr_t)host;
    char *arg = av_strtok(list->next, "| ", &list->save);
    float value = 0.f;
    list->next = NULL;
    *found = arg && av_sscanf(arg, "%f", &value) == 1;
    if (arg && !*found)
        av_log(list->ctx, AV_LOG_ERROR, "Custom band noise must be float.\n");
    *bits = av_float2int(value);
    return true;
}

bool vap_custom_done(uint64_t host)
{
    ViveAfftdnNoiseList *list = (ViveAfftdnNoiseList *)(uintptr_t)host;
    av_free(list->copy);
    return true;
}

bool vap_profile_log(uint64_t host, uint64_t mode, uint64_t bits)
{
    AVFilterContext *ctx = (AVFilterContext *)(uintptr_t)host;
    if (mode == 0)
        av_log(ctx, AV_LOG_INFO, "bn=");
    else if (mode == 1)
        av_log(ctx, AV_LOG_INFO, "%f ", av_int2double(bits));
    else
        av_log(ctx, AV_LOG_INFO, "\n");
    return true;
}

static bool vdn_profile_setup(AudioFFTDeNoiseContext *s)
{
    uint64_t count;
    if (!vive_afftdn_profile_setup(VAP_WARRAY(s->band_centre), VAP_WARRAY(s->noise_band_edge),
                                   VAP_WARRAY(s->matrix_a), VAP_WARRAY(s->matrix_b),
                                   VAP_WARRAY(s->matrix_c), s->fft_length,
                                   av_float2int(s->sample_rate), HAVE_BIGENDIAN, &count))
        return false;
    s->noise_band_count = count;
    return true;
}

static int vdn_profile_channel(AVFilterContext *ctx, int ch)
{
    AudioFFTDeNoiseContext *s = ctx->priv;
    ViveAfftdnNoiseList list = { .ctx = ctx };
    uint64_t valid;
    return vive_afftdn_profile_channel(VAP_RARRAY(s->band_centre), VAP_WARRAY(s->dnch[ch].band_noise),
                                       s->noise_type, (uintptr_t)&list, HAVE_BIGENDIAN, &valid) && valid
        ? 0 : AVERROR_BUG;
}

static bool vdn_set_parameters(AudioFFTDeNoiseContext *s, DeNoiseChannel *d, int update, int update_auto)
{
    const size_t bytes = s->bin_count * sizeof(double);
    /* Each channel may fit its Nyquist point on a separate filter worker. */
    double vector[SOLVE_SIZE];
    double state[] = { d->noise_floor, d->residual_floor, d->noise_reduction, d->last_noise_floor,
                       d->last_residual_floor, d->last_noise_reduction, d->max_gain,
                       d->max_var, d->gain_scale };
    if (!vive_afftdn_profile_parameters(VAP_RARRAY(s->band_centre), VAP_RARRAY(d->band_noise),
                                        VAP_RARRAY(s->matrix_a), VAP_RARRAY(s->matrix_b),
                                        VAP_WARRAY(vector), VAP_WARRAY(d->noise_band_auto_var),
                                        VAP_WRITE(d->rel_var, bytes), VAP_WRITE(d->abs_var, bytes),
                                        VAP_WRITE(d->min_abs_var, bytes), VAP_WARRAY(state),
                                        s->fft_length, av_float2int(s->sample_rate),
                                        av_double2int(s->floor), s->track_residual,
                                        update, update_auto, HAVE_BIGENDIAN))
        return false;
    d->last_noise_floor = state[3];
    d->last_residual_floor = state[4];
    d->last_noise_reduction = state[5];
    d->max_gain = state[6];
    d->max_var = state[7];
    d->gain_scale = state[8];
    return true;
}

static bool vdn_sample_reset(DeNoiseChannel *d)
{
    return vive_afftdn_sample_reset(VAP_WARRAY(d->noise_band_norm), VAP_WARRAY(d->noise_band_avr),
                                    VAP_WARRAY(d->noise_band_avi), VAP_WARRAY(d->noise_band_var),
                                    HAVE_BIGENDIAN);
}

static bool vdn_sample_prepare(AudioFFTDeNoiseContext *s, DeNoiseChannel *d, AVFrame *in, int ch)
{
    return vive_afftdn_sample_window(VAP_READ(in->extended_data[ch], s->window_length * s->sample_size),
                                     VAP_READ(s->window, s->window_length * sizeof(*s->window)),
                                     VAP_WRITE(d->fft_in, s->fft_length2 * s->sample_size),
                                     s->window_length, s->fft_length2,
                                     s->format == AV_SAMPLE_FMT_FLTP, HAVE_BIGENDIAN);
}

static bool vdn_sample_block(AudioFFTDeNoiseContext *s, DeNoiseChannel *d, AVFrame *in, int ch)
{
    if (!vdn_sample_prepare(s, d, in, ch))
        return false;
    d->tx_fn(d->fft, d->fft_out, d->fft_in, s->sample_size);
    return vive_afftdn_sample_accumulate(VAP_READ(d->fft_out, (s->fft_length2 + 1) * s->complex_sample_size),
                                         VAP_RARRAY(s->noise_band_edge), VAP_WARRAY(d->noise_band_norm),
                                         VAP_WARRAY(d->noise_band_avr), VAP_WARRAY(d->noise_band_avi),
                                         VAP_WARRAY(d->noise_band_var), s->fft_length2,
                                         av_double2int(s->sample_floor), s->format == AV_SAMPLE_FMT_FLTP,
                                         HAVE_BIGENDIAN);
}

static bool vdn_sample_finish(AVFilterContext *ctx, DeNoiseChannel *d)
{
    AudioFFTDeNoiseContext *s = ctx->priv;
    double sample[NB_PROFILE_BANDS];
    return vive_afftdn_sample_finish(VAP_RARRAY(s->matrix_a), VAP_RARRAY(s->matrix_b),
                                     VAP_RARRAY(s->matrix_c), VAP_RARRAY(d->noise_band_norm),
                                     VAP_WARRAY(d->noise_band_avr), VAP_WARRAY(d->noise_band_avi),
                                     VAP_WARRAY(d->noise_band_var), VAP_WARRAY(d->noise_band_auto_var),
                                     VAP_WARRAY(sample), VAP_WARRAY(s->vector_b), VAP_WARRAY(d->band_noise),
                                     s->noise_band_count, av_double2int(s->floor),
                                     (uintptr_t)ctx, HAVE_BIGENDIAN);
}

#undef VAP_READ
#undef VAP_WRITE
#undef VAP_RARRAY
#undef VAP_WARRAY
#endif
