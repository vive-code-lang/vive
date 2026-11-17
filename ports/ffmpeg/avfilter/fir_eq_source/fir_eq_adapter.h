/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "fir_eq_source.h"
#include "vive_fir_adapter.h"
#include "vive_fir_points.h"

VIVE_FIR_HOST(afireqsrc)
VIVE_FIR_TABLE_SOURCE(afireqsrc, afireqsrc, AudioFIRSourceContext, nb_taps, taps)

typedef struct ViveFirEq {
    AVFilterLink *out;
    AudioFIRSourceContext *s;
    ViveFirPointList points[2];
    char *default_bands;
} ViveFirEq;

static inline ViveFirEq *vfe(uint64_t host)
{
    return (ViveFirEq *)(uintptr_t)host;
}

VIVE_FIR_POINTS(vfe, vfe)

bool vfe_preset_bands(uint64_t host)
{
    ViveFirEq *eq = vfe(host);
    eq->s->nb_magnitude = FF_ARRAY_ELEMS(eq_presets[eq->s->preset].gains);
    eq->default_bands = av_strdup(DEFAULT_BANDS);
    eq->points[0].text = eq->default_bands;
    return eq->default_bands != NULL;
}

bool vfe_free_bands(uint64_t host)
{
    av_freep(&vfe(host)->default_bands);
    return true;
}

bool vfe_preset_gains(uint64_t host)
{
    AudioFIRSourceContext *s = vfe(host)->s;
    const EqPreset *preset = &eq_presets[s->preset];
    s->magnitude_size = (s->nb_magnitude + 1) * sizeof(*s->magnitude);
    s->magnitude = av_calloc(s->nb_magnitude + 1, sizeof(*s->magnitude));
    if (!s->magnitude)
        return false;
    return vive_afireqsrc_copy((const uint8_t *)preset->gains, sizeof(preset->gains),
                               (uint8_t *)s->magnitude, sizeof(preset->gains), 0);
}

bool vfe_counts(uint64_t host, uint64_t *bands, uint64_t *gains)
{
    const AudioFIRSourceContext *s = vfe(host)->s;
    *bands = s->nb_freq;
    *gains = s->nb_magnitude;
    return true;
}

bool vfe_invalid_points(uint64_t host)
{
    av_log(vfe(host)->out->src, AV_LOG_ERROR, "Number of bands and gains must be same and >= 2.\n");
    return true;
}

bool vfe_prepare_bands(uint64_t host, uint64_t size, uint64_t *factor)
{
    const ViveFirEq *eq = vfe(host);
    AudioFIRSourceContext *s = eq->s;
    return vive_fir_eq_bands((uint8_t *)s->freq, s->freq_size,
                             (uint8_t *)s->magnitude, s->magnitude_size,
                             s->nb_freq, eq->out->sample_rate, size, HAVE_BIGENDIAN, factor);
}

bool vfe_reserve_work(uint64_t host, uint64_t aligned)
{
    AudioFIRSourceContext *s = vfe(host)->s;
    s->complexf = av_calloc(aligned * 2, sizeof(*s->complexf));
    return s->complexf != NULL;
}

bool vfe_inverse_plan(uint64_t host, uint64_t size, uint64_t *status)
{
    AudioFIRSourceContext *s = vfe(host)->s;
    const float scale = 1.f;
    *status = av_tx_init(&s->itx_ctx, &s->itx_fn, AV_TX_FLOAT_FFT, 1, size, &scale, 0);
    return true;
}

bool vfe_forward_plan(uint64_t host, uint64_t size, uint64_t *status)
{
    AudioFIRSourceContext *s = vfe(host)->s;
    const float scale = 1.f;
    *status = av_tx_init(&s->tx_ctx, &s->tx_fn, AV_TX_FLOAT_FFT, 0, size, &scale, 0);
    return true;
}

bool vfe_reserve_taps(uint64_t host, uint64_t count)
{
    AudioFIRSourceContext *s = vfe(host)->s;
    s->taps = av_calloc(count, sizeof(*s->taps));
    return s->taps != NULL;
}

bool vfe_transform(uint8_t *data, size_t len, uint64_t host, uint64_t aligned, uint64_t inverse)
{
    AudioFIRSourceContext *s = vfe(host)->s;
    AVComplexFloat *bins = (AVComplexFloat *)data;
    if (inverse)
        s->itx_fn(s->itx_ctx, bins + aligned, bins, sizeof(float));
    else
        s->tx_fn(s->tx_ctx, bins, bins + aligned, sizeof(float));
    return true;
}

bool vfe_response(uint64_t host, uint64_t size, uint64_t aligned, uint64_t factor, uint64_t *status)
{
    AudioFIRSourceContext *s = vfe(host)->s;
    return vive_fir_eq_response((const uint8_t *)s->freq, s->freq_size,
                                (const uint8_t *)s->magnitude, s->magnitude_size,
                                (uint8_t *)s->complexf, 2 * aligned * sizeof(*s->complexf),
                                (uint8_t *)s->taps, s->nb_taps * sizeof(*s->taps),
                                host, s->nb_freq, s->interp, s->phaset, size, aligned,
                                factor, HAVE_BIGENDIAN, status);
}

bool vfe_start_clock(uint64_t host)
{
    vfe(host)->s->pts = 0;
    return true;
}

bool vfe_exp10(uint64_t x, uint64_t *out)
{
    *out = av_float2int(ff_exp10f(av_int2float(x)));
    return true;
}
bool vfe_log(uint64_t x, uint64_t *out)
{
    *out = av_float2int(logf(av_int2float(x)));
    return true;
}
bool vfe_exp(uint64_t x, uint64_t *out)
{
    *out = av_float2int(expf(av_int2float(x)));
    return true;
}
bool vfe_trig(uint64_t x, uint64_t *cosine, uint64_t *sine)
{
    const float phase = av_int2float(x);
    *cosine = av_float2int(cosf(phase));
    *sine = av_float2int(sinf(phase));
    return true;
}

static av_cold int config_eq_output(AVFilterLink *out)
{
    AudioFIRSourceContext *s = out->src->priv;
    ViveFirEq eq = { out, s, {
        { s->freq_points_str, &s->freq, &s->nb_freq, &s->freq_size },
        { s->magnitude_str, &s->magnitude, &s->nb_magnitude, &s->magnitude_size },
    } };
    uint64_t status;
    s->nb_freq = s->nb_magnitude = 0;
    return vive_fir_eq_config((uintptr_t)&eq, s->nb_taps, s->preset, av_cpu_max_align(),
                              AVERROR(EINVAL), AVERROR(ENOMEM), &status)
        ? (int)(int64_t)status : AVERROR_BUG;
}
