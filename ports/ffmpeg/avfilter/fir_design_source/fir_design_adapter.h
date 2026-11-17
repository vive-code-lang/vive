/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "fir_design_source.h"
#include "vive_fir_adapter.h"
#include "libavutil/intfloat.h"

VIVE_FIR_HOST(afirsrc)
VIVE_FIR_TABLE_SOURCE(afirsrc, afirsrc, AudioFIRSourceContext, nb_taps, taps)

typedef struct ViveFirPoints {
    const char *text;
    float **values;
    int *count, *capacity;
} ViveFirPoints;

typedef struct ViveFirDesign {
    AVFilterContext *ctx;
    AudioFIRSourceContext *s;
    ViveFirPoints points[3];
} ViveFirDesign;

static inline ViveFirDesign *vfd(uint64_t host)
{
    return (ViveFirDesign *)(uintptr_t)host;
}

bool vfd_warn_even(uint64_t ctx, uint64_t count)
{
    av_log((AVFilterContext *)(uintptr_t)ctx, AV_LOG_WARNING,
           "Number of taps %d must be odd length.\n", (int)count);
    return true;
}

static av_cold int init(AVFilterContext *ctx)
{
    AudioFIRSourceContext *s = ctx->priv;
    uint64_t odd;
    if (!vive_fir_design_init((uintptr_t)ctx, s->nb_taps, &odd))
        return AVERROR_BUG;
    s->nb_taps = odd;
    return 0;
}

bool vfd_begin_list(uint64_t host, uint64_t column, uint64_t *present)
{
    ViveFirPoints *p = &vfd(host)->points[column];
    float *first = av_fast_realloc(NULL, p->capacity, sizeof(float));
    if (!first)
        return false;
    *p->values = first;
    *present = p->text != NULL;
    return true;
}

bool vfd_read_number(uint64_t host, uint64_t column, uint64_t offset,
                     uint64_t *bits, uint64_t *end, uint64_t *more)
{
    const char *text = vfd(host)->points[column].text;
    char *tail;
    *bits = av_double2int(av_strtod(text + offset, &tail));
    *end = tail - text;
    *more = *tail && tail[1];
    return true;
}

bool vfd_store_number(uint64_t host, uint64_t column, uint64_t index, uint64_t bits)
{
    ViveFirPoints *p = &vfd(host)->points[column];
    (*p->values)[index] = av_int2float(bits);
    *p->count = index + 1;
    return true;
}

bool vfd_reserve_list(uint64_t host, uint64_t column, uint64_t count)
{
    ViveFirPoints *p = &vfd(host)->points[column];
    float *grown = av_fast_realloc(*p->values, p->capacity, count * sizeof(float));
    if (!grown)
        return false;
    *p->values = grown;
    return true;
}

bool vfd_point_check(uint64_t host, uint64_t *reason)
{
    const AudioFIRSourceContext *s = vfd(host)->s;
    return vive_fir_design_points((const uint8_t *)s->freq, s->freq_size, s->nb_freq,
                                  s->nb_magnitude, s->nb_phase, HAVE_BIGENDIAN, reason);
}

bool vfd_log_issue(uint64_t host, uint64_t reason)
{
    static const char *const messages[] = {
        NULL, "Number of frequencies, magnitudes and phases must be same and >= 2.",
        "First frequency must be 0.", "Last frequency must be 1.",
        "Frequencies must be in increasing order.",
    };
    av_log(vfd(host)->ctx, AV_LOG_ERROR, "%s\n", messages[reason]);
    return true;
}

bool vfd_reserve_spectrum(uint64_t host, uint64_t size)
{
    AudioFIRSourceContext *s = vfd(host)->s;
    s->complexf = av_calloc(2 * size, sizeof(*s->complexf));
    return s->complexf != NULL;
}

bool vfd_open_inverse(uint64_t host, uint64_t size, uint64_t *ret)
{
    AudioFIRSourceContext *s = vfd(host)->s;
    const float scale = 1.f;
    *ret = av_tx_init(&s->tx_ctx, &s->tx_fn, AV_TX_FLOAT_FFT, 1, size, &scale, 0);
    return true;
}

bool vfd_reserve_taps(uint64_t host, uint64_t count)
{
    AudioFIRSourceContext *s = vfd(host)->s;
    s->taps = av_calloc(count, sizeof(*s->taps));
    return s->taps != NULL;
}

bool vfd_reserve_window(uint64_t host, uint64_t count)
{
    AudioFIRSourceContext *s = vfd(host)->s;
    s->win = av_calloc(count, sizeof(*s->win));
    return s->win != NULL;
}

bool vfd_fill_window(uint64_t host)
{
    AudioFIRSourceContext *s = vfd(host)->s;
    uint64_t overlap;
    return vive_afirsrc_window((uint8_t *)s->win, s->nb_taps * sizeof(float),
                           s->win_func, HAVE_BIGENDIAN, &overlap);
}

bool vfd_fill_spectrum(uint64_t host, uint64_t size)
{
    AudioFIRSourceContext *s = vfd(host)->s;
    return vive_fir_design_spectrum((const uint8_t *)s->freq, s->freq_size,
                                    (const uint8_t *)s->magnitude, s->magnitude_size,
                                    (const uint8_t *)s->phase, s->phase_size,
                                    (uint8_t *)s->complexf, size * sizeof(*s->complexf),
                                    s->nb_freq, size / 2, HAVE_BIGENDIAN);
}

bool vfd_inverse(uint64_t host, uint64_t size)
{
    AudioFIRSourceContext *s = vfd(host)->s;
    s->tx_fn(s->tx_ctx, s->complexf + size, s->complexf, sizeof(*s->complexf));
    return true;
}

bool vfd_fill_taps(uint64_t host, uint64_t size)
{
    AudioFIRSourceContext *s = vfd(host)->s;
    const size_t bytes = s->nb_taps * sizeof(float);
    return vive_fir_design_taps((const uint8_t *)(s->complexf + size), size * sizeof(*s->complexf),
                                (const uint8_t *)s->win, bytes, (uint8_t *)s->taps, bytes,
                                size, HAVE_BIGENDIAN);
}

bool vfd_start_clock(uint64_t host)
{
    vfd(host)->s->pts = 0;
    return true;
}

bool vfd_trig(uint64_t bits, uint64_t *cosine, uint64_t *sine)
{
    const float phase = av_int2float(bits);
    *cosine = av_float2int(cosf(phase));
    *sine = av_float2int(sinf(phase));
    return true;
}

static av_cold int config_output(AVFilterLink *out)
{
    AudioFIRSourceContext *s = out->src->priv;
    ViveFirDesign host = { out->src, s, {
        { s->freq_points_str, &s->freq, &s->nb_freq, &s->freq_size },
        { s->magnitude_str, &s->magnitude, &s->nb_magnitude, &s->magnitude_size },
        { s->phase_str, &s->phase, &s->nb_phase, &s->phase_size },
    } };
    uint64_t status;
    s->nb_freq = s->nb_magnitude = s->nb_phase = 0;
    return vive_fir_design_config((uintptr_t)&host, s->nb_taps, AVERROR(EINVAL),
                                  AVERROR(ENOMEM), &status) ? (int)(int64_t)status : AVERROR_BUG;
}
