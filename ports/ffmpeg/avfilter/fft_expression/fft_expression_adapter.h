/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdatomic.h>
#include "libavutil/intfloat.h"
#include "fft_expression.h"

typedef struct SpectrumJob {
    AVFilterContext *ctx;
    int64_t pts;
    unsigned phase;
    atomic_bool refused;
} SpectrumJob;

static AVFilterContext *vfe_ctx(uint64_t raw) { return (AVFilterContext *)(uintptr_t)raw; }
static AFFTFiltContext *vfe_state(uint64_t raw) { return vfe_ctx(raw)->priv; }
static AVFrame *vfe_frame(uint64_t raw) { return (AVFrame *)(uintptr_t)raw; }

static double spectrum_component(void *priv, double x, double channel, int imaginary)
{
    AFFTFiltContext *s = priv;
    uint64_t bin, ch;
    if (!vive_spectral_index(av_double2int(x), s->window_size / 2, &bin) ||
        !vive_spectral_index(av_double2int(channel), s->channels - 1, &ch))
        return NAN;
    return imaginary ? s->fft_out[ch][bin].im : s->fft_out[ch][bin].re;
}

static double frequency_real(void *priv, double x, double ch) { return spectrum_component(priv, x, ch, 0); }
static double frequency_imag(void *priv, double x, double ch) { return spectrum_component(priv, x, ch, 1); }

bool vfe_tables(uint64_t raw, uint64_t *status)
{
    AFFTFiltContext *s = vfe_state(raw);
    int count = s->channels;
    s->fft = av_calloc(count, sizeof(*s->fft));
    s->ifft = av_calloc(count, sizeof(*s->ifft));
    s->fft_in = av_calloc(count, sizeof(*s->fft_in));
    s->fft_out = av_calloc(count, sizeof(*s->fft_out));
    s->fft_temp = av_calloc(count, sizeof(*s->fft_temp));
    s->real = av_calloc(count, sizeof(*s->real));
    s->imag = av_calloc(count, sizeof(*s->imag));
    *status = s->fft && s->ifft && s->fft_in && s->fft_out && s->fft_temp && s->real && s->imag
            ? 0 : AVERROR(ENOMEM);
    return true;
}

bool vfe_plan(uint64_t raw, uint64_t ch, uint64_t inverse, uint64_t *status)
{
    AFFTFiltContext *s = vfe_state(raw);
    float scale = 1.f;
    *status = av_tx_init(inverse ? &s->ifft[ch] : &s->fft[ch], inverse ? &s->itx_fn : &s->tx_fn,
                         AV_TX_FLOAT_FFT, inverse, s->window_size, &scale, 0);
    return true;
}

bool vfe_channel(uint64_t raw, uint64_t ch)
{
    AFFTFiltContext *s = vfe_state(raw);
    int count = FFALIGN(s->window_size, av_cpu_max_align());
    s->fft_in[ch] = av_calloc(count, sizeof(*s->fft_in[ch]));
    s->fft_out[ch] = av_calloc(count, sizeof(*s->fft_out[ch]));
    s->fft_temp[ch] = av_calloc(count, sizeof(*s->fft_temp[ch]));
    return s->fft_in[ch] && s->fft_out[ch] && s->fft_temp[ch];
}

bool vfe_compile(uint64_t raw, uint64_t ch, uint64_t part, const uint8_t *text, size_t bytes,
                 uint64_t start, uint64_t len, uint64_t *status)
{
    static const char *const names[] = { "real", "imag", NULL };
    static double (*const funcs[])(void *, double, double) = { frequency_real, frequency_imag, NULL };
    AFFTFiltContext *s = vfe_state(raw);
    char *token = len ? av_strndup((const char *)text + start, len) : NULL;
    if (len && !token) {
        *status = AVERROR(ENOMEM);
        return true;
    }
    *status = av_expr_parse(part ? &s->imag[ch] : &s->real[ch], token ? token : "1", var_names,
                            NULL, NULL, names, funcs, 0, vfe_ctx(raw));
    av_free(token);
    return true;
}

bool vfe_window(uint64_t raw, uint64_t *status)
{
    AVFilterContext *ctx = vfe_ctx(raw);
    AFFTFiltContext *s = ctx->priv;
    uint64_t hop, factor;
    s->window_func_lut = av_malloc_array(s->window_size, sizeof(*s->window_func_lut));
    *status = AVERROR(ENOMEM);
    if (!s->window_func_lut)
        return true;
    if (!vive_spectral_window((uint8_t *)s->window_func_lut, s->window_size * sizeof(float), s->win_func,
                              av_float2int(s->overlap), HAVE_BIGENDIAN, &hop, &factor))
        return false;
    if (!hop) {
        *status = AVERROR(EINVAL);
        return true;
    }
    s->hop_size = hop;
    s->synthesis_gain = factor;
    s->window = ff_get_audio_buffer(ctx->inputs[0], 2 * s->window_size);
    s->buffer = ff_get_audio_buffer(ctx->inputs[0], 2 * s->window_size);
    if (s->window && s->buffer)
        *status = 0;
    return true;
}

bool vfe_free_channel(uint64_t raw, uint64_t ch)
{
    AFFTFiltContext *s = vfe_state(raw);
    if (s->fft) av_tx_uninit(&s->fft[ch]);
    if (s->ifft) av_tx_uninit(&s->ifft[ch]);
    if (s->fft_in) av_freep(&s->fft_in[ch]);
    if (s->fft_out) av_freep(&s->fft_out[ch]);
    if (s->fft_temp) av_freep(&s->fft_temp[ch]);
    if (s->real) av_expr_free(s->real[ch]);
    if (s->imag) av_expr_free(s->imag[ch]);
    return true;
}

bool vfe_free_global(uint64_t raw)
{
    AFFTFiltContext *s = vfe_state(raw);
    av_freep(&s->fft);
    av_freep(&s->ifft);
    av_freep(&s->fft_in);
    av_freep(&s->fft_out);
    av_freep(&s->fft_temp);
    av_freep(&s->real);
    av_freep(&s->imag);
    av_freep(&s->window_func_lut);
    av_frame_free(&s->buffer);
    av_frame_free(&s->window);
    return true;
}

bool vfe_prepare(uint64_t raw, uint64_t input, uint64_t ch)
{
    AFFTFiltContext *s = vfe_state(raw);
    AVFrame *in = vfe_frame(input);
    return vive_spectral_prepare(in->extended_data[ch], in->nb_samples * sizeof(float),
                                 (const uint8_t *)s->window_func_lut, s->window_size * sizeof(float),
                                 s->window->extended_data[ch], s->window_size * sizeof(float),
                                 (uint8_t *)s->fft_in[ch], s->window_size * sizeof(AVComplexFloat),
                                 s->hop_size, HAVE_BIGENDIAN);
}

bool vfe_forward(uint64_t raw, uint64_t ch)
{
    AFFTFiltContext *s = vfe_state(raw);
    s->tx_fn(s->fft[ch], s->fft_out[ch], s->fft_in[ch], sizeof(AVComplexFloat));
    return true;
}

bool vfe_evaluate(uint64_t token, uint64_t ch, uint64_t n, uint64_t real, uint64_t imag,
                  uint64_t *re, uint64_t *im)
{
    SpectrumJob *job = (SpectrumJob *)(uintptr_t)token;
    AFFTFiltContext *s = job->ctx->priv;
    double values[VAR_VARS_NB] = { [VAR_SAMPLE_RATE] = job->ctx->inputs[0]->sample_rate, [VAR_BIN] = n,
                                   [VAR_NBBINS] = s->window_size / 2, [VAR_CHANNEL] = ch, [VAR_CHANNELS] = s->channels,
                                   [VAR_PTS] = job->pts, [VAR_REAL] = av_int2float(real), [VAR_IMAG] = av_int2float(imag) };
    *re = av_float2int((float)av_expr_eval(s->real[ch], values, s));
    *im = av_float2int((float)av_expr_eval(s->imag[ch], values, s));
    return true;
}

bool vfe_bins(uint64_t token, uint64_t ch)
{
    SpectrumJob *job = (SpectrumJob *)(uintptr_t)token;
    AFFTFiltContext *s = job->ctx->priv;
    size_t n = s->window_size * sizeof(AVComplexFloat);
    return vive_spectral_evaluate((const uint8_t *)s->fft_out[ch], n, (uint8_t *)s->fft_temp[ch], n,
                                  token, ch, job->ctx->is_disabled, HAVE_BIGENDIAN);
}

bool vfe_inverse(uint64_t raw, uint64_t ch)
{
    AFFTFiltContext *s = vfe_state(raw);
    s->itx_fn(s->ifft[ch], s->fft_out[ch], s->fft_temp[ch], sizeof(AVComplexFloat));
    return true;
}

bool vfe_overlap(uint64_t raw, uint64_t ch)
{
    AFFTFiltContext *s = vfe_state(raw);
    size_t n = s->window_size * sizeof(float);
    return vive_spectral_overlap((const uint8_t *)s->fft_out[ch], 2 * n, (const uint8_t *)s->window_func_lut, n,
                                 s->buffer->extended_data[ch], 2 * n, s->hop_size, s->synthesis_gain, HAVE_BIGENDIAN);
}

static int spectrum_slice(AVFilterContext *ctx, void *token, int slice, int slices)
{
    SpectrumJob *job = token;
    AFFTFiltContext *s = ctx->priv;
    if (vive_spectral_slice((uintptr_t)ctx, (uintptr_t)job, s->channels, slice, slices, job->phase))
        return 0;
    atomic_store_explicit(&job->refused, true, memory_order_relaxed);
    return AVERROR_BUG;
}

bool vfe_execute(uint64_t raw, uint64_t input, uint64_t phase, uint64_t jobs)
{
    SpectrumJob job = { .ctx = vfe_ctx(raw), .pts = vfe_frame(input)->pts, .phase = phase, .refused = false };
    return ff_filter_execute(job.ctx, spectrum_slice, &job, NULL, jobs) >= 0 &&
           !atomic_load_explicit(&job.refused, memory_order_relaxed);
}

bool vfe_allocate(uint64_t raw, uint64_t input, uint64_t *result)
{
    AVFilterContext *ctx = vfe_ctx(raw);
    AFFTFiltContext *s = ctx->priv;
    AVFrame *in = vfe_frame(input), *out = ff_get_audio_buffer(ctx->outputs[0], s->hop_size);
    if (!out)
        return false;
    av_frame_copy_props(out, in);
    out->nb_samples = in->nb_samples;
    *result = (uintptr_t)out;
    return true;
}

bool vfe_copy(uint64_t raw, uint64_t output, uint64_t ch)
{
    AFFTFiltContext *s = vfe_state(raw);
    memcpy(vfe_frame(output)->extended_data[ch], s->buffer->extended_data[ch], s->hop_size * sizeof(float));
    return true;
}

bool vfe_release(uint64_t frame)
{
    AVFrame *f = vfe_frame(frame);
    av_frame_free(&f);
    return true;
}

bool vfe_send(uint64_t raw, uint64_t frame, uint64_t *status)
{
    *status = ff_filter_frame(vfe_ctx(raw)->outputs[0], vfe_frame(frame));
    return true;
}

bool vfe_downstream(uint64_t raw, uint64_t *status)
{
    *status = ff_outlink_get_status(vfe_ctx(raw)->outputs[0]);
    return true;
}
bool vfe_stop(uint64_t raw, uint64_t status)
{
    ff_inlink_set_status(vfe_ctx(raw)->inputs[0], (int)(int64_t)status);
    return true;
}
bool vfe_consume(uint64_t raw, uint64_t hop, uint64_t *input, uint64_t *status)
{
    AVFrame *frame = NULL;
    *status = ff_inlink_consume_samples(vfe_ctx(raw)->inputs[0], hop, hop, &frame);
    *input = (uintptr_t)frame;
    return true;
}
bool vfe_ack(uint64_t raw, uint64_t *present, uint64_t *code, uint64_t *pts)
{
    int status = 0;
    int64_t timestamp = AV_NOPTS_VALUE;
    *present = ff_inlink_acknowledge_status(vfe_ctx(raw)->inputs[0], &status, &timestamp);
    *code = status;
    *pts = timestamp;
    return true;
}
bool vfe_finish(uint64_t raw, uint64_t status, uint64_t pts)
{
    ff_outlink_set_status(vfe_ctx(raw)->outputs[0], (int)(int64_t)status, (int64_t)pts);
    return true;
}
bool vfe_wanted(uint64_t raw, uint64_t *wanted)
{
    *wanted = ff_outlink_frame_wanted(vfe_ctx(raw)->outputs[0]);
    return true;
}
bool vfe_request(uint64_t raw)
{
    ff_inlink_request_frame(vfe_ctx(raw)->inputs[0]);
    return true;
}

static int config_input(AVFilterLink *link)
{
    AFFTFiltContext *s = link->dst->priv;
    const char *imag = s->img_str ? s->img_str : s->real_str;
    uint64_t status;
    s->channels = link->ch_layout.nb_channels;
    s->window_size = s->fft_size;
    return vive_spectral_setup((const uint8_t *)s->real_str, strlen(s->real_str), (const uint8_t *)imag, strlen(imag),
                               (uintptr_t)link->dst, s->channels, AVERROR(ENOMEM), &status) ? (int)(int64_t)status : AVERROR_BUG;
}
static int activate(AVFilterContext *ctx)
{
    AFFTFiltContext *s = ctx->priv;
    uint64_t status;
    return vive_spectral_activate((uintptr_t)ctx, s->channels, ff_filter_get_nb_threads(ctx), s->hop_size,
                                  AVERROR(ENOMEM), FFERROR_NOT_READY, &status) ? (int)(int64_t)status : AVERROR_BUG;
}
static av_cold void uninit(AVFilterContext *ctx)
{
    AFFTFiltContext *s = ctx->priv;
    vive_spectral_destroy((uintptr_t)ctx, s->channels);
}
