/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdatomic.h>
#include "libavutil/intfloat.h"
#include "spectral_stats.h"

static AVFilterContext *ss_ctx(uint64_t raw) { return (AVFilterContext *)(uintptr_t)raw; }
static AVFrame *ss_frame(uint64_t raw) { return (AVFrame *)(uintptr_t)raw; }
static AudioSpectralStatsContext *ss_state(uint64_t raw) { return ss_ctx(raw)->priv; }

bool ff_vive_spectral_stats_window(uint64_t ctx, uint64_t *hop)
{
    AudioSpectralStatsContext *s = ss_state(ctx);
    uint64_t overlap;
    s->window_func_lut = av_realloc_f(s->window_func_lut, s->win_size, sizeof(float));
    if (!s->window_func_lut ||
        !vive_spectral_stats_window((uint8_t *)s->window_func_lut, s->win_size * sizeof(float), s->win_func,
                                    av_float2int(s->overlap), HAVE_BIGENDIAN, hop, &overlap))
        return false;
    s->hop_size = *hop;
    s->overlap = av_int2float((uint32_t)overlap);
    return true;
}

bool ff_vive_spectral_stats_tables(uint64_t ctx)
{
    AudioSpectralStatsContext *s = ss_state(ctx);
    s->stats = av_calloc(s->nb_channels, sizeof(*s->stats));
    s->fft = av_calloc(s->nb_channels, sizeof(*s->fft));
    s->magnitude = av_calloc(s->nb_channels, sizeof(*s->magnitude));
    s->prev_magnitude = av_calloc(s->nb_channels, sizeof(*s->prev_magnitude));
    s->fft_in = av_calloc(s->nb_channels, sizeof(*s->fft_in));
    s->fft_out = av_calloc(s->nb_channels, sizeof(*s->fft_out));
    return s->stats && s->fft && s->magnitude && s->prev_magnitude && s->fft_in && s->fft_out;
}

bool ff_vive_spectral_stats_allocate_channel(uint64_t ctx, uint64_t ch, uint64_t *result)
{
    AudioSpectralStatsContext *s = ss_state(ctx);
    float scale = 1.f;
    int ret = av_tx_init(&s->fft[ch], &s->tx_fn, AV_TX_FLOAT_FFT, 0, s->win_size, &scale, 0);
    if (ret >= 0) {
        s->fft_in[ch] = av_calloc(s->win_size, sizeof(**s->fft_in));
        s->fft_out[ch] = av_calloc(s->win_size, sizeof(**s->fft_out));
        s->magnitude[ch] = av_calloc(s->win_size / 2, sizeof(float));
        s->prev_magnitude[ch] = av_calloc(s->win_size / 2, sizeof(float));
        if (!s->fft_in[ch] || !s->fft_out[ch] || !s->magnitude[ch] || !s->prev_magnitude[ch])
            ret = AVERROR(ENOMEM);
    }
    *result = ret;
    return true;
}

bool ff_vive_spectral_stats_history(uint64_t ctx)
{
    AudioSpectralStatsContext *s = ss_state(ctx);
    s->window = ff_get_audio_buffer(ss_ctx(ctx)->outputs[0], s->win_size);
    return s->window != NULL;
}

bool ff_vive_spectral_stats_free_channel(uint64_t ctx, uint64_t ch)
{
    AudioSpectralStatsContext *s = ss_state(ctx);
    if (s->fft) av_tx_uninit(&s->fft[ch]);
    if (s->fft_in) av_freep(&s->fft_in[ch]);
    if (s->fft_out) av_freep(&s->fft_out[ch]);
    if (s->magnitude) av_freep(&s->magnitude[ch]);
    if (s->prev_magnitude) av_freep(&s->prev_magnitude[ch]);
    return true;
}

bool ff_vive_spectral_stats_free_storage(uint64_t ctx)
{
    AudioSpectralStatsContext *s = ss_state(ctx);
    av_freep(&s->fft);
    av_freep(&s->fft_in);
    av_freep(&s->fft_out);
    av_freep(&s->magnitude);
    av_freep(&s->prev_magnitude);
    av_freep(&s->stats);
    av_freep(&s->window_func_lut);
    av_frame_free(&s->window);
    return true;
}

static int config_output(AVFilterLink *link)
{
    AudioSpectralStatsContext *s = link->src->priv;
    uint64_t result;
    s->nb_channels = link->ch_layout.nb_channels;
    return vive_spectral_stats_config((uintptr_t)link->src, s->nb_channels, AVERROR(ENOMEM), AVERROR(EINVAL), &result)
           ? (int)result : AVERROR_BUG;
}

static av_cold void uninit(AVFilterContext *ctx)
{
    const AudioSpectralStatsContext *s = ctx->priv;
    vive_spectral_stats_uninit((uintptr_t)ctx, s->nb_channels);
}

bool ff_vive_spectral_stats_prepare(uint64_t ctx, uint64_t input, uint64_t ch)
{
    AudioSpectralStatsContext *s = ss_state(ctx);
    AVFrame *in = ss_frame(input);
    size_t samples = s->win_size * sizeof(float);
    return vive_spectral_stats_prepare(in->extended_data[ch], in->nb_samples * sizeof(float),
                                       (const uint8_t *)s->window_func_lut, samples, s->window->extended_data[ch],
                                       samples, (uint8_t *)s->fft_in[ch], s->win_size * sizeof(AVComplexFloat),
                                       s->hop_size, HAVE_BIGENDIAN);
}

bool ff_vive_spectral_stats_transform(uint64_t ctx, uint64_t ch)
{
    AudioSpectralStatsContext *s = ss_state(ctx);
    s->tx_fn(s->fft[ch], s->fft_out[ch], s->fft_in[ch], sizeof(AVComplexFloat));
    return true;
}

bool ff_vive_spectral_stats_analyze(uint64_t ctx, uint64_t input, uint64_t ch)
{
    AudioSpectralStatsContext *s = ss_state(ctx);
    size_t bytes = (s->win_size / 2) * sizeof(float);
    if (!vive_spectral_stats_analyze((const uint8_t *)s->fft_out[ch], s->win_size * sizeof(AVComplexFloat),
                                     (const uint8_t *)s->prev_magnitude[ch], bytes, (uint8_t *)s->magnitude[ch], bytes,
                                     (uint8_t *)&s->stats[ch], sizeof(s->stats[ch]), s->win_size,
                                     ss_frame(input)->sample_rate, s->measure, HAVE_BIGENDIAN))
        return false;
    FFSWAP(float *, s->magnitude[ch], s->prev_magnitude[ch]);
    return true;
}

typedef struct SpectralStatsJob {
    AVFrame *input;
    atomic_bool refused;
} SpectralStatsJob;

static int run_slice(AVFilterContext *ctx, void *raw, int index, int jobs)
{
    SpectralStatsJob *job = raw;
    AudioSpectralStatsContext *s = ctx->priv;
    if (vive_spectral_stats_slice((uintptr_t)ctx, (uintptr_t)job->input, s->nb_channels, index, jobs))
        return 0;
    atomic_store_explicit(&job->refused, true, memory_order_relaxed);
    return AVERROR_BUG;
}

bool ff_vive_spectral_stats_execute(uint64_t ctx, uint64_t input, uint64_t jobs)
{
    SpectralStatsJob job = { .input = ss_frame(input) };
    ff_filter_execute(ss_ctx(ctx), run_slice, &job, NULL, jobs);
    return !atomic_load_explicit(&job.refused, memory_order_relaxed);
}

bool ff_vive_spectral_stats_report(uint64_t ctx, uint64_t output, uint64_t ch)
{
    AudioSpectralStatsContext *s = ss_state(ctx);
    return vive_spectral_stats_report(output, ch + 1, (const uint8_t *)&s->stats[ch], sizeof(s->stats[ch]),
                                      s->measure, HAVE_BIGENDIAN);
}

bool ff_vive_spectral_stats_write_tag(uint64_t output, uint64_t channel, const uint8_t *key, size_t bytes, uint64_t value)
{
    char name[128], text[128];
    snprintf(name, sizeof(name), "lavfi.aspectralstats.%u.%.*s", (unsigned)channel, (int)bytes, (const char *)key);
    snprintf(text, sizeof(text), "%g", av_int2float((uint32_t)value));
    av_dict_set(&ss_frame(output)->metadata, name, text, 0);
    return true;
}

bool ff_vive_spectral_stats_copy_props(uint64_t input, uint64_t output, uint64_t *code)
{
    *code = av_frame_copy_props(ss_frame(output), ss_frame(input));
    return true;
}

bool ff_vive_spectral_stats_copy_samples(uint64_t input, uint64_t output, uint64_t *code)
{
    *code = av_frame_copy(ss_frame(output), ss_frame(input));
    return true;
}

bool ff_vive_spectral_stats_writable(uint64_t frame, uint64_t *value)
{
    *value = av_frame_is_writable(ss_frame(frame));
    return true;
}

bool ff_vive_spectral_stats_allocate(uint64_t ctx, uint64_t input, uint64_t *output)
{
    *output = (uintptr_t)ff_get_audio_buffer(ss_ctx(ctx)->outputs[0], ss_frame(input)->nb_samples);
    return *output != 0;
}

bool ff_vive_spectral_stats_release(uint64_t raw)
{
    AVFrame *frame = ss_frame(raw);
    av_frame_free(&frame);
    return true;
}

bool ff_vive_spectral_stats_forward(uint64_t ctx, uint64_t frame, uint64_t *code)
{
    *code = ff_filter_frame(ss_ctx(ctx)->outputs[0], ss_frame(frame));
    return true;
}

bool ff_vive_spectral_stats_back_status(uint64_t ctx, uint64_t *code)
{
    *code = ff_outlink_get_status(ss_ctx(ctx)->outputs[0]);
    return true;
}

bool ff_vive_spectral_stats_stop(uint64_t ctx, uint64_t code)
{
    ff_inlink_set_status(ss_ctx(ctx)->inputs[0], code);
    return true;
}

bool ff_vive_spectral_stats_consume(uint64_t ctx, uint64_t step, uint64_t *raw, uint64_t *code)
{
    AVFrame *frame = NULL;
    *code = ff_inlink_consume_samples(ss_ctx(ctx)->inputs[0], step, step, &frame);
    *raw = (uintptr_t)frame;
    return true;
}

bool ff_vive_spectral_stats_queued(uint64_t ctx, uint64_t *count)
{
    *count = ff_inlink_queued_samples(ss_ctx(ctx)->inputs[0]);
    return true;
}

bool ff_vive_spectral_stats_ready(uint64_t ctx)
{
    ff_filter_set_ready(ss_ctx(ctx), 10);
    return true;
}

bool ff_vive_spectral_stats_ack(uint64_t ctx, uint64_t *present, uint64_t *code, uint64_t *pts)
{
    int status = 0;
    int64_t stamp = 0;
    *present = ff_inlink_acknowledge_status(ss_ctx(ctx)->inputs[0], &status, &stamp);
    *code = status;
    *pts = stamp;
    return true;
}

bool ff_vive_spectral_stats_finish(uint64_t ctx, uint64_t code, uint64_t pts)
{
    ff_outlink_set_status(ss_ctx(ctx)->outputs[0], code, pts);
    return true;
}

bool ff_vive_spectral_stats_wanted(uint64_t ctx, uint64_t *yes)
{
    *yes = ff_outlink_frame_wanted(ss_ctx(ctx)->outputs[0]);
    return true;
}

bool ff_vive_spectral_stats_request(uint64_t ctx)
{
    ff_inlink_request_frame(ss_ctx(ctx)->inputs[0]);
    return true;
}

static int activate(AVFilterContext *ctx)
{
    const AudioSpectralStatsContext *s = ctx->priv;
    uint64_t status;
    return vive_spectral_stats_activate((uintptr_t)ctx, s->hop_size, s->nb_channels, ff_filter_get_nb_threads(ctx),
                                        AVERROR(ENOMEM), FFERROR_NOT_READY, &status) ? (int)status : AVERROR_BUG;
}
