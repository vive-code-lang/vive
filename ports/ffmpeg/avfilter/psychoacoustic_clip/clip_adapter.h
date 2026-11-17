/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdatomic.h>
#include "psychoacoustic_clip.h"
#include "libavutil/intfloat.h"

static AVFilterContext *vpc_ctx(uint64_t raw) { return (AVFilterContext *)(uintptr_t)raw; }
static AudioPsyClipContext *vpc_state(uint64_t raw) { return vpc_ctx(raw)->priv; }
static AVFrame *vpc_frame(uint64_t raw) { return (AVFrame *)(uintptr_t)raw; }

bool vpc_storage(uint64_t raw, uint64_t n, uint64_t step, uint64_t bins, uint64_t rows, uint64_t channels)
{
    AVFilterLink *link = vpc_ctx(raw)->inputs[0];
    AudioPsyClipContext *s = vpc_state(raw);
    s->fft_size = n;
    s->overlap = step;
    s->num_psy_bins = bins;
    s->spread_table_rows = rows;
    s->channels = channels;
    s->window = av_calloc(n, sizeof(float));
    s->inv_window = av_calloc(n, sizeof(float));
    s->margin_curve = av_calloc(n / 2 + 1, sizeof(float));
    s->spread_table = av_calloc(rows * bins, sizeof(float));
    s->spread_table_index = av_calloc(bins, sizeof(*s->spread_table_index));
    s->spread_table_range = av_calloc(rows, sizeof(*s->spread_table_range));
    s->in_frame = ff_get_audio_buffer(link, n);
    s->out_dist_frame = ff_get_audio_buffer(link, n);
    s->windowed_frame = ff_get_audio_buffer(link, 2 * n);
    s->clipping_delta = ff_get_audio_buffer(link, 2 * n);
    s->spectrum_buf = ff_get_audio_buffer(link, 2 * n);
    s->mask_curve = ff_get_audio_buffer(link, n / 2 + 1);
    s->tx_ctx = av_calloc(channels, sizeof(*s->tx_ctx));
    s->itx_ctx = av_calloc(channels, sizeof(*s->itx_ctx));
    return s->window && s->inv_window && s->margin_curve && s->spread_table && s->spread_table_index &&
           s->spread_table_range && s->in_frame && s->out_dist_frame && s->windowed_frame && s->clipping_delta &&
           s->spectrum_buf && s->mask_curve && s->tx_ctx && s->itx_ctx;
}

bool vpc_tables(uint64_t raw)
{
    AVFilterContext *ctx = vpc_ctx(raw);
    AudioPsyClipContext *s = ctx->priv;
    size_t n = s->fft_size * sizeof(float), bins = s->num_psy_bins, rows = s->spread_table_rows;
    return vive_psy_window((uint8_t *)s->window, n, (uint8_t *)s->inv_window, n, HAVE_BIGENDIAN) &&
           vive_psy_margins((uint8_t *)s->margin_curve, (s->fft_size / 2 + 1) * sizeof(float),
                            s->fft_size, ctx->inputs[0]->sample_rate, HAVE_BIGENDIAN) &&
           vive_psy_spread((uint8_t *)s->spread_table, rows * bins * sizeof(float),
                           (uint8_t *)s->spread_table_range, rows * sizeof(*s->spread_table_range),
                           (uint8_t *)s->spread_table_index, bins * sizeof(*s->spread_table_index), bins, HAVE_BIGENDIAN);
}

bool vpc_plan(uint64_t raw, uint64_t ch, uint64_t inverse, uint64_t *code)
{
    AudioPsyClipContext *s = vpc_state(raw);
    float scale = 1;
    *code = av_tx_init(inverse ? &s->itx_ctx[ch] : &s->tx_ctx[ch], inverse ? &s->itx_fn : &s->tx_fn,
                       AV_TX_FLOAT_FFT, inverse, s->fft_size, &scale, 0);
    return true;
}

bool vpc_free_plan(uint64_t raw, uint64_t ch)
{
    AudioPsyClipContext *s = vpc_state(raw);
    if (s->tx_ctx) av_tx_uninit(&s->tx_ctx[ch]);
    if (s->itx_ctx) av_tx_uninit(&s->itx_ctx[ch]);
    return true;
}

bool vpc_free_storage(uint64_t raw)
{
    AudioPsyClipContext *s = vpc_state(raw);
    av_freep(&s->window); av_freep(&s->inv_window); av_freep(&s->margin_curve);
    av_freep(&s->spread_table); av_freep(&s->spread_table_index); av_freep(&s->spread_table_range);
    av_freep(&s->tx_ctx); av_freep(&s->itx_ctx);
    av_frame_free(&s->in_frame); av_frame_free(&s->out_dist_frame); av_frame_free(&s->windowed_frame);
    av_frame_free(&s->clipping_delta); av_frame_free(&s->spectrum_buf); av_frame_free(&s->mask_curve);
    return true;
}

bool vpc_prepare(uint64_t raw, uint64_t ch)
{
    AudioPsyClipContext *s = vpc_state(raw);
    size_t n = s->fft_size * sizeof(float);
    return vive_psy_prepare(s->in->extended_data[ch], s->in->nb_samples * sizeof(float), (uint8_t *)s->window, n,
                            s->in_frame->extended_data[ch], n, s->out_dist_frame->extended_data[ch], n,
                            s->windowed_frame->extended_data[ch], n, s->overlap, av_double2int(s->level_in), HAVE_BIGENDIAN);
}
bool vpc_layout(uint64_t raw, uint64_t ch, uint64_t bank, uint64_t contract, uint64_t normalize)
{
    AudioPsyClipContext *s = vpc_state(raw);
    uint8_t *data = (bank ? s->clipping_delta : s->windowed_frame)->extended_data[ch];
    size_t n = s->fft_size * sizeof(AVComplexFloat);
    return contract ? vive_psy_complex_to_real(data, n, normalize, HAVE_BIGENDIAN)
                    : vive_psy_real_to_complex(data, n, HAVE_BIGENDIAN);
}
bool vpc_transform(uint64_t raw, uint64_t ch, uint64_t bank, uint64_t inverse)
{
    AudioPsyClipContext *s = vpc_state(raw);
    uint8_t *samples = (bank ? s->clipping_delta : s->windowed_frame)->extended_data[ch];
    uint8_t *spectrum = s->spectrum_buf->extended_data[ch];
    if (inverse)
        s->itx_fn(s->itx_ctx[ch], samples, spectrum, sizeof(AVComplexFloat));
    else
        s->tx_fn(s->tx_ctx[ch], spectrum, samples, sizeof(AVComplexFloat));
    return true;
}
bool vpc_mask(uint64_t raw, uint64_t ch)
{
    AudioPsyClipContext *s = vpc_state(raw);
    size_t count = s->num_psy_bins, rows = s->spread_table_rows, bins = (s->fft_size / 2 + 1) * sizeof(float);
    return vive_psy_mask(s->spectrum_buf->extended_data[ch], s->fft_size * sizeof(AVComplexFloat),
                         (uint8_t *)s->spread_table, rows * count * sizeof(float),
                         (uint8_t *)s->spread_table_range, rows * sizeof(*s->spread_table_range),
                         (uint8_t *)s->spread_table_index, count * sizeof(*s->spread_table_index),
                         (uint8_t *)s->margin_curve, bins, s->mask_curve->extended_data[ch], bins, count, HAVE_BIGENDIAN);
}
bool vpc_peak(uint64_t raw, uint64_t ch, uint64_t initial, uint64_t *result)
{
    AudioPsyClipContext *s = vpc_state(raw);
    size_t n = s->fft_size * sizeof(float);
    return vive_psy_peak(s->windowed_frame->extended_data[ch], n, (uint8_t *)s->inv_window, n,
                         s->clipping_delta->extended_data[ch], n, av_double2int(s->clip_level), initial, HAVE_BIGENDIAN, result);
}
bool vpc_clear(uint64_t raw, uint64_t ch)
{
    AudioPsyClipContext *s = vpc_state(raw);
    memset(s->clipping_delta->extended_data[ch], 0, s->fft_size * sizeof(AVComplexFloat));
    return true;
}
bool vpc_clip(uint64_t raw, uint64_t ch, uint64_t boost)
{
    AudioPsyClipContext *s = vpc_state(raw);
    size_t n = s->fft_size * sizeof(float);
    return vive_psy_clip((uint8_t *)s->window, n, s->windowed_frame->extended_data[ch], n,
                         s->clipping_delta->extended_data[ch], n, av_double2int(s->clip_level), boost, HAVE_BIGENDIAN);
}
bool vpc_limit(uint64_t raw, uint64_t ch)
{
    AudioPsyClipContext *s = vpc_state(raw);
    return vive_psy_limit(s->spectrum_buf->extended_data[ch], s->fft_size * sizeof(AVComplexFloat),
                          s->mask_curve->extended_data[ch], (s->fft_size / 2 + 1) * sizeof(float), HAVE_BIGENDIAN);
}
bool vpc_shift(uint64_t raw, uint64_t ch, uint64_t original, uint64_t peak, uint64_t early)
{
    AudioPsyClipContext *s = vpc_state(raw);
    return vive_psy_mask_shift(s->mask_curve->extended_data[ch], (s->fft_size / 2 + 1) * sizeof(float),
                               original, peak, early, av_double2int(s->adaptive), HAVE_BIGENDIAN);
}
bool vpc_finish_plane(uint64_t raw, uint64_t ch)
{
    AudioPsyClipContext *s = vpc_state(raw);
    size_t n = s->fft_size * sizeof(float);
    return vive_psy_finish(s->clipping_delta->extended_data[ch], n, (uint8_t *)s->window, n,
                           s->in_frame->extended_data[ch], n, s->out_dist_frame->extended_data[ch], n,
                           s->out->extended_data[ch], s->overlap * sizeof(float), av_double2int(s->clip_level),
                           av_double2int(s->level_out), s->diff_only, s->auto_level, vpc_ctx(raw)->is_disabled, HAVE_BIGENDIAN);
}

bool vpc_allocate(uint64_t raw, uint64_t input, uint64_t hop, uint64_t *result)
{
    AVFilterContext *ctx = vpc_ctx(raw);
    AVFrame *in = vpc_frame(input), *out = ff_get_audio_buffer(ctx->outputs[0], hop);
    if (!out) return false;
    av_frame_copy_props(out, in);
    out->pts = in->pts;
    out->nb_samples = in->nb_samples;
    *result = (uintptr_t)out;
    return true;
}


bool vpc_release(uint64_t frame)
{
    AVFrame *f = vpc_frame(frame);
    av_frame_free(&f);
    return true;
}

bool vpc_send(uint64_t raw, uint64_t frame, uint64_t *status)
{
    *status = ff_filter_frame(vpc_ctx(raw)->outputs[0], vpc_frame(frame));
    return true;
}

bool vpc_downstream(uint64_t raw, uint64_t *status)
{
    *status = ff_outlink_get_status(vpc_ctx(raw)->outputs[0]);
    return true;
}
bool vpc_stop(uint64_t raw, uint64_t status)
{
    ff_inlink_set_status(vpc_ctx(raw)->inputs[0], (int)(int64_t)status);
    return true;
}
bool vpc_consume(uint64_t raw, uint64_t hop, uint64_t *input, uint64_t *status)
{
    AVFrame *frame = NULL;
    *status = ff_inlink_consume_samples(vpc_ctx(raw)->inputs[0], hop, hop, &frame);
    *input = (uintptr_t)frame;
    return true;
}
bool vpc_ack(uint64_t raw, uint64_t *present, uint64_t *code, uint64_t *pts)
{
    int status = 0;
    int64_t timestamp = AV_NOPTS_VALUE;
    *present = ff_inlink_acknowledge_status(vpc_ctx(raw)->inputs[0], &status, &timestamp);
    *code = status;
    *pts = timestamp;
    return true;
}
bool vpc_finish(uint64_t raw, uint64_t status, uint64_t pts)
{
    ff_outlink_set_status(vpc_ctx(raw)->outputs[0], (int)(int64_t)status, (int64_t)pts);
    return true;
}
bool vpc_wanted(uint64_t raw, uint64_t *wanted)
{
    *wanted = ff_outlink_frame_wanted(vpc_ctx(raw)->outputs[0]);
    return true;
}
bool vpc_request(uint64_t raw)
{
    ff_inlink_request_frame(vpc_ctx(raw)->inputs[0]);
    return true;
}


bool vpc_queued(uint64_t raw, uint64_t *count)
{
    *count = ff_inlink_queued_samples(vpc_ctx(raw)->inputs[0]);
    return true;
}
bool vpc_ready(uint64_t raw)
{
    ff_filter_set_ready(vpc_ctx(raw), 10);
    return true;
}


typedef struct PsyClipJob { atomic_bool refused; } PsyClipJob;
static int clip_slice(AVFilterContext *ctx, void *arg, int slice, int jobs)
{
    AudioPsyClipContext *s = ctx->priv;
    PsyClipJob *job = arg;
    if (vive_psy_slice((uintptr_t)ctx, s->channels, slice, jobs, s->iterations))
        return 0;
    atomic_store_explicit(&job->refused, true, memory_order_relaxed);
    return AVERROR_BUG;
}
bool vpc_execute(uint64_t raw, uint64_t input, uint64_t output, uint64_t jobs)
{
    AVFilterContext *ctx = vpc_ctx(raw);
    AudioPsyClipContext *s = ctx->priv;
    PsyClipJob job = { .refused = false };
    s->in = vpc_frame(input);
    s->out = vpc_frame(output);
    int ret = ff_filter_execute(ctx, clip_slice, &job, NULL, jobs);
    s->in = s->out = NULL;
    return ret >= 0 && !atomic_load_explicit(&job.refused, memory_order_relaxed);
}
static int config_input(AVFilterLink *link)
{
    uint64_t code;
    return vive_psy_setup((uintptr_t)link->dst, link->ch_layout.nb_channels, link->sample_rate, AVERROR(ENOMEM), &code)
           ? (int)(int64_t)code : AVERROR_BUG;
}
static int activate(AVFilterContext *ctx)
{
    AudioPsyClipContext *s = ctx->priv;
    uint64_t code;
    return vive_psy_activate((uintptr_t)ctx, s->channels, ff_filter_get_nb_threads(ctx), s->overlap, AVERROR(ENOMEM), &code)
           ? (int)(int64_t)code : AVERROR_BUG;
}
static void uninit(AVFilterContext *ctx)
{
    AudioPsyClipContext *s = ctx->priv;
    vive_psy_destroy((uintptr_t)ctx, s->channels);
}
