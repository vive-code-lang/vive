/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdatomic.h>
#include "spectral_dynamics.h"
#include "libavutil/intfloat.h"

static AVFilterContext *vsd_ctx(uint64_t raw) { return (AVFilterContext *)(uintptr_t)raw; }
static AudioDRCContext *vsd_state(uint64_t raw) { return vsd_ctx(raw)->priv; }
static AVFrame *vsd_frame(uint64_t raw) { return (AVFrame *)(uintptr_t)raw; }

bool vsd_store_plan(uint64_t raw, uint64_t size, uint64_t hop, uint64_t spacing)
{
    AudioDRCContext *s = vsd_state(raw);
    s->fft_size = size;
    s->hop = hop;
    s->bin_hz = spacing;
    return true;
}

bool vsd_buffers(uint64_t raw, uint64_t size, uint64_t bins)
{
    AVFilterContext *ctx = vsd_ctx(raw);
    AVFilterLink *link = ctx->inputs[0];
    AudioDRCContext *s = ctx->priv;
    s->channels = link->ch_layout.nb_channels;
    s->window = av_calloc(size, sizeof(*s->window));
    s->tx = av_calloc(s->channels, sizeof(*s->tx));
    s->inverse_tx = av_calloc(s->channels, sizeof(*s->inverse_tx));
    s->input_history = ff_get_audio_buffer(link, size);
    s->output_history = ff_get_audio_buffer(link, size);
    s->windowed = ff_get_audio_buffer(link, size);
    s->spectral = ff_get_audio_buffer(link, 2 * bins);
    s->envelope = ff_get_audio_buffer(link, bins);
    return s->window && s->tx && s->inverse_tx && s->input_history && s->output_history &&
           s->windowed && s->spectral && s->envelope;
}

bool vsd_window(uint64_t raw)
{
    AudioDRCContext *s = vsd_state(raw);
    return vive_adrc_window((uint8_t *)s->window, s->fft_size * sizeof(float), HAVE_BIGENDIAN);
}

bool vsd_plan(uint64_t raw, uint64_t ch, uint64_t inverse, uint64_t bits, uint64_t *status)
{
    AudioDRCContext *s = vsd_state(raw);
    float scale = av_int2float(bits);
    *status = av_tx_init(inverse ? &s->inverse_tx[ch] : &s->tx[ch], inverse ? &s->inverse_fn : &s->forward_fn,
                         AV_TX_FLOAT_RDFT, inverse, s->fft_size, &scale, 0);
    return true;
}

bool vsd_initial(uint64_t raw, uint64_t *status)
{
    AudioDRCContext *s = vsd_state(raw);
    *status = av_expr_parse(&s->expr, s->expr_str, var_names, NULL, NULL, NULL, NULL, 0, vsd_ctx(raw));
    return true;
}

bool vsd_free_channel(uint64_t raw, uint64_t ch)
{
    AudioDRCContext *s = vsd_state(raw);
    if (s->tx) av_tx_uninit(&s->tx[ch]);
    if (s->inverse_tx) av_tx_uninit(&s->inverse_tx[ch]);
    return true;
}

bool vsd_free_all(uint64_t raw)
{
    AudioDRCContext *s = vsd_state(raw);
    av_expr_free(s->expr);
    av_channel_layout_uninit(&s->ch_layout);
    av_freep(&s->tx); av_freep(&s->inverse_tx); av_freep(&s->window);
    av_frame_free(&s->input_history); av_frame_free(&s->output_history);
    av_frame_free(&s->windowed); av_frame_free(&s->spectral); av_frame_free(&s->envelope);
    return true;
}

bool vsd_option(uint64_t raw, uint64_t cmd, uint64_t arg, uint64_t result, uint64_t len,
                uint64_t flags, uint64_t *status)
{
    *status = ff_filter_process_command(vsd_ctx(raw), (const char *)(uintptr_t)cmd, (const char *)(uintptr_t)arg,
                                        (char *)(uintptr_t)result, len, flags);
    return true;
}

bool vsd_parse(uint64_t raw, uint64_t arg, uint64_t *handle, uint64_t *status)
{
    AVExpr *parsed = NULL;
    *status = av_expr_parse(&parsed, (const char *)(uintptr_t)arg, var_names,
                            NULL, NULL, NULL, NULL, 0, vsd_ctx(raw));
    *handle = (uintptr_t)parsed;
    return true;
}

bool vsd_free_transfer(uint64_t raw)
{
    av_expr_free((AVExpr *)(uintptr_t)raw);
    return true;
}

bool vsd_install_transfer(uint64_t raw, uint64_t handle)
{
    AudioDRCContext *s = vsd_state(raw);
    av_expr_free(s->expr);
    s->expr = (AVExpr *)(uintptr_t)handle;
    return true;
}

bool vsd_select(uint64_t raw, uint64_t all, uint64_t *status)
{
    AVFilterContext *ctx = vsd_ctx(raw);
    AudioDRCContext *s = ctx->priv;
    int code = av_channel_layout_copy(&s->ch_layout, &ctx->inputs[0]->ch_layout);
    if (code >= 0 && !all)
        av_channel_layout_from_string(&s->ch_layout, s->channels_to_filter);
    *status = code;
    return true;
}

bool vsd_allocate(uint64_t raw, uint64_t input, uint64_t hop, uint64_t *result)
{
    AVFilterContext *ctx = vsd_ctx(raw);
    AVFrame *in = vsd_frame(input), *out = ff_get_audio_buffer(ctx->outputs[0], hop);
    if (!out) return false;
    av_frame_copy_props(out, in);
    out->pts = in->pts;
    out->nb_samples = in->nb_samples;
    *result = (uintptr_t)out;
    return true;
}

bool vsd_capture(uint64_t raw, uint64_t input, uint64_t output, uint64_t rise, uint64_t fall)
{
    AVFilterContext *ctx = vsd_ctx(raw);
    AudioDRCContext *s = ctx->priv;
    s->input = vsd_frame(input); s->output = vsd_frame(output);
    s->rise = rise; s->fall = fall;
    s->sample_number = ff_filter_link(ctx->outputs[0])->sample_count_in;
    s->seconds = s->sample_number * (double)1 / ctx->outputs[0]->sample_rate;
    return true;
}

bool vsd_prepare(uint64_t raw, uint64_t ch)
{
    AudioDRCContext *s = vsd_state(raw);
    size_t size = s->fft_size * sizeof(float);
    return vive_adrc_prepare(s->input->extended_data[ch], s->input->nb_samples * sizeof(float), (uint8_t *)s->window, size,
                             s->input_history->extended_data[ch], size, s->windowed->extended_data[ch], size,
                             s->hop, HAVE_BIGENDIAN);
}
bool vsd_transform(uint64_t raw, uint64_t ch, uint64_t inverse)
{
    AudioDRCContext *s = vsd_state(raw);
    if (inverse)
        s->inverse_fn(s->inverse_tx[ch], s->windowed->extended_data[ch], s->spectral->extended_data[ch], sizeof(AVComplexFloat));
    else
        s->forward_fn(s->tx[ch], s->spectral->extended_data[ch], s->windowed->extended_data[ch], sizeof(float));
    return true;
}

bool vsd_target(uint64_t raw, uint64_t ch, uint64_t freq, uint64_t power, uint64_t *gain)
{
    AVFilterContext *ctx = vsd_ctx(raw);
    AudioDRCContext *s = ctx->priv;
    double values[VAR_VARS_NB] = { [VAR_CH] = ch, [VAR_SN] = s->sample_number, [VAR_NB_CHANNELS] = s->channels,
                                   [VAR_T] = s->seconds, [VAR_SR] = ctx->inputs[0]->sample_rate,
                                   [VAR_P] = av_int2float(power), [VAR_F] = av_int2float(freq) };
    *gain = av_float2int((float)av_expr_eval(s->expr, values, s));
    return true;
}

bool vsd_spectrum(uint64_t raw, uint64_t ch)
{
    AVFilterContext *ctx = vsd_ctx(raw);
    AudioDRCContext *s = ctx->priv;
    enum AVChannel id = av_channel_layout_channel_from_index(&ctx->inputs[0]->ch_layout, ch);
    size_t bins = (s->fft_size / 2 + 1) * sizeof(float);
    return vive_adrc_spectrum(s->spectral->extended_data[ch], 2 * bins, s->envelope->extended_data[ch], bins, raw,
                              ch, av_channel_layout_index_from_channel(&s->ch_layout, id) < 0,
                              s->bin_hz, s->rise, s->fall, HAVE_BIGENDIAN);
}

bool vsd_reconstruct(uint64_t raw, uint64_t ch)
{
    AVFilterContext *ctx = vsd_ctx(raw);
    AudioDRCContext *s = ctx->priv;
    size_t size = s->fft_size * sizeof(float);
    return vive_adrc_reconstruct(s->windowed->extended_data[ch], size, (uint8_t *)s->window, size,
                                s->input_history->extended_data[ch], size, s->output_history->extended_data[ch], size,
                                s->output->extended_data[ch], s->hop * sizeof(float), s->hop, ctx->is_disabled, HAVE_BIGENDIAN);
}

typedef struct DynamicsJob { atomic_bool refused; } DynamicsJob;

static int dynamics_slice(AVFilterContext *ctx, void *arg, int number, int jobs)
{
    DynamicsJob *job = arg;
    AudioDRCContext *s = ctx->priv;
    if (vive_adrc_slice((uintptr_t)ctx, s->channels, number, jobs)) return 0;
    atomic_store_explicit(&job->refused, true, memory_order_relaxed);
    return AVERROR_BUG;
}
bool vsd_execute(uint64_t raw, uint64_t jobs)
{
    AVFilterContext *ctx = vsd_ctx(raw);
    AudioDRCContext *s = ctx->priv;
    DynamicsJob job = { .refused = false };
    int ret = ff_filter_execute(ctx, dynamics_slice, &job, NULL, jobs);
    s->input = s->output = NULL;
    return ret >= 0 && !atomic_load_explicit(&job.refused, memory_order_relaxed);
}

bool vsd_release(uint64_t frame)
{
    AVFrame *f = vsd_frame(frame);
    av_frame_free(&f);
    return true;
}

bool vsd_send(uint64_t raw, uint64_t frame, uint64_t *status)
{
    *status = ff_filter_frame(vsd_ctx(raw)->outputs[0], vsd_frame(frame));
    return true;
}

bool vsd_downstream(uint64_t raw, uint64_t *status)
{
    *status = ff_outlink_get_status(vsd_ctx(raw)->outputs[0]);
    return true;
}
bool vsd_stop(uint64_t raw, uint64_t status)
{
    ff_inlink_set_status(vsd_ctx(raw)->inputs[0], (int)(int64_t)status);
    return true;
}
bool vsd_consume(uint64_t raw, uint64_t hop, uint64_t *input, uint64_t *status)
{
    AVFrame *frame = NULL;
    *status = ff_inlink_consume_samples(vsd_ctx(raw)->inputs[0], hop, hop, &frame);
    *input = (uintptr_t)frame;
    return true;
}
bool vsd_ack(uint64_t raw, uint64_t *present, uint64_t *code, uint64_t *pts)
{
    int status = 0;
    int64_t timestamp = AV_NOPTS_VALUE;
    *present = ff_inlink_acknowledge_status(vsd_ctx(raw)->inputs[0], &status, &timestamp);
    *code = status;
    *pts = timestamp;
    return true;
}
bool vsd_finish(uint64_t raw, uint64_t status, uint64_t pts)
{
    ff_outlink_set_status(vsd_ctx(raw)->outputs[0], (int)(int64_t)status, (int64_t)pts);
    return true;
}
bool vsd_wanted(uint64_t raw, uint64_t *wanted)
{
    *wanted = ff_outlink_frame_wanted(vsd_ctx(raw)->outputs[0]);
    return true;
}
bool vsd_request(uint64_t raw)
{
    ff_inlink_request_frame(vsd_ctx(raw)->inputs[0]);
    return true;
}

bool vsd_queued(uint64_t raw, uint64_t *count)
{
    *count = ff_inlink_queued_samples(vsd_ctx(raw)->inputs[0]);
    return true;
}
bool vsd_ready(uint64_t raw)
{
    ff_filter_set_ready(vsd_ctx(raw), 10);
    return true;
}

static int config_input(AVFilterLink *link)
{
    uint64_t code;
    return vive_adrc_setup((uintptr_t)link->dst, link->sample_rate, link->ch_layout.nb_channels, AVERROR(ENOMEM), &code)
           ? (int)(int64_t)code : AVERROR_BUG;
}
static int activate(AVFilterContext *ctx)
{
    AudioDRCContext *s = ctx->priv;
    uint64_t code;
    return vive_adrc_activate((uint8_t *)s->channels_to_filter, strlen(s->channels_to_filter),
                              (uintptr_t)ctx, ctx->inputs[0]->sample_rate, s->channels, ff_filter_get_nb_threads(ctx),
                              s->hop, av_double2int(s->attack_ms), av_double2int(s->release_ms), AVERROR(ENOMEM), &code)
           ? (int)(int64_t)code : AVERROR_BUG;
}
static void uninit(AVFilterContext *ctx)
{
    AudioDRCContext *s = ctx->priv;
    vive_adrc_destroy((uintptr_t)ctx, s->channels);
}
static int process_command(AVFilterContext *ctx, const char *cmd, const char *arg, char *res, int size, int flags)
{
    uint64_t code;
    AudioDRCContext *s = ctx->priv;
    return vive_adrc_command((const uint8_t *)cmd, strlen(cmd), (const uint8_t *)s->expr_str, strlen(s->expr_str),
                             (const uint8_t *)arg, strlen(arg),
                             (uintptr_t)ctx, (uintptr_t)cmd, (uintptr_t)arg, (uintptr_t)res, size, flags, &code)
           ? (int)(int64_t)code : AVERROR_BUG;
}
