/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdatomic.h>
#include "afftdn.h"
#include "libavutil/intfloat.h"
#include "profile_adapter.h"
#include "spectrum_adapter.h"

static AVFilterContext *dn_ctx(uint64_t raw) { return (AVFilterContext *)(uintptr_t)raw; }
static AudioFFTDeNoiseContext *dn_state(uint64_t raw) { return dn_ctx(raw)->priv; }
static AVFrame *dn_frame(uint64_t raw) { return (AVFrame *)(uintptr_t)raw; }

bool vdn_global_storage(uint64_t ctx, uint64_t channels, uint64_t step, uint64_t win, uint64_t fft, uint64_t bins)
{
    AudioFFTDeNoiseContext *s = dn_state(ctx);
    s->channels = channels;
    s->sample_advance = step;
    s->window_length = win;
    s->fft_length = s->fft_length2 = fft;
    s->buffer_length = fft * 2;
    s->bin_count = bins;
    s->dnch = av_calloc(channels, sizeof(*s->dnch));
    s->window = av_calloc(win, sizeof(*s->window));
    s->bin2band = av_calloc(bins, sizeof(*s->bin2band));
    return s->dnch && s->window && s->bin2band;
}

bool vdn_profile(uint64_t ctx) { return vdn_profile_setup(dn_state(ctx)); }

bool vdn_map_bins(uint64_t ctx, uint64_t *count)
{
    AudioFFTDeNoiseContext *s = dn_state(ctx);
    return vive_afftdn_bin_map((uint8_t *)s->bin2band, s->bin_count * sizeof(*s->bin2band),
                               av_float2int(s->sample_rate), s->fft_length2,
                               av_float2int(s->band_multiplier), HAVE_BIGENDIAN, count);
}

bool vdn_band_storage(uint64_t ctx, uint64_t count)
{
    AudioFFTDeNoiseContext *s = dn_state(ctx);
    s->number_of_bands = count;
    s->band_alpha = av_calloc(count, sizeof(*s->band_alpha));
    s->band_beta = av_calloc(count, sizeof(*s->band_beta));
    return s->band_alpha && s->band_beta;
}

bool vdn_channel_profile(uint64_t ctx, uint64_t ch, uint64_t *code)
{
    *code = vdn_profile_channel(dn_ctx(ctx), ch);
    return true;
}

static int allocate_channel(AudioFFTDeNoiseContext *s, DeNoiseChannel *dnch)
{
    int ret;
    int tx_type = s->format == AV_SAMPLE_FMT_FLTP ? AV_TX_FLOAT_RDFT : AV_TX_DOUBLE_RDFT;
    float fscale = 1.f;
    double dscale = 1.;
    const void *scale = s->format == AV_SAMPLE_FMT_FLTP ? (void *)&fscale : (void *)&dscale;
    dnch->amt = av_calloc(s->bin_count, sizeof(*dnch->amt));
    dnch->band_amt = av_calloc(s->number_of_bands, sizeof(*dnch->band_amt));
    dnch->band_excit = av_calloc(s->number_of_bands, sizeof(*dnch->band_excit));
    dnch->gain = av_calloc(s->bin_count, sizeof(*dnch->gain));
    dnch->smoothed_gain = av_calloc(s->bin_count, sizeof(*dnch->smoothed_gain));
    dnch->prior = av_calloc(s->bin_count, sizeof(*dnch->prior));
    dnch->prior_band_excit = av_calloc(s->number_of_bands, sizeof(*dnch->prior_band_excit));
    dnch->clean_data = av_calloc(s->bin_count, sizeof(*dnch->clean_data));
    dnch->noisy_data = av_calloc(s->bin_count, sizeof(*dnch->noisy_data));
    dnch->out_samples = av_calloc(s->buffer_length, sizeof(*dnch->out_samples));
    dnch->abs_var = av_calloc(s->bin_count, sizeof(*dnch->abs_var));
    dnch->rel_var = av_calloc(s->bin_count, sizeof(*dnch->rel_var));
    dnch->min_abs_var = av_calloc(s->bin_count, sizeof(*dnch->min_abs_var));
    dnch->fft_in = av_calloc(s->fft_length2, s->sample_size);
    dnch->fft_out = av_calloc(s->fft_length2 + 1, s->complex_sample_size);
    ret = av_tx_init(&dnch->fft, &dnch->tx_fn, tx_type, 0, s->fft_length2, scale, 0);
    if (ret < 0)
        return ret;
    ret = av_tx_init(&dnch->ifft, &dnch->itx_fn, tx_type, 1, s->fft_length2, scale, 0);
    if (ret < 0)
        return ret;
    dnch->spread_function = av_calloc(s->number_of_bands * s->number_of_bands,
                                      sizeof(*dnch->spread_function));

    if (!dnch->amt ||
        !dnch->band_amt ||
        !dnch->band_excit ||
        !dnch->gain ||
        !dnch->smoothed_gain ||
        !dnch->prior ||
        !dnch->prior_band_excit ||
        !dnch->clean_data ||
        !dnch->noisy_data ||
        !dnch->out_samples ||
        !dnch->fft_in ||
        !dnch->fft_out ||
        !dnch->abs_var ||
        !dnch->rel_var ||
        !dnch->min_abs_var ||
        !dnch->spread_function ||
        !dnch->fft ||
        !dnch->ifft)
        return AVERROR(ENOMEM);
    return 0;
}

bool vdn_channel_storage(uint64_t ctx, uint64_t ch, uint64_t *code)
{
    AudioFFTDeNoiseContext *s = dn_state(ctx);
    *code = allocate_channel(s,&s->dnch[ch]);
    return true;
}

bool vdn_free_channel(uint64_t ctx, uint64_t ch)
{
    DeNoiseChannel *dnch = &dn_state(ctx)->dnch[ch];
    av_freep(&dnch->amt);
    av_freep(&dnch->band_amt);
    av_freep(&dnch->band_excit);
    av_freep(&dnch->gain);
    av_freep(&dnch->smoothed_gain);
    av_freep(&dnch->prior);
    av_freep(&dnch->prior_band_excit);
    av_freep(&dnch->clean_data);
    av_freep(&dnch->noisy_data);
    av_freep(&dnch->out_samples);
    av_freep(&dnch->spread_function);
    av_freep(&dnch->abs_var);
    av_freep(&dnch->rel_var);
    av_freep(&dnch->min_abs_var);
    av_freep(&dnch->fft_in);
    av_freep(&dnch->fft_out);
    av_tx_uninit(&dnch->fft);
    av_tx_uninit(&dnch->ifft);
    return true;
}

bool vdn_spread(uint64_t ctx, uint64_t ch)
{
    AudioFFTDeNoiseContext *s = dn_state(ctx);
    DeNoiseChannel *d = &s->dnch[ch];
    const size_t n = s->number_of_bands;
    return vive_afftdn_spread((const uint8_t *)s->bin2band, s->bin_count * sizeof(int),
                              (uint8_t *)d->spread_function, n * n * sizeof(double),
                              (uint8_t *)d->band_excit, n * sizeof(double),
                              (uint8_t *)d->prior_band_excit, n * sizeof(double),
                              av_float2int(s->band_multiplier), HAVE_BIGENDIAN);
}

bool vdn_time_constants(uint64_t ctx)
{
    AudioFFTDeNoiseContext *s = dn_state(ctx);
    size_t bytes = s->number_of_bands * sizeof(double);
    return vive_afftdn_smoothing((const uint8_t *)s->bin2band, s->bin_count * sizeof(int),
                                 (uint8_t *)s->band_alpha, bytes, (uint8_t *)s->band_beta, bytes,
                                 av_float2int(s->sample_rate), s->sample_advance, s->fft_length2, HAVE_BIGENDIAN);
}

bool vdn_window_storage(uint64_t ctx)
{
    AudioFFTDeNoiseContext *s = dn_state(ctx);
    s->winframe = ff_get_audio_buffer(dn_ctx(ctx)->inputs[0], s->window_length);
    return s->winframe != NULL;
}

bool vdn_window_weights(uint64_t ctx)
{
    AudioFFTDeNoiseContext *s = dn_state(ctx);
    uint64_t weight, floor, sample_floor;
    if (!vive_afftdn_window((uint8_t *)s->window, s->window_length * sizeof(double),
                            s->fft_length, HAVE_BIGENDIAN, &weight, &floor, &sample_floor))
        return false;
    s->window_weight = av_int2double(weight);
    s->floor = av_int2double(floor);
    s->sample_floor = av_int2double(sample_floor);
    return true;
}

bool vdn_apply_options(uint64_t ctx, uint64_t ch)
{
    AudioFFTDeNoiseContext *s = dn_state(ctx);
    DeNoiseChannel *d = &s->dnch[ch];
    d->noise_reduction = s->noise_reduction;
    d->noise_floor = s->noise_floor;
    d->residual_floor = s->residual_floor;
    return true;
}

bool vdn_free_global(uint64_t ctx)
{
    AudioFFTDeNoiseContext *s = dn_state(ctx);
    av_freep(&s->window);
    av_freep(&s->bin2band);
    av_freep(&s->band_alpha);
    av_freep(&s->band_beta);
    av_frame_free(&s->winframe);
    av_freep(&s->dnch);
    s->channels = 0;
    return true;
}

static av_cold void uninit(AVFilterContext *ctx)
{
    AudioFFTDeNoiseContext *s = ctx->priv;
    vive_afftdn_release((uintptr_t)ctx, s->dnch ? s->channels : 0);
}

static int config_input(AVFilterLink *link)
{
    AVFilterContext *ctx = link->dst;
    AudioFFTDeNoiseContext *s = ctx->priv;
    uint64_t code;
    uninit(ctx);
    s->format = link->format;
    s->sample_rate = link->sample_rate;
    s->sample_size = av_get_bytes_per_sample(link->format);
    s->complex_sample_size = s->sample_size * 2;
    if (!vive_afftdn_config((uintptr_t)ctx, link->ch_layout.nb_channels, av_float2int(s->sample_rate),
                            AVERROR(ENOMEM), &code))
        return AVERROR_BUG;
    return (int)code;
}

bool vdn_info(uint64_t ctx, uint64_t *channels, uint64_t *threads, uint64_t *track,
              uint64_t *link, uint64_t *mode, uint64_t *disabled, uint64_t *capture, uint64_t *armed,
              uint64_t *blocks)
{
    AudioFFTDeNoiseContext *s = dn_state(ctx);
    *channels = s->channels;
    *threads = ff_filter_get_nb_threads(dn_ctx(ctx));
    *track = s->track_noise;
    *link = s->noise_floor_link;
    *mode = s->output_mode;
    *disabled = dn_ctx(ctx)->is_disabled;
    *capture = s->sample_noise_mode;
    *armed = s->sample_noise;
    *blocks = s->sample_noise_blocks;
    return true;
}

bool vdn_shift(uint64_t ctx, uint64_t input, uint64_t ch)
{
    AudioFFTDeNoiseContext *s = dn_state(ctx);
    AVFrame *f = dn_frame(input);
    return vive_afftdn_shift_input(f->extended_data[ch], f->nb_samples * s->sample_size,
                                   s->winframe->extended_data[ch], s->window_length * s->sample_size,
                                   s->sample_advance * s->sample_size);
}

bool vdn_read_floor(uint64_t ctx, uint64_t ch, uint64_t *floor, uint64_t *last)
{
    DeNoiseChannel *d = &dn_state(ctx)->dnch[ch];
    *floor = av_double2int(d->noise_floor);
    *last = av_double2int(d->last_noise_floor);
    return true;
}

bool vdn_store_floor(uint64_t ctx, uint64_t ch, uint64_t floor)
{
    dn_state(ctx)->dnch[ch].noise_floor = av_int2double(floor);
    return true;
}

bool vdn_parameters(uint64_t ctx, uint64_t ch, uint64_t update, uint64_t automatic)
{
    AudioFFTDeNoiseContext *s = dn_state(ctx);
    return vdn_set_parameters(s, &s->dnch[ch], update, automatic);
}

bool vdn_capture_reset(uint64_t ctx, uint64_t ch)
{
    return vdn_sample_reset(&dn_state(ctx)->dnch[ch]);
}

bool vdn_capture_block(uint64_t ctx, uint64_t ch)
{
    AudioFFTDeNoiseContext *s = dn_state(ctx);
    return vdn_sample_block(s, &s->dnch[ch], s->winframe, ch);
}

bool vdn_capture_finish(uint64_t ctx, uint64_t ch)
{
    return vdn_sample_finish(dn_ctx(ctx), &dn_state(ctx)->dnch[ch]);
}

bool vdn_capture_commit(uint64_t ctx, uint64_t mode, uint64_t enabled, uint64_t blocks)
{
    AudioFFTDeNoiseContext *s = dn_state(ctx);
    s->sample_noise_mode = mode;
    s->sample_noise = enabled;
    s->sample_noise_blocks = blocks;
    return true;
}

bool vdn_prepare_fft(uint64_t ctx, uint64_t ch)
{
    AudioFFTDeNoiseContext *s = dn_state(ctx);
    return vdn_sample_prepare(s, &s->dnch[ch], s->winframe, ch);
}

bool vdn_transform(uint64_t ctx, uint64_t ch, uint64_t inverse)
{
    AudioFFTDeNoiseContext *s = dn_state(ctx);
    DeNoiseChannel *d = &s->dnch[ch];
    if (inverse)
        d->itx_fn(d->ifft, d->fft_in, d->fft_out, s->complex_sample_size);
    else
        d->tx_fn(d->fft, d->fft_out, d->fft_in, s->sample_size);
    return true;
}

bool vdn_denoise(uint64_t ctx, uint64_t ch)
{
    AudioFFTDeNoiseContext *s = dn_state(ctx);
    return afftdn_process_spectrum(dn_ctx(ctx), &s->dnch[ch], s->track_noise);
}

bool vdn_synthesize(uint64_t ctx, uint64_t ch)
{
    AudioFFTDeNoiseContext *s = dn_state(ctx);
    return afftdn_synthesize(s, &s->dnch[ch]);
}

static int run_slice(AVFilterContext *ctx, void *opaque, int slice, int jobs)
{
    const AudioFFTDeNoiseContext *s = ctx->priv;
    if (vive_afftdn_slice((uintptr_t)ctx, s->channels, slice, jobs))
        return 0;
    atomic_store_explicit((atomic_int *)opaque, 1, memory_order_relaxed);
    return AVERROR_BUG;
}

bool vdn_execute(uint64_t ctx, uint64_t jobs)
{
    atomic_int failed = 0;
    ff_filter_execute(dn_ctx(ctx), run_slice, &failed, NULL, jobs);
    return !atomic_load_explicit(&failed, memory_order_relaxed);
}

bool vdn_render(uint64_t ctx, uint64_t output, uint64_t ch, uint64_t mode)
{
    AudioFFTDeNoiseContext *s = dn_state(ctx);
    AVFrame *out = dn_frame(output);
    return vive_afftdn_output(s->winframe->extended_data[ch], s->window_length * s->sample_size,
                              (uint8_t *)s->dnch[ch].out_samples, s->window_length * sizeof(double),
                              out->extended_data[ch], out->nb_samples * s->sample_size,
                              s->sample_advance, s->sample_size, mode, HAVE_BIGENDIAN);
}

bool vdn_writable(uint64_t frame, uint64_t *value)
{
    *value = av_frame_is_writable(dn_frame(frame));
    return true;
}

bool vdn_allocate(uint64_t ctx, uint64_t input, uint64_t *output)
{
    *output = (uintptr_t)ff_get_audio_buffer(dn_ctx(ctx)->outputs[0], dn_frame(input)->nb_samples);
    return *output != 0;
}

bool vdn_props(uint64_t source, uint64_t output)
{
    av_frame_copy_props(dn_frame(output), dn_frame(source));
    return true;
}

bool vdn_release(uint64_t raw)
{
    AVFrame *frame = dn_frame(raw);
    av_frame_free(&frame);
    return true;
}

bool vdn_send(uint64_t ctx, uint64_t frame, uint64_t *code)
{
    *code = ff_filter_frame(dn_ctx(ctx)->outputs[0], dn_frame(frame));
    return true;
}

bool vdn_downstream(uint64_t ctx, uint64_t *code)
{
    *code = ff_outlink_get_status(dn_ctx(ctx)->outputs[0]);
    return true;
}

bool vdn_stop(uint64_t ctx, uint64_t code)
{
    ff_inlink_set_status(dn_ctx(ctx)->inputs[0], code);
    return true;
}

bool vdn_consume(uint64_t ctx, uint64_t step, uint64_t *raw, uint64_t *code)
{
    AVFrame *frame = NULL;
    *code = ff_inlink_consume_samples(dn_ctx(ctx)->inputs[0], step, step, &frame);
    *raw = (uintptr_t)frame;
    return true;
}

bool vdn_queued(uint64_t ctx, uint64_t *count)
{
    *count = ff_inlink_queued_samples(dn_ctx(ctx)->inputs[0]);
    return true;
}

bool vdn_ready(uint64_t ctx)
{
    ff_filter_set_ready(dn_ctx(ctx), 10);
    return true;
}

bool vdn_ack(uint64_t ctx, uint64_t *present, uint64_t *code, uint64_t *pts)
{
    int status = 0;
    int64_t stamp = 0;
    *present = ff_inlink_acknowledge_status(dn_ctx(ctx)->inputs[0], &status, &stamp);
    *code = status;
    *pts = stamp;
    return true;
}

bool vdn_finish(uint64_t ctx, uint64_t code, uint64_t pts)
{
    ff_outlink_set_status(dn_ctx(ctx)->outputs[0], code, pts);
    return true;
}

bool vdn_wanted(uint64_t ctx, uint64_t *yes)
{
    *yes = ff_outlink_frame_wanted(dn_ctx(ctx)->outputs[0]);
    return true;
}

bool vdn_request(uint64_t ctx)
{
    ff_inlink_request_frame(dn_ctx(ctx)->inputs[0]);
    return true;
}

static int activate(AVFilterContext *ctx)
{
    AudioFFTDeNoiseContext *s = ctx->priv;
    uint64_t code;
    return vive_afftdn_activate((uintptr_t)ctx, s->sample_advance, FFERROR_NOT_READY, AVERROR(ENOMEM), &code)
           ? (int)code : AVERROR_BUG;
}

static int process_command(AVFilterContext *ctx, const char *cmd, const char *args,
                           char *response, int length, int flags)
{
    AudioFFTDeNoiseContext *s = ctx->priv;
    int ret = ff_filter_process_command(ctx, cmd, args, response, length, flags);
    if (ret < 0) return ret;
    return vive_afftdn_command((uintptr_t)ctx, s->channels, !strcmp(cmd,"sn") || !strcmp(cmd,"sample_noise"))
           ? 0 : AVERROR_BUG;
}
