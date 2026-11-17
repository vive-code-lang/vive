/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Synchronous access to SwrContext, AudioData descriptors, and installed
 * FFmpeg callbacks. All handles point into the active public API call. */
#include "swr_stream_vive.h"
#include "libavutil/intfloat.h"

static SwrContext *swr_stream_ctx(uint64_t ctx) { return (SwrContext *)(uintptr_t)ctx; }
static AudioData *swr_stream_audio(uint64_t audio) { return (AudioData *)(uintptr_t)audio; }

bool ff_vive_swr_reserve(uint64_t audio, uint64_t samples, uint64_t *result)
{
    *result = swri_realloc_audio(swr_stream_audio(audio), (int)samples);
    return true;
}

bool ff_vive_swr_capacity(uint64_t audio, uint64_t *samples)
{
    *samples = swr_stream_audio(audio)->count;
    return true;
}

bool ff_vive_swr_queue_state(uint64_t ctx, uint64_t *index, uint64_t *count)
{
    SwrContext *s = swr_stream_ctx(ctx);
    *index = s->in_buffer_index;
    *count = s->in_buffer_count;
    return true;
}

bool ff_vive_swr_set_queue(uint64_t ctx, uint64_t index, uint64_t count)
{
    SwrContext *s = swr_stream_ctx(ctx);
    s->in_buffer_index = index;
    s->in_buffer_count = count;
    return true;
}

bool ff_vive_swr_queue(uint64_t ctx, uint64_t *queue)
{
    *queue = (uintptr_t)&swr_stream_ctx(ctx)->in_buffer;
    return true;
}

bool ff_vive_swr_child_dsp(uint64_t ctx, uint64_t dest, uint64_t dest_n,
                           uint64_t source, uint64_t source_n, uint64_t *result)
{
    *result = swr_convert_internal(swr_stream_ctx(ctx), swr_stream_audio(dest),
                                   dest_n, swr_stream_audio(source), source_n);
    return true;
}

bool ff_vive_swr_planes(uint64_t ctx, uint64_t *input, uint64_t *output)
{
    SwrContext *s = swr_stream_ctx(ctx);
    *input = (uintptr_t)&s->in;
    *output = (uintptr_t)&s->out;
    return true;
}

bool ff_vive_swr_flags(uint64_t ctx, uint64_t *initialized, uint64_t *has_filter, uint64_t *flushed)
{
    SwrContext *s = swr_stream_ctx(ctx);
    *initialized = swr_is_initialized(s);
    *has_filter = !!s->resample;
    *flushed = s->flushed;
    return true;
}

bool ff_vive_swr_init_error(uint64_t ctx, uint64_t *result)
{
    av_log(swr_stream_ctx(ctx), AV_LOG_ERROR, "Context has not been initialized\n");
    *result = AVERROR(EINVAL);
    return true;
}

bool ff_vive_swr_pending_drop(uint64_t ctx, uint64_t *pending)
{
    *pending = swr_stream_ctx(ctx)->drop_output;
    return true;
}

bool ff_vive_swr_set_drop(uint64_t ctx, uint64_t pending)
{
    swr_stream_ctx(ctx)->drop_output = pending;
    return true;
}

bool ff_vive_swr_drop_audio(uint64_t ctx, uint64_t *audio)
{
    *audio = (uintptr_t)&swr_stream_ctx(ctx)->drop_temp;
    return true;
}

bool ff_vive_swr_discard(uint64_t ctx, uint64_t audio, uint64_t limit,
                         uint64_t input, uint64_t samples, uint64_t *result)
{
    uint8_t *out[SWR_CH_MAX];
    reversefill_audiodata(swr_stream_audio(audio), out);
    *result = swr_convert(swr_stream_ctx(ctx), out, limit, (const uint8_t *const *)(uintptr_t)input, samples);
    return true;
}

bool ff_vive_swr_flush(uint64_t ctx)
{
    SwrContext *s = swr_stream_ctx(ctx);
    s->resampler->flush(s);
    return true;
}

bool ff_vive_swr_set_flushed(uint64_t ctx)
{
    SwrContext *s = swr_stream_ctx(ctx);
    s->resample_in_constraint = 0;
    s->flushed = 1;
    return true;
}

bool ff_vive_swr_clock(uint64_t ctx, uint64_t *pts, uint64_t *rate)
{
    SwrContext *s = swr_stream_ctx(ctx);
    *pts = s->outpts;
    *rate = s->in_sample_rate;
    return true;
}

bool ff_vive_swr_set_pts(uint64_t ctx, uint64_t pts)
{
    swr_stream_ctx(ctx)->outpts = pts;
    return true;
}

bool ff_vive_swr_log_drop(uint64_t ctx, uint64_t count)
{
    av_log(swr_stream_ctx(ctx), AV_LOG_VERBOSE, "discarding %d audio samples\n", (int)count);
    return true;
}

bool ff_vive_swr_drop_buffered(uint64_t ctx, uint64_t count, uint64_t *result)
{
    const uint8_t *empty[SWR_CH_MAX] = { 0 };
    *result = swr_convert(swr_stream_ctx(ctx), NULL, count, empty, 0);
    return true;
}

bool ff_vive_swr_silence_audio(uint64_t ctx, uint64_t *audio)
{
    *audio = (uintptr_t)&swr_stream_ctx(ctx)->silence;
    return true;
}

bool ff_vive_swr_clear_audio(uint64_t audio, uint64_t count)
{
    AudioData *a = swr_stream_audio(audio);
    av_samples_set_silence(a->ch, 0, count, a->ch_count, a->fmt);
    return true;
}

bool ff_vive_swr_inject(uint64_t ctx, uint64_t audio, uint64_t count, uint64_t *result)
{
    uint8_t *in[SWR_CH_MAX];
    SwrContext *s = swr_stream_ctx(ctx);
    reversefill_audiodata(swr_stream_audio(audio), in);
    av_log(s, AV_LOG_VERBOSE, "adding %d audio samples of silence\n", (int)count);
    *result = swr_convert(s, NULL, 0, (const uint8_t **)in, count);
    return true;
}

bool ff_vive_swr_prime(uint64_t ctx, uint64_t queue, uint64_t input, uint64_t samples, uint64_t *border)
{
    SwrContext *s = swr_stream_ctx(ctx);
    *border = s->resampler->invert_initial_buffer(s->resample, swr_stream_audio(queue),
                                                  swr_stream_audio(input), samples,
                                                  &s->in_buffer_index, &s->in_buffer_count);
    return true;
}

bool ff_vive_swr_filter_span(uint64_t ctx, uint64_t dest, uint64_t dest_n,
                             uint64_t source, uint64_t source_n, uint64_t readable, uint64_t *written, uint64_t *used)
{
    SwrContext *s = swr_stream_ctx(ctx);
    int consumed = 0;
    /* This descriptor is a stack view. Some vector FIRs read padded zero taps. */
    swr_stream_audio(source)->count = readable;
    *written = s->resampler->multiple_resample(s->resample, swr_stream_audio(dest), dest_n,
                                               swr_stream_audio(source), source_n, &consumed);
    *used = consumed;
    return true;
}

bool ff_vive_swr_constrained(uint64_t ctx, uint64_t *yes)
{
    *yes = swr_stream_ctx(ctx)->resample_in_constraint;
    return true;
}

bool ff_vive_swr_set_constraint(uint64_t ctx, uint64_t value)
{
    swr_stream_ctx(ctx)->resample_in_constraint = value;
    return true;
}

bool ff_vive_swr_modes(uint64_t ctx, uint64_t *whole, uint64_t *first, uint64_t *filter,
                       uint64_t *matrix, uint64_t *mapping)
{
    SwrContext *s = swr_stream_ctx(ctx);
    *whole = !!s->full_convert;
    *first = s->resample_first;
    *filter = !!s->resample;
    *matrix = s->rematrix;
    *mapping = !!s->channel_map;
    return true;
}

bool ff_vive_swr_formats(uint64_t ctx, uint64_t *inner, uint64_t *outer_in, uint64_t *outer_out,
                         uint64_t *in_planar, uint64_t *out_planar, uint64_t *output_bits)
{
    SwrContext *s = swr_stream_ctx(ctx);
    *inner = s->int_sample_fmt;
    *outer_in = s->in_sample_fmt;
    *outer_out = s->out_sample_fmt;
    *in_planar = s->in.planar;
    *out_planar = s->out.planar;
    *output_bits = s->dither.output_sample_bits;
    return true;
}

bool ff_vive_swr_work_planes(uint64_t ctx, uint64_t *post, uint64_t *mid, uint64_t *pre)
{
    SwrContext *s = swr_stream_ctx(ctx);
    *post = (uintptr_t)&s->postin;
    *mid = (uintptr_t)&s->midbuf;
    *pre = (uintptr_t)&s->preout;
    return true;
}

bool ff_vive_swr_clone(uint64_t dest, uint64_t src)
{
    *swr_stream_audio(dest) = *swr_stream_audio(src);
    return true;
}

bool ff_vive_swr_convert_plane(uint64_t ctx, uint64_t kind, uint64_t dest, uint64_t source, uint64_t count)
{
    SwrContext *s = swr_stream_ctx(ctx);
    AudioConvert *converters[] = { s->full_convert, s->in_convert, s->out_convert };
    swri_audio_convert(converters[kind], swr_stream_audio(dest), swr_stream_audio(source), count);
    return true;
}

bool ff_vive_swr_filter_planes(uint64_t ctx, uint64_t dest, uint64_t space, uint64_t src, uint64_t samples,
                               uint64_t *count)
{
    *count = resample(swr_stream_ctx(ctx), swr_stream_audio(dest), space, swr_stream_audio(src), samples);
    return true;
}

bool ff_vive_swr_matrix_planes(uint64_t ctx, uint64_t dest, uint64_t src, uint64_t count, uint64_t must_copy)
{
    swri_rematrix(swr_stream_ctx(ctx), swr_stream_audio(dest), swr_stream_audio(src), count, must_copy);
    return true;
}

bool ff_vive_swr_noise_settings(uint64_t ctx, uint64_t *method, uint64_t *pos, uint64_t *simd)
{
    SwrContext *s = swr_stream_ctx(ctx);
    *method = s->dither.method;
    *pos = s->dither.noise_pos;
    *simd = !!s->mix_2_1_simd;
    return true;
}

bool ff_vive_swr_noise_buffers(uint64_t ctx, uint64_t *temp, uint64_t *noise)
{
    SwrContext *s = swr_stream_ctx(ctx);
    *temp = (uintptr_t)&s->dither.temp;
    *noise = (uintptr_t)&s->dither.noise;
    return true;
}

bool ff_vive_swr_geometry(uint64_t audio, uint64_t *channels, uint64_t *width)
{
    AudioData *a = swr_stream_audio(audio);
    *channels = a->ch_count;
    *width = a->bps;
    return true;
}

bool ff_vive_swr_noise_generate(uint64_t ctx, uint64_t noise, uint64_t channel, uint64_t seed,
                                uint64_t *code)
{
    AudioData *a = swr_stream_audio(noise);
    *code = swri_get_dither(swr_stream_ctx(ctx), a->ch[channel], a->count, seed, a->fmt);
    return true;
}

bool ff_vive_swr_noise_add(uint64_t ctx, uint64_t dest, uint64_t src, uint64_t noise, uint64_t channel,
                           uint64_t offset, uint64_t noise_offset, uint64_t count, uint64_t simd)
{
    SwrContext *s = swr_stream_ctx(ctx);
    mix_2_1_func_type *mix = simd ? s->mix_2_1_simd : s->mix_2_1_f;
    const void *one = simd ? (void *)&s->native_simd_one : (void *)&s->native_one;
    mix(swr_stream_audio(dest)->ch[channel] + offset, swr_stream_audio(src)->ch[channel] + offset,
        swr_stream_audio(noise)->ch[channel] + noise_offset, one, 0, 0, count);
    return true;
}

bool ff_vive_swr_noise_shape(uint64_t ctx, uint64_t dest, uint64_t src, uint64_t noise, uint64_t count)
{
    SwrContext *s = swr_stream_ctx(ctx);
    AudioData *out = swr_stream_audio(dest), *in = swr_stream_audio(src), *n = swr_stream_audio(noise);
    switch (s->int_sample_fmt) {
    case AV_SAMPLE_FMT_S16P: swri_noise_shaping_int16(s, out, in, n, count); break;
    case AV_SAMPLE_FMT_S32P: swri_noise_shaping_int32(s, out, in, n, count); break;
    case AV_SAMPLE_FMT_FLTP: swri_noise_shaping_float(s, out, in, n, count); break;
    case AV_SAMPLE_FMT_DBLP: swri_noise_shaping_double(s, out, in, n, count); break;
    default: break;
    }
    return true;
}

bool ff_vive_swr_set_noise_pos(uint64_t ctx, uint64_t pos)
{
    swr_stream_ctx(ctx)->dither.noise_pos = pos;
    return true;
}

bool ff_vive_swr_allocation_samples(uint64_t audio, uint64_t *samples)
{
    AudioData *a = swr_stream_audio(audio);
    *samples = FFALIGN((size_t)a->count * a->bps, ALIGN) / a->bps;
    return true;
}

bool ff_vive_swr_query_state(uint64_t ctx, uint64_t *filter, uint64_t *supports,
                             uint64_t *count, uint64_t *rate)
{
    SwrContext *s = swr_stream_ctx(ctx);
    *filter = s->resampler && s->resample;
    *supports = s->resampler && s->resampler->get_out_samples;
    *count = s->in_buffer_count;
    *rate = s->in_sample_rate;
    return true;
}

bool ff_vive_swr_backend_delay(uint64_t ctx, uint64_t base, uint64_t *value)
{
    SwrContext *s = swr_stream_ctx(ctx);
    *value = s->resampler->get_delay(s, (int64_t)base);
    return true;
}

bool ff_vive_swr_backend_limit(uint64_t ctx, uint64_t samples, uint64_t *limit)
{
    SwrContext *s = swr_stream_ctx(ctx);
    *limit = s->resampler->get_out_samples(s, (int)samples);
    return true;
}

bool ff_vive_swr_can_compensate(uint64_t ctx, uint64_t *yes)
{
    *yes = !!swr_stream_ctx(ctx)->resampler->set_compensation;
    return true;
}

bool ff_vive_swr_start_filter(uint64_t ctx, uint64_t *code)
{
    SwrContext *s = swr_stream_ctx(ctx);
    s->flags |= SWR_FLAG_RESAMPLE;
    *code = swr_init(s);
    return true;
}

bool ff_vive_swr_backend_compensate(uint64_t ctx, uint64_t delta, uint64_t distance, uint64_t *code)
{
    SwrContext *s = swr_stream_ctx(ctx);
    *code = s->resampler->set_compensation(s->resample, (int)delta, (int)distance);
    return true;
}

bool ff_vive_swr_time_state(uint64_t ctx, uint64_t *first, uint64_t *pts, uint64_t *input_rate,
                            uint64_t *output_rate, uint64_t *pending)
{
    SwrContext *s = swr_stream_ctx(ctx);
    *first = s->firstpts;
    *pts = s->outpts;
    *input_rate = s->in_sample_rate;
    *output_rate = s->out_sample_rate;
    *pending = s->drop_output;
    return true;
}

bool ff_vive_swr_time_config(uint64_t ctx, uint64_t *minimum, uint64_t *hard,
                             uint64_t *duration, uint64_t *maximum)
{
    SwrContext *s = swr_stream_ctx(ctx);
    *minimum = av_float2int(s->min_compensation);
    *hard = av_float2int(s->min_hard_compensation);
    *duration = av_float2int(s->soft_compensation_duration);
    *maximum = av_float2int(s->max_soft_compensation);
    return true;
}

bool ff_vive_swr_initialize_pts(uint64_t ctx, uint64_t pts)
{
    SwrContext *s = swr_stream_ctx(ctx);
    s->firstpts = s->outpts = pts;
    return true;
}

bool ff_vive_swr_handle_drift(uint64_t ctx, uint64_t samples, uint64_t inject, uint64_t *code)
{
    SwrContext *s = swr_stream_ctx(ctx);
    *code = inject ? swr_inject_silence(s, (int)samples) : swr_drop_output(s, (int)samples);
    return true;
}

bool ff_vive_swr_drift_error(uint64_t ctx, uint64_t seconds)
{
    av_log(swr_stream_ctx(ctx), AV_LOG_ERROR, "Failed to compensate for timestamp delta of %f\n",
           av_int2double(seconds));
    return true;
}

bool ff_vive_swr_soft_drift(uint64_t ctx, uint64_t seconds, uint64_t comp, uint64_t duration)
{
    SwrContext *s = swr_stream_ctx(ctx);
    av_log(s, AV_LOG_VERBOSE, "compensating audio timestamp drift:%f compensation:%d in:%d\n",
           av_int2double(seconds), (int)comp, (int)duration);
    swr_set_compensation(s, (int)comp, (int)duration);
    return true;
}

bool ff_vive_swr_audio_layout(uint64_t audio, uint64_t *channels, uint64_t *width, uint64_t *planar,
                              uint64_t *cap)
{
    AudioData *a = swr_stream_audio(audio);
    *channels = a->ch_count;
    *width = a->bps;
    *planar = a->planar;
    *cap = a->count;
    return true;
}

bool ff_vive_swr_audio_allocate(uint64_t audio, uint64_t stride, uint64_t channels, uint64_t *allocated)
{
    AudioData *a = swr_stream_audio(audio);
    uint8_t *data = av_calloc(stride, channels);
    if (data)
        a->data = data;
    *allocated = !!data;
    return true;
}

bool ff_vive_swr_place_channel(uint64_t audio, uint64_t channel, uint64_t offset)
{
    AudioData *a = swr_stream_audio(audio);
    a->ch[channel] = a->data + offset;
    return true;
}

bool ff_vive_swr_copy_bytes(uint64_t dest, uint64_t dest_channel, uint64_t src, uint64_t src_channel,
                            uint64_t count)
{
    memcpy(swr_stream_audio(dest)->ch[dest_channel], swr_stream_audio(src)->ch[src_channel], count);
    return true;
}

bool ff_vive_swr_release_data(uint64_t audio)
{
    av_freep(&swr_stream_audio(audio)->data);
    return true;
}

bool ff_vive_swr_set_capacity(uint64_t audio, uint64_t cap)
{
    swr_stream_audio(audio)->count = cap;
    return true;
}

bool ff_vive_swr_channel_array(uint64_t audio, uint64_t *table)
{
    *table = (uintptr_t)swr_stream_audio(audio)->ch;
    return true;
}

bool ff_vive_swr_clear_channels(uint64_t audio)
{
    AudioData *a = swr_stream_audio(audio);
    memset(a->ch, 0, sizeof(a->ch));
    return true;
}

bool ff_vive_swr_transfer_pointer(uint64_t dest, uint64_t channel, uint64_t src, uint64_t src_channel,
                                  uint64_t offset)
{
    uint8_t **out = (uint8_t **)(uintptr_t)dest;
    uint8_t *const *in = (uint8_t *const *)(uintptr_t)src;
    out[channel] = in[src_channel] + (ptrdiff_t)offset;
    return true;
}

bool ff_vive_swr_table_copy(uint64_t dest, uint64_t src, uint64_t channels)
{
    memcpy((void *)(uintptr_t)dest, (const void *)(uintptr_t)src, channels * sizeof(uint8_t *));
    return true;
}

bool ff_vive_swr_is_planar(uint64_t audio, uint64_t *value)
{
    *value = swr_stream_audio(audio)->planar;
    return true;
}

#include "swr_setup_io.h"
#include "swr_lifetime_io.h"
