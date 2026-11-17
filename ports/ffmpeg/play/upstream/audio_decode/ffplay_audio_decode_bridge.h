/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg 8.1.1 fftools/ffplay.c. Copyright (c) 2003 Fabrice Bellard. */
#include "libavutil/intfloat.h"
#include <vive_ffplay_audio_decode.h>
#include <ffplay_audio_decode_abi.h>

static VideoState *ad_state(uint64_t state) { return (VideoState *)(uintptr_t)state; }
static Frame *ad_frame(uint64_t frame) { return (Frame *)(uintptr_t)frame; }

bool ffplay_ad_master(uint64_t state, uint64_t *type)
{
    *type = get_master_sync_type(ad_state(state));
    return true;
}

bool ffplay_ad_clocks(uint64_t state, uint64_t *audio, uint64_t *primary)
{
    VideoState *is = ad_state(state);
    *audio = av_double2int(get_clock(&is->audclk));
    *primary = av_double2int(get_master_clock(is));
    return true;
}

bool ffplay_ad_history(uint64_t state, uint64_t *sum, uint64_t *coef, uint64_t *count,
                       uint64_t *threshold, uint64_t *rate)
{
    VideoState *is = ad_state(state);
    *sum = av_double2int(is->audio_diff_cum);
    *coef = av_double2int(is->audio_diff_avg_coef);
    *count = (int64_t)is->audio_diff_avg_count;
    *threshold = av_double2int(is->audio_diff_threshold);
    *rate = (int64_t)is->audio_src.freq;
    return true;
}

bool ffplay_ad_save_sum(uint64_t state, uint64_t sum)
{
    ad_state(state)->audio_diff_cum = av_int2double(sum);
    return true;
}

bool ffplay_ad_save_count(uint64_t state, uint64_t count)
{
    ad_state(state)->audio_diff_avg_count = (int)count;
    return true;
}

bool ffplay_ad_sync_log(uint64_t state, uint64_t diff, uint64_t average, uint64_t change)
{
    VideoState *is = ad_state(state);
    av_log(NULL, AV_LOG_TRACE, "diff=%f adiff=%f sample_diff=%d apts=%0.3f %f\n",
           av_int2double(diff), av_int2double(average), (int)change, is->audio_clock, is->audio_diff_threshold);
    return true;
}

bool ffplay_ad_paused(uint64_t state, uint64_t *value)
{
    *value = ad_state(state)->paused;
    return true;
}

bool ffplay_ad_timed_wait(uint64_t *value)
{
#ifdef _WIN32
    *value = 1;
#else
    *value = 0;
#endif
    return true;
}

bool ffplay_ad_queue_remaining(uint64_t state, uint64_t *count)
{
    *count = (int64_t)frame_queue_nb_remaining(&ad_state(state)->sampq);
    return true;
}

bool ffplay_ad_wait_state(uint64_t state, uint64_t *now, uint64_t *callback, uint64_t *capacity, uint64_t *rate)
{
    VideoState *is = ad_state(state);
    *now = av_gettime_relative();
    *callback = audio_callback_time;
    *capacity = is->audio_hw_buf_size;
    *rate = (int64_t)is->audio_tgt.bytes_per_sec;
    return true;
}

bool ffplay_ad_wait_one_ms(void)
{
    av_usleep(1000);
    return true;
}

bool ffplay_ad_peek(uint64_t state, uint64_t *frame)
{
    *frame = (uintptr_t)frame_queue_peek_readable(&ad_state(state)->sampq);
    return true;
}

bool ffplay_ad_advance(uint64_t state)
{
    frame_queue_next(&ad_state(state)->sampq);
    return true;
}

bool ffplay_ad_serials(uint64_t state, uint64_t frame, uint64_t *serial, uint64_t *current)
{
    *serial = (int64_t)ad_frame(frame)->serial;
    *current = (int64_t)ad_state(state)->audioq.serial;
    return true;
}

bool ffplay_ad_frame_params(uint64_t frame, uint64_t *channels, uint64_t *samples, uint64_t *format, uint64_t *rate)
{
    const AVFrame *f = ad_frame(frame)->frame;
    *channels = (int64_t)f->ch_layout.nb_channels;
    *samples = (int64_t)f->nb_samples;
    *format = (int64_t)f->format;
    *rate = (int64_t)f->sample_rate;
    return true;
}

bool ffplay_ad_source_params(uint64_t state, uint64_t *format, uint64_t *rate)
{
    const struct AudioParams *p = &ad_state(state)->audio_src;
    *format = (int64_t)p->fmt;
    *rate = (int64_t)p->freq;
    return true;
}

bool ffplay_ad_target_params(uint64_t state, uint64_t *channels, uint64_t *format, uint64_t *rate)
{
    const struct AudioParams *p = &ad_state(state)->audio_tgt;
    *channels = (int64_t)p->ch_layout.nb_channels;
    *format = (int64_t)p->fmt;
    *rate = (int64_t)p->freq;
    return true;
}

bool ffplay_ad_same_layout(uint64_t state, uint64_t frame)
{
    return !av_channel_layout_compare(&ad_frame(frame)->frame->ch_layout, &ad_state(state)->audio_src.ch_layout);
}

bool ffplay_ad_has_resampler(uint64_t state, uint64_t *value)
{
    *value = ad_state(state)->swr_ctx != NULL;
    return true;
}

bool ffplay_ad_close_resampler(uint64_t state)
{
    swr_free(&ad_state(state)->swr_ctx);
    return true;
}

bool ffplay_ad_open_resampler(uint64_t state, uint64_t frame)
{
    VideoState *is = ad_state(state);
    AVFrame *f = ad_frame(frame)->frame;
    return swr_alloc_set_opts2(&is->swr_ctx, &is->audio_tgt.ch_layout, is->audio_tgt.fmt,
                               is->audio_tgt.freq, &f->ch_layout, f->format, f->sample_rate, 0, NULL) >= 0;
}

bool ffplay_ad_init_resampler(uint64_t state)
{
    return swr_init(ad_state(state)->swr_ctx) >= 0;
}

bool ffplay_ad_copy_layout(uint64_t state, uint64_t frame)
{
    return av_channel_layout_copy(&ad_state(state)->audio_src.ch_layout, &ad_frame(frame)->frame->ch_layout) >= 0;
}

bool ffplay_ad_set_source(uint64_t state, uint64_t format, uint64_t rate)
{
    VideoState *is = ad_state(state);
    is->audio_src.freq = rate;
    is->audio_src.fmt = (int)format;
    return true;
}

bool ffplay_ad_compensate(uint64_t state, uint64_t delta, uint64_t distance)
{
    return swr_set_compensation(ad_state(state)->swr_ctx, (int)delta, (int)distance) >= 0;
}

bool ffplay_ad_reserve(uint64_t state, uint64_t size)
{
    VideoState *is = ad_state(state);
    av_fast_malloc(&is->audio_buf1, &is->audio_buf1_size, (size_t)size);
    return is->audio_buf1 != NULL;
}

bool ffplay_ad_convert(uint64_t state, uint64_t frame, uint64_t capacity, uint64_t samples, uint64_t *count)
{
    VideoState *is = ad_state(state);
    *count = (int64_t)swr_convert(is->swr_ctx, &is->audio_buf1, (int)capacity,
                                  (const uint8_t **)ad_frame(frame)->frame->extended_data, (int)samples);
    return true;
}

bool ffplay_ad_use_conversion(uint64_t state)
{
    VideoState *is = ad_state(state);
    is->audio_buf = is->audio_buf1;
    return true;
}

bool ffplay_ad_use_frame(uint64_t state, uint64_t frame)
{
    ad_state(state)->audio_buf = ad_frame(frame)->frame->data[0];
    return true;
}

bool ffplay_ad_frame_time(uint64_t frame, uint64_t *bits, uint64_t *serial)
{
    *bits = av_double2int(ad_frame(frame)->pts);
    *serial = (int64_t)ad_frame(frame)->serial;
    return true;
}

bool ffplay_ad_set_clock(uint64_t state, uint64_t bits, uint64_t serial)
{
    VideoState *is = ad_state(state);
#ifdef DEBUG
    static double last_clock;
    double before = is->audio_clock;
#endif
    is->audio_clock = av_int2double(bits);
    is->audio_clock_serial = (int)serial;
#ifdef DEBUG
    printf("audio: delay=%0.3f clock=%0.3f clock0=%0.3f\n",
           is->audio_clock - last_clock, is->audio_clock, before);
    last_clock = is->audio_clock;
#endif
    return true;
}

bool ffplay_ad_format_error(uint64_t state, uint64_t frame)
{
    VideoState *is = ad_state(state);
    const AVFrame *f = ad_frame(frame)->frame;
    av_log(NULL, AV_LOG_ERROR,
           "Cannot create sample rate converter for conversion of %d Hz %s %d channels to %d Hz %s %d channels!\n",
           f->sample_rate, av_get_sample_fmt_name(f->format), f->ch_layout.nb_channels,
           is->audio_tgt.freq, av_get_sample_fmt_name(is->audio_tgt.fmt), is->audio_tgt.ch_layout.nb_channels);
    return true;
}

bool ffplay_ad_message(uint64_t code)
{
    static const char *const text[] = {
        "av_samples_get_buffer_size() failed\n", "swr_set_compensation() failed\n",
        "swr_convert() failed\n", "audio buffer is probably too small\n",
    };
    av_log(NULL, code == 3 ? AV_LOG_WARNING : AV_LOG_ERROR, "%s", text[code]);
    return true;
}
