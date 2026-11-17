/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg 8.1.1 fftools/ffplay.c. Copyright (c) 2003 Fabrice Bellard. */
#include "vive_ffplay_playback.h"

typedef struct FFplayAudioCallback {
    VideoState *state;
    Uint8 *stream;
} FFplayAudioCallback;

static FFplayAudioCallback *ffplay_audio_callback(uint64_t sink)
{
    return (FFplayAudioCallback *)(uintptr_t)sink;
}

bool vive_ffplay_callback_start(uint64_t sink)
{
    audio_callback_time = av_gettime_relative();
    return true;
}

bool vive_ffplay_callback_buffer(uint64_t sink, uint64_t *index, uint64_t *size)
{
    VideoState *is = ffplay_audio_callback(sink)->state;
    *index = (unsigned)is->audio_buf_index;
    *size = is->audio_buf_size;
    return true;
}

bool vive_ffplay_callback_decode(uint64_t sink, uint64_t *size)
{
    int value = audio_decode_frame(ffplay_audio_callback(sink)->state);
    if (value < 0)
        return false;
    *size = value;
    return true;
}

bool vive_ffplay_callback_visual(uint64_t sink)
{
    return ffplay_audio_callback(sink)->state->show_mode != SHOW_MODE_VIDEO;
}

bool vive_ffplay_callback_samples(uint64_t sink, uint64_t size)
{
    VideoState *is = ffplay_audio_callback(sink)->state;
    update_sample_display(is, (int16_t *)is->audio_buf, size);
    return true;
}

bool vive_ffplay_callback_accept(uint64_t sink, uint64_t size)
{
    VideoState *is = ffplay_audio_callback(sink)->state;
    is->audio_buf_size = size;
    is->audio_buf_index = 0;
    return true;
}

bool vive_ffplay_callback_silence(uint64_t sink)
{
    VideoState *is = ffplay_audio_callback(sink)->state;
    int frame_size = is->audio_tgt.frame_size;
    uint64_t size;
    is->audio_buf = NULL;
    av_assert0(vive_play_callback_silence_size(frame_size, SDL_AUDIO_MIN_BUFFER_SIZE, &size));
    return vive_ffplay_callback_accept(sink, size);
}

bool vive_ffplay_callback_span(uint64_t sink, uint64_t remaining, uint64_t *count, uint64_t *full)
{
    VideoState *is = ffplay_audio_callback(sink)->state;
    return vive_play_callback_span(is->audio_buf_size, (unsigned)is->audio_buf_index, remaining,
                                   is->muted != 0, is->audio_buf != NULL, is->audio_volume,
                                   SDL_MIX_MAXVOLUME, count, full);
}

bool vive_ffplay_callback_copy(uint64_t sink, uint64_t count)
{
    FFplayAudioCallback *callback = ffplay_audio_callback(sink);
    VideoState *is = callback->state;
    return vive_play_callback_copy_bytes(is->audio_buf + is->audio_buf_index, count,
                                         callback->stream, count);
}

bool vive_ffplay_callback_clear(uint64_t sink, uint64_t count)
{
    return vive_play_callback_clear_bytes(ffplay_audio_callback(sink)->stream, count);
}

bool vive_ffplay_callback_audible(uint64_t sink)
{
    VideoState *is = ffplay_audio_callback(sink)->state;
    return !is->muted && is->audio_buf;
}

bool vive_ffplay_callback_mix(uint64_t sink, uint64_t count)
{
    FFplayAudioCallback *callback = ffplay_audio_callback(sink);
    VideoState *is = callback->state;
    SDL_MixAudioFormat(callback->stream, is->audio_buf + is->audio_buf_index,
                       AUDIO_S16SYS, count, is->audio_volume);
    return true;
}

bool vive_ffplay_callback_advance(uint64_t sink, uint64_t count)
{
    FFplayAudioCallback *callback = ffplay_audio_callback(sink);
    callback->stream += count;
    callback->state->audio_buf_index += (int)count;
    return true;
}

bool vive_ffplay_callback_clock(uint64_t sink)
{
    VideoState *is = ffplay_audio_callback(sink)->state;
    uint64_t clock, seconds;
    is->audio_write_buf_size = is->audio_buf_size - is->audio_buf_index;
    if (!vive_play_callback_clock_values(av_double2int(is->audio_clock), is->audio_hw_buf_size,
                                         is->audio_write_buf_size, is->audio_tgt.bytes_per_sec,
                                         audio_callback_time, &clock, &seconds))
        return false;
    set_clock_at(&is->audclk, av_int2double(clock), is->audio_clock_serial, av_int2double(seconds));
    return true;
}

bool vive_ffplay_callback_sync(uint64_t sink)
{
    VideoState *is = ffplay_audio_callback(sink)->state;
    sync_clock_to_slave(&is->extclk, &is->audclk);
    return true;
}
