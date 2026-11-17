/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg 8.1.1 fftools/ffplay.c. Copyright (c) 2003 Fabrice Bellard. */
#include "libavutil/intfloat.h"

static VideoState *event_seek_state(uint64_t state)
{
    return (VideoState *)(uintptr_t)state;
}

bool ffplay_event_seek_request_state(uint64_t state, uint64_t *pending, uint64_t *flags)
{
    VideoState *is = event_seek_state(state);
    *pending = is->seek_req;
    *flags = (uint32_t)is->seek_flags;
    return true;
}

bool ffplay_event_seek_publish(uint64_t state, uint64_t pos, uint64_t rel, uint64_t flags)
{
    VideoState *is = event_seek_state(state);
    is->seek_pos = (int64_t)pos;
    is->seek_rel = (int64_t)rel;
    is->seek_flags = (int)flags;
    is->seek_req = 1;
    return true;
}

bool ffplay_event_seek_wake(uint64_t state)
{
    SDL_CondSignal(event_seek_state(state)->continue_read_thread);
    return true;
}

bool ffplay_event_seek_byte_mode(uint64_t *enabled)
{
    *enabled = (int64_t)seek_by_bytes;
    return true;
}

bool ffplay_event_seek_interval(uint64_t *bits)
{
    *bits = av_float2int(seek_interval);
    return true;
}

bool ffplay_event_seek_tracks(uint64_t state, uint64_t *video, uint64_t *audio)
{
    VideoState *is = event_seek_state(state);
    *video = (int64_t)is->video_stream;
    *audio = (int64_t)is->audio_stream;
    return true;
}

bool ffplay_event_seek_queue_position(uint64_t state, uint64_t audio, uint64_t *pos)
{
    VideoState *is = event_seek_state(state);
    *pos = frame_queue_last_pos(audio ? &is->sampq : &is->pictq);
    return true;
}

bool ffplay_event_seek_tell(uint64_t state, uint64_t *pos)
{
    *pos = avio_tell(event_seek_state(state)->ic->pb);
    return true;
}

bool ffplay_event_seek_bit_rate(uint64_t state, uint64_t *rate)
{
    *rate = event_seek_state(state)->ic->bit_rate;
    return true;
}

bool ffplay_event_seek_clock(uint64_t state, uint64_t *bits)
{
    *bits = av_double2int(get_master_clock(event_seek_state(state)));
    return true;
}

bool ffplay_event_seek_previous(uint64_t state, uint64_t *pos)
{
    *pos = event_seek_state(state)->seek_pos;
    return true;
}

bool ffplay_event_seek_start(uint64_t state, uint64_t *start)
{
    *start = event_seek_state(state)->ic->start_time;
    return true;
}

bool ffplay_event_seek_chapter_count(uint64_t state, uint64_t *count)
{
    *count = event_seek_state(state)->ic->nb_chapters;
    return true;
}

bool ffplay_event_seek_chapter(uint64_t state, uint64_t index, uint64_t *start, uint64_t *num, uint64_t *den)
{
    const AVChapter *ch = event_seek_state(state)->ic->chapters[index];
    *start = ch->start;
    *num = (int64_t)ch->time_base.num;
    *den = (int64_t)ch->time_base.den;
    return true;
}

bool ffplay_event_seek_report_chapter(uint64_t index)
{
    av_log(NULL, AV_LOG_VERBOSE, "Seeking to chapter %d.\n", (int)index);
    return true;
}

bool ffplay_event_seek_geometry(uint64_t state, uint64_t *width, uint64_t *duration)
{
    VideoState *is = event_seek_state(state);
    *width = (int64_t)is->width;
    *duration = is->ic->duration;
    return true;
}

bool ffplay_event_seek_size(uint64_t state, uint64_t *size)
{
    *size = avio_size(event_seek_state(state)->ic->pb);
    return true;
}

bool ffplay_event_seek_report_pointer(uint64_t percent, uint64_t hh, uint64_t mm, uint64_t ss,
                                     uint64_t th, uint64_t tm, uint64_t ts)
{
    av_log(NULL, AV_LOG_INFO, "Seek to %2.0f%% (%2d:%02d:%02d) of total duration (%2d:%02d:%02d)       \n",
           av_int2double(percent), (int)hh, (int)mm, (int)ss, (int)th, (int)tm, (int)ts);
    return true;
}
