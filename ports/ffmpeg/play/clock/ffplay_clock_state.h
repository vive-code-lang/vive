/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg 8.1.1 fftools/ffplay.c. Copyright (c) 2003 Fabrice Bellard. */
#ifndef VIVE_FFPLAY_CLOCK_STATE_BRIDGE_H
#define VIVE_FFPLAY_CLOCK_STATE_BRIDGE_H
#include "libavutil/avassert.h"
#include "libavutil/intfloat.h"
#include "vive_ffplay_clock.h"

static Clock *ffplay_clock_address(uint64_t address) { return (Clock *)(uintptr_t)address; }

bool ffplay_clock_state_ticks(uint64_t *micros)
{
    *micros = (uint64_t)av_gettime_relative();
    return true;
}
bool ffplay_clock_state_set_at(uint64_t h, uint64_t pts, uint64_t serial, uint64_t now)
{
    set_clock_at(ffplay_clock_address(h), av_int2double(pts), (int)serial, av_int2double(now));
    return true;
}
bool ffplay_clock_state_generations(uint64_t h, uint64_t *serial, uint64_t *queued)
{
    Clock *c = ffplay_clock_address(h);
    *serial = (uint64_t)(int64_t)c->serial;
    *queued = (uint64_t)(int64_t)*c->queue_serial;
    return true;
}
bool ffplay_clock_state_paused(uint64_t h, uint64_t *paused)
{
    *paused = ffplay_clock_address(h)->paused;
    return true;
}
bool ffplay_clock_state_position(uint64_t h, uint64_t *pts)
{
    *pts = av_double2int(ffplay_clock_address(h)->pts);
    return true;
}
bool ffplay_clock_state_running(uint64_t h, uint64_t *drift, uint64_t *last, uint64_t *speed)
{
    Clock *c = ffplay_clock_address(h);
    *drift = av_double2int(c->pts_drift);
    *last = av_double2int(c->last_updated);
    *speed = av_double2int(c->speed);
    return true;
}
bool ffplay_clock_state_serial(uint64_t h, uint64_t *serial)
{
    *serial = (uint64_t)(int64_t)ffplay_clock_address(h)->serial;
    return true;
}
bool ffplay_clock_state_speed(uint64_t h, uint64_t value)
{
    ffplay_clock_address(h)->speed = av_int2double(value);
    return true;
}
bool ffplay_clock_state_bind(uint64_t h, uint64_t queue_serial, uint64_t paused)
{
    Clock *clock = ffplay_clock_address(h);
    clock->paused = (int)paused;
    clock->queue_serial = (int *)(uintptr_t)queue_serial;
    return true;
}
bool ffplay_clock_state_sources(uint64_t address, uint64_t *wanted, uint64_t *video, uint64_t *audio)
{
    const VideoState *is = (const VideoState *)(uintptr_t)address;
    *wanted = (uint64_t)(int64_t)is->av_sync_type;
    *video = !!is->video_st;
    *audio = !!is->audio_st;
    return true;
}
bool ffplay_clock_state_limit(uint64_t address, uint64_t *bits)
{
    const VideoState *is = (const VideoState *)(uintptr_t)address;
    *bits = av_double2int(is->max_frame_duration);
    return true;
}
bool ffplay_clock_state_trace(uint64_t delay, uint64_t av_offset)
{
    av_log(NULL, AV_LOG_TRACE, "video: delay=%0.3f A-V=%f\n", av_int2double(delay), av_int2double(av_offset));
    return true;
}
#endif
