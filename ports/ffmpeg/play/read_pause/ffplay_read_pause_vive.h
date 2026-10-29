/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg 8.1.1 fftools/ffplay.c. Copyright (c) 2003 Fabrice Bellard. */
#include "libavutil/avassert.h"
#ifndef VIVE_FFPLAY_READ_PAUSE_ROOTS
#define VIVE_FFPLAY_READ_PAUSE_ROOTS <vive_ffplay_read_pause.h>
#endif
#include VIVE_FFPLAY_READ_PAUSE_ROOTS

typedef struct FFplayReadPause {
    VideoState *is;
    AVFormatContext *ic;
} FFplayReadPause;

static FFplayReadPause *pause_input(uint64_t frame)
{
    return (FFplayReadPause *)(uintptr_t)frame;
}

bool vive_ffplay_pause_remember(uint64_t frame)
{
    VideoState *is = pause_input(frame)->is;
    is->last_paused = is->paused;
    return true;
}

bool vive_ffplay_pause_paused(uint64_t frame)
{
    return pause_input(frame)->is->paused != 0;
}

bool vive_ffplay_pause_read(uint64_t frame)
{
    FFplayReadPause *input = pause_input(frame);
    input->is->read_pause_return = av_read_pause(input->ic);
    return true;
}

bool vive_ffplay_pause_play(uint64_t frame)
{
    av_read_play(pause_input(frame)->ic);
    return true;
}

bool vive_ffplay_pause_can_wait(uint64_t frame)
{
    return (CONFIG_RTSP_DEMUXER || CONFIG_MMSH_PROTOCOL) && pause_input(frame)->is->paused;
}

bool vive_ffplay_pause_rtsp(uint64_t frame)
{
    const char *name = pause_input(frame)->ic->iformat->name;
    uint64_t matched;
    av_assert0(vive_play_pause_match((const uint8_t *)name, av_strnlen(name, 5), 0, &matched));
    return matched;
}

bool vive_ffplay_pause_mmsh(uint64_t frame)
{
    uint64_t matched;
    if (!pause_input(frame)->ic->pb)
        return false;
    av_assert0(vive_play_pause_match((const uint8_t *)input_filename, av_strnlen(input_filename, 5), 1, &matched));
    return matched;
}

bool vive_ffplay_pause_delay(uint64_t frame)
{
    SDL_Delay(10);
    return true;
}
