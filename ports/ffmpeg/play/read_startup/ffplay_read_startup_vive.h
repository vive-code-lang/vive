/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg 8.1.1 fftools/ffplay.c. Copyright (c) 2003 Fabrice Bellard. */
#include "libavutil/avassert.h"
#ifndef VIVE_FFPLAY_READ_STARTUP_ROOTS
#define VIVE_FFPLAY_READ_STARTUP_ROOTS <vive_ffplay_read_startup.h>
#endif
#include VIVE_FFPLAY_READ_STARTUP_ROOTS

typedef struct FFplayStartInput {
    VideoState *is;
    AVFormatContext *ic;
    int *result;
    const AVDictionaryEntry *title;
} FFplayStartInput;

static FFplayStartInput *startup_input(uint64_t frame)
{
    return (FFplayStartInput *)(uintptr_t)frame;
}

bool vive_ffplay_start_have_title(uint64_t frame)
{
    return window_title != NULL;
}

bool vive_ffplay_start_find_title(uint64_t frame)
{
    FFplayStartInput *s = startup_input(frame);
    s->title = av_dict_get(s->ic->metadata, "title", NULL, 0);
    return s->title != NULL;
}

bool vive_ffplay_start_format_title(uint64_t frame, uint64_t *address)
{
    *address = (uintptr_t)av_asprintf("%s - %s", startup_input(frame)->title->value, input_filename);
    return true;
}

bool vive_ffplay_start_title(uint64_t address)
{
    window_title = (const char *)(uintptr_t)address;
    return true;
}

bool vive_ffplay_start_seek_target(uint64_t frame, uint64_t *target)
{
    FFplayStartInput *s = startup_input(frame);
    uint64_t enabled;
    av_assert0(vive_play_start_target((uint64_t)start_time, (uint64_t)s->ic->start_time, &enabled, target));
    return enabled;
}

bool vive_ffplay_start_seek(uint64_t frame, uint64_t target)
{
    FFplayStartInput *s = startup_input(frame);
    *s->result = avformat_seek_file(s->ic, -1, INT64_MIN, (int64_t)target, INT64_MAX, 0);
    return *s->result >= 0;
}

bool vive_ffplay_start_warn(uint64_t frame, uint64_t target)
{
    FFplayStartInput *s = startup_input(frame);
    av_log(NULL, AV_LOG_WARNING, "%s: could not seek to position %0.3f\n",
           s->is->filename, (double)(int64_t)target / AV_TIME_BASE);
    return true;
}

bool vive_ffplay_start_name(uint64_t frame)
{
    const char *name = startup_input(frame)->ic->iformat->name;
    uint64_t live;
    av_assert0(vive_play_start_match((const uint8_t *)name, av_strnlen(name, 5), 0, &live));
    return live;
}

bool vive_ffplay_start_url(uint64_t frame)
{
    AVFormatContext *ic = startup_input(frame)->ic;
    uint64_t live;
    if (!ic->pb)
        return false;
    av_assert0(vive_play_start_match((const uint8_t *)ic->url, av_strnlen(ic->url, 4), 1, &live));
    return live;
}

bool vive_ffplay_start_realtime(uint64_t frame, uint64_t live)
{
    startup_input(frame)->is->realtime = live;
    return true;
}

bool vive_ffplay_start_status(uint64_t frame)
{
    return show_status != 0;
}

bool vive_ffplay_start_dump(uint64_t frame)
{
    FFplayStartInput *s = startup_input(frame);
    fprintf(stderr, "\x1b[2K\r");
    av_dump_format(s->ic, 0, s->is->filename, 0);
    return true;
}

