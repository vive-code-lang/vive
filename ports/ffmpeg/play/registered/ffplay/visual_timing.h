/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg 8.1.1 fftools/ffplay.c. Copyright (c) 2003 Fabrice Bellard. */
#include "vive_ffplay_playback.h"
#include "libavutil/intfloat.h"

typedef struct FFplayVisualRefresh {
    VideoState *player;
    double *remaining_time;
} FFplayVisualRefresh;

bool vive_ffplay_vis_clock(uint64_t frame, uint64_t *usecs, uint64_t *previous,
                           uint64_t *interval, uint64_t *forced)
{
    FFplayVisualRefresh *refresh = (FFplayVisualRefresh *)(uintptr_t)frame;
    *usecs = av_gettime_relative();
    *previous = av_double2int(refresh->player->last_vis_time);
    *interval = av_double2int(rdftspeed);
    *forced = !!refresh->player->force_refresh;
    return true;
}

bool vive_ffplay_vis_display(uint64_t frame, uint64_t draw, uint64_t now, uint64_t *current,
                             uint64_t *interval, uint64_t *remaining)
{
    FFplayVisualRefresh *refresh = (FFplayVisualRefresh *)(uintptr_t)frame;
    if (draw) {
        video_display(refresh->player);
        refresh->player->last_vis_time = av_int2double(now);
    }
    *current = av_double2int(refresh->player->last_vis_time);
    *interval = av_double2int(rdftspeed);
    *remaining = av_double2int(*refresh->remaining_time);
    return true;
}
