/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg 8.1.1 fftools/ffplay.c. Copyright (c) 2003 Fabrice Bellard. */
#include "vive_ffplay_playback.h"

static void toggle_audio_display(VideoState *is);

bool vive_ffplay_filter_grow(uint64_t *status)
{
    *status = GROW_ARRAY(vfilters_list, nb_vfilters);
    return true;
}

bool vive_ffplay_filter_duplicate(uint64_t argument)
{
    vfilters_list[nb_vfilters - 1] = av_strdup((const char *)(uintptr_t)argument);
    return vfilters_list[nb_vfilters - 1] != NULL;
}

bool vive_ffplay_filter_release_slot(uint64_t index)
{
    av_freep(&vfilters_list[index]);
    return true;
}

bool vive_ffplay_filter_release_list(void)
{
    av_freep(&vfilters_list);
    return true;
}

bool vive_ffplay_filter_select(uint64_t state, uint64_t index)
{
    VideoState *is = (VideoState *)(uintptr_t)state;
    is->vfilter_idx = (int)(int64_t)index;
    return true;
}

bool vive_ffplay_filter_toggle(uint64_t state)
{
    toggle_audio_display((VideoState *)(uintptr_t)state);
    return true;
}
