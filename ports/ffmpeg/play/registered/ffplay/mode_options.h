/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg 8.1.1 fftools/ffplay.c. Copyright (c) 2003 Fabrice Bellard. */
#include "vive_ffplay_playback.h"

bool vive_ffplay_mode_sync(uint64_t mode)
{
    av_sync_type = mode;
    return true;
}

bool vive_ffplay_mode_unknown(uint64_t option, uint64_t value)
{
    av_log(NULL, AV_LOG_ERROR, "Unknown value for %s: %s\n",
           (const char *)(uintptr_t)option, (const char *)(uintptr_t)value);
    exit(1);
}

bool vive_ffplay_mode_show(uint64_t mode)
{
    show_mode = (int)(int64_t)mode;
    return true;
}

bool vive_ffplay_mode_number(uint64_t option, uint64_t value, uint64_t *status, uint64_t *mode)
{
    double num;
    int ret = parse_number((const char *)(uintptr_t)option, (const char *)(uintptr_t)value,
                           OPT_TYPE_INT, 0, SHOW_MODE_NB - 1, &num);
    *status = ret;
    *mode = ret < 0 ? 0 : (int)num;
    return true;
}
