/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg 8.1.1 fftools/ffplay.c. Copyright (c) 2003 Fabrice Bellard. */
#include "vive_ffplay_playback.h"

typedef struct FFplayOption {
    const char *name;
    const char *value;
} FFplayOption;

static const char **const cli_slots[] = {
    &input_filename, &audio_codec_name, &subtitle_codec_name, &video_codec_name,
};

bool vive_ffplay_cli_release(uint64_t slot)
{
    av_freep(cli_slots[slot]);
    return true;
}

bool vive_ffplay_cli_duplicate(uint64_t state, uint64_t slot, uint64_t fd)
{
    const FFplayOption *arg = (const FFplayOption *)(uintptr_t)state;
    *cli_slots[slot] = av_strdup(fd ? "fd:" : arg->value);
    return *cli_slots[slot] != NULL;
}

bool vive_ffplay_cli_format(uint64_t state)
{
    const FFplayOption *arg = (const FFplayOption *)(uintptr_t)state;
    file_iformat = av_find_input_format(arg->value);
    return file_iformat != NULL;
}

bool vive_ffplay_cli_report(uint64_t state, uint64_t reason, uint64_t suffix)
{
    const FFplayOption *arg = (const FFplayOption *)(uintptr_t)state;
    switch (reason) {
    case 0:
        av_log(NULL, AV_LOG_FATAL,
               "Argument '%s' provided as input filename, but '%s' was already specified.\n",
               arg->value, input_filename);
        break;
    case 1:
        av_log(NULL, AV_LOG_ERROR,
               "No media specifier was specified in '%s' in option '%s'\n",
               arg->value, arg->name);
        break;
    case 2:
        av_log(NULL, AV_LOG_ERROR,
               "Invalid media specifier '%s' in option '%s'\n", arg->name + suffix, arg->name);
        break;
    case 3:
        av_log(NULL, AV_LOG_FATAL, "Unknown input format: %s\n", arg->value);
        break;
    }
    return true;
}
