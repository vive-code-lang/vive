/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFPLAY_VIDEO_H
#define VIVE_FFPLAY_VIDEO_H
#include <stdint.h>
#include <stdbool.h>
bool vive_ffplay_video_enqueue(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
bool vive_ffplay_video_get(uint64_t,uint64_t,uint64_t *);
bool vive_ffplay_video_thread(uint64_t,uint64_t,uint64_t,uint64_t *);
bool vive_ffplay_video_subtitles(uint64_t,uint64_t *);
bool vive_ffplay_video_seconds(uint64_t,uint64_t,uint64_t,uint64_t *);
#endif
