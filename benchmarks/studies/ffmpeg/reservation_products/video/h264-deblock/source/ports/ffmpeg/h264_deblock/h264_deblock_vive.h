/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_H264_DEBLOCK_H
#define VIVE_H264_DEBLOCK_H
#include <stdbool.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_h264_deblock_fast_plan(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
#endif
#endif
