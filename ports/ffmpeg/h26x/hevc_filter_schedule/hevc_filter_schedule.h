/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HEVC_FILTER_SCHEDULE_H
#define VIVE_HEVC_FILTER_SCHEDULE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_hevc_filter_schedule(uint8_t *actions, size_t capacity, uint64_t x, uint64_t y,
                               uint64_t side, uint64_t width, uint64_t height, uint64_t discard,
                               uint64_t nal_type, uint64_t slice_type, uint64_t sao, uint64_t threaded,
                               uint64_t neighborhood, uint64_t *used);
#endif
#endif
