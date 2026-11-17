/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VIDEO_EDGE_H
#define VIVE_VIDEO_EDGE_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_video_edge_window(uint64_t x, uint64_t y, uint64_t w, uint64_t h,
                            uint64_t width, uint64_t height, uint64_t *left,
                            uint64_t *top, uint64_t *columns, uint64_t *rows);
bool vive_video_edge_copy(const uint8_t *, size_t, uint8_t *, size_t, uint64_t origin,
                          uint64_t stride, uint64_t target, uint64_t pitch, uint64_t x,
                          uint64_t y, uint64_t w, uint64_t h, uint64_t width, uint64_t height,
                          uint64_t shift);
#endif
#endif
