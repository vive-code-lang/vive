/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_MP4V_H
#define VIVE_FFMPEG_MP4V_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_mp4v_prefix(uint64_t picture, uint64_t forward, uint64_t backward, uint64_t *length);
bool vive_mp4v_scale_table(uint8_t *table, size_t bytes, uint64_t size, uint64_t big, uint64_t pb, uint64_t pp);
bool vive_mp4v_clean_ranges(uint64_t x, uint64_t y, uint64_t height, uint64_t luma_stride, uint64_t chroma_stride,
                            uint64_t *ybase, uint64_t *ubase, uint64_t *vbase, uint64_t *ysize, uint64_t *uvsize);
#endif
