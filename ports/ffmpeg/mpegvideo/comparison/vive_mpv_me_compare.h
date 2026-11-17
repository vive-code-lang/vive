/* SPDX-License-Identifier: LGPL-2.1-or-later */
#pragma once
#include <stdbool.h>
#include <stdint.h>

bool ff_vive_me_blit(uint64_t job, uint64_t quarter, uint64_t avg, uint64_t table, uint64_t phase,
                     uint64_t plane, uint64_t backward, uint64_t x, uint64_t y,
                     uint64_t dx, uint64_t dy, uint64_t height);
bool ff_vive_me_pixels(uint64_t job, uint64_t plane, uint64_t interpolated,
                       uint64_t x, uint64_t y, uint64_t height, uint64_t *score);
bool ff_vive_me_basis(uint64_t job, uint64_t block, uint64_t *fx, uint64_t *fy,
                      uint64_t *cx, uint64_t *cy);
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_mpv_me_flags(uint64_t quarter, uint64_t direct, uint64_t chroma, uint64_t *flags);
bool vive_mpv_me_compare(uint64_t job, uint64_t x, uint64_t y, uint64_t dx, uint64_t dy,
                         uint64_t size, uint64_t height, uint64_t quarter, uint64_t chroma,
                         uint64_t *score);
bool vive_mpv_me_direct(uint64_t job, uint64_t x, uint64_t y, uint64_t dx, uint64_t dy,
                        uint64_t quarter, uint64_t partition, uint64_t xmin, uint64_t xmax,
                        uint64_t ymin, uint64_t ymax, uint64_t pp, uint64_t pb, uint64_t *score);
#endif
