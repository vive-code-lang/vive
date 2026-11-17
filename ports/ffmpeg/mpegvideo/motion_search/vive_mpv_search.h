/* SPDX-License-Identifier: LGPL-2.1-or-later */
#pragma once
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_me_distortion(uint64_t job, uint64_t x, uint64_t y, uint64_t *score);
bool ff_vive_me_history(uint64_t job, uint64_t index, uint64_t *x, uint64_t *y);
bool ff_vive_me_metric(uint64_t job, uint64_t pre);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_mpv_me_generation(uint8_t *map, size_t map_size, uint64_t big, uint64_t previous,
                            uint64_t *generation);
bool vive_mpv_me_epzs(uint64_t job, const uint8_t *cfg, size_t cfg_size,
                      const uint8_t *penalty, size_t penalty_size, uint8_t *map, size_t map_size,
                      uint8_t *scores, size_t scores_size, uint8_t *state, size_t state_size,
                      uint8_t *minima, size_t minima_size, const uint8_t *predictors, size_t pred_size,
                      uint64_t dia, uint64_t small, uint64_t height, uint64_t first, uint64_t pre,
                      uint64_t zero_penalty, uint64_t threshold, uint64_t mbx, uint64_t mby,
                      uint64_t stride, uint64_t end_row, uint64_t mbw, uint64_t mbh, uint64_t count,
                      uint64_t scale, uint64_t *skip);
bool vive_mpv_me_limits(uint64_t x, uint64_t y, uint64_t width, uint64_t height, uint64_t mbw,
                        uint64_t mbh, uint64_t unrestricted, uint64_t h261, uint64_t me_range,
                        uint64_t max_mv, uint64_t qpel, uint64_t *xmin, uint64_t *xmax,
                        uint64_t *ymin, uint64_t *ymax);
#endif
