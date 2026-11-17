/* SPDX-License-Identifier: LGPL-2.1-or-later */
#pragma once
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_me_measure(uint64_t job, uint64_t kind, uint64_t x, uint64_t y,
                        uint64_t dx, uint64_t dy, uint64_t *score);
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_me_sub_mode(uint64_t h261, uint64_t quarter, uint64_t chroma, uint64_t full_cmp,
                      uint64_t sub_cmp, uint64_t mb_cmp, uint64_t *mode);
bool vive_mpv_me_factor(uint64_t lambda, uint64_t lambda2, uint64_t cmp, uint64_t shift,
                        uint64_t *factor);
bool vive_mpv_me_mb_score(uint64_t job, const uint8_t *penalty, size_t penalty_len,
                          uint64_t mx, uint64_t my, uint64_t px, uint64_t py, uint64_t factor,
                          uint64_t size, uint64_t quarter, uint64_t add, uint64_t *result);
bool vive_mpv_me_refine(uint64_t job, const uint8_t *penalty, size_t penalty_len,
                        const uint8_t *map, size_t map_len, const uint8_t *scores, size_t score_len,
                        uint8_t *state, size_t state_len, uint8_t *ranked, size_t ranked_len,
                        uint64_t mode, uint64_t mx, uint64_t my, uint64_t dmin, uint64_t skip,
                        uint64_t mismatch, uint64_t size, uint64_t xmin, uint64_t xmax, uint64_t ymin,
                        uint64_t ymax, uint64_t px, uint64_t py, uint64_t factor, uint64_t full_factor,
                        uint64_t wide, uint64_t quality, uint64_t generation, uint64_t big);
#endif
