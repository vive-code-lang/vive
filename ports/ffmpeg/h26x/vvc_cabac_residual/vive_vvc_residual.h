/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_RESIDUAL_H
#define VIVE_VVC_RESIDUAL_H
#include <stddef.h>
#include "vvc_bin_abi.h"

bool vive_vcr_geometry(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_vcr_decode(uint64_t lc, uint8_t *work, size_t work_size, uint8_t *out, size_t out_size,
                     uint64_t width, uint64_t height, uint64_t log_width, uint64_t log_height,
                     uint64_t component, uint64_t flags, uint64_t range, uint64_t rice, uint64_t depth, uint64_t stat,
                     uint64_t zw, uint64_t zh, uint64_t gw, uint64_t gh,
                     uint64_t min_x, uint64_t min_y, uint64_t max_x, uint64_t max_y, uint64_t *new_stat,
                     uint64_t *left, uint64_t *top, uint64_t *right, uint64_t *bottom, uint64_t *cleared);
bool vive_vcr_coded_flag(uint64_t, uint64_t *);
bool vive_vcr_quad_flag(uint64_t, uint64_t *);
bool vive_vcr_pos_flag(uint64_t, uint64_t *);
bool vive_vcr_skip_flag(uint64_t, uint64_t, uint64_t *);
bool vive_vcr_joint(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vcr_sbt(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vcr_horizontal(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vcr_lfnst(uint64_t, uint64_t, uint64_t *);
bool vive_vcr_mts(uint64_t, uint64_t *);
bool vive_vcr_end(uint64_t, uint64_t *);
#endif
