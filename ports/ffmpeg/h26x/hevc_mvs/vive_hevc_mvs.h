/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HEVC_MVS_H
#define VIVE_HEVC_MVS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_hevc_motion_neighbours(uint64_t x, uint64_t y, uint64_t width, uint64_t height,
                                 uint64_t shift, uint64_t end_x, uint64_t end_y, uint64_t flags,
                                 uint64_t *mask);
bool vive_hevc_merge(uint8_t *scratch, size_t size, uint64_t job, uint64_t x, uint64_t y, uint64_t width, uint64_t height,
                     uint64_t log_cb, uint64_t part, uint64_t target, uint64_t *a, uint64_t *b,
                     uint64_t *meta);
bool vive_hevc_predict_vector(uint8_t *scratch, size_t size, uint64_t job, uint64_t x, uint64_t y, uint64_t width, uint64_t height,
                       uint64_t list, uint64_t idx, uint64_t target, uint64_t *vector);

bool ff_vive_hevc_mvs_ref(uint64_t job, uint64_t list, uint64_t idx, uint64_t *poc,
                          uint64_t *longterm);
bool ff_vive_hevc_mvs_slice(uint64_t job, uint64_t *poc, uint64_t *is_b, uint64_t *temporal,
                            uint64_t *merge_max, uint64_t *refs0, uint64_t *refs1);
bool ff_vive_hevc_mvs_pu_geometry(uint64_t job, uint64_t *width, uint64_t *height,
                                  uint64_t *pu_shift, uint64_t *ctb_shift);
bool ff_vive_hevc_mvs_layout(uint64_t job, uint64_t *stride, uint64_t *tb_shift, uint64_t *mask);
bool ff_vive_hevc_mvs_merge_inputs(uint64_t job, uint64_t *parallel_shift, uint64_t *cu_x,
                                   uint64_t *cu_y, uint64_t *part_mode);
bool ff_vive_hevc_mvs_tile(uint64_t job, uint64_t *tiles_x, uint64_t *tiles_y, uint64_t *flags);
bool ff_vive_hevc_mvs_scan_order(uint64_t job, uint64_t offset, uint64_t *order);
bool ff_vive_hevc_mvs_field(uint64_t job, uint64_t cell, uint64_t *v0, uint64_t *v1, uint64_t *meta);
bool ff_vive_hevc_mvs_neighbours(uint64_t job, uint64_t *mask);
bool ff_vive_hevc_mvs_store_na(uint64_t job, uint64_t mask);

#include "temporal_api.h"
#endif
