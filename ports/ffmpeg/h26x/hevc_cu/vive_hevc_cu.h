/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HEVC_CU_H
#define VIVE_HEVC_CU_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_hevc_coding_tree(uint64_t session, uint64_t x, uint64_t y, uint64_t log_size,
                           uint64_t depth, uint64_t width, uint64_t height, uint64_t min_log,
                           uint64_t ctb_log, uint64_t luma_qp, uint64_t luma_diff,
                           uint64_t chroma_qp, uint64_t chroma_diff, uint64_t *result);
bool vive_hevc_cu_fill(uint8_t *dst, size_t extent, uint64_t at, uint64_t stride,
                       uint64_t width, uint64_t height, uint64_t value);
bool vive_hevc_cu_depth(uint8_t *dst, size_t extent, uint64_t x, uint64_t y,
                        uint64_t shift, uint64_t minimum, uint64_t stride, uint64_t depth);
bool vive_hevc_coding_unit(uint64_t job, uint64_t x, uint64_t y, uint64_t log_size,
                           uint64_t minimum, uint64_t ctb, uint64_t stride, uint64_t slice,
                           uint64_t allow_bypass, uint64_t no_filter, uint64_t delta_enabled,
                           uint64_t delta_depth, uint64_t *result);
#endif
