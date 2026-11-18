/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWSCALE_TABLES_H
#define VIVE_SWSCALE_TABLES_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_sws_yuv_coefficient_index(uint64_t id, uint64_t *index);
bool vive_sws_yuv_table_coefficients(uint64_t raw_r, uint64_t raw_b, uint64_t raw_gu, uint64_t raw_gv,
                                     uint64_t full, uint64_t brightness, uint64_t contrast,
                                     uint64_t saturation, uint64_t room, uint64_t *step, uint64_t *first,
                                     uint64_t *rv, uint64_t *bu, uint64_t *gu, uint64_t *gv,
                                     uint64_t *y_lane, uint64_t *r_lane, uint64_t *b_lane,
                                     uint64_t *gu_lane, uint64_t *gv_lane, uint64_t *offset_lane,
                                     uint64_t *scalar_offset);
bool vive_sws_yuv_table_layout(uint64_t bpp, uint64_t full, uint64_t room, uint64_t *bytes,
                               uint64_t *element, uint64_t *plane_stride, uint64_t *origin);
bool vive_sws_yuv_table_values(uint8_t *dst, size_t length, uint64_t bpp, uint64_t rgb,
                               uint64_t leading, uint64_t alpha, uint64_t big, uint64_t room,
                               uint64_t step, uint64_t first);
bool vive_sws_yuv_table_offsets(uint8_t *slots, size_t length, uint64_t base, uint64_t increment,
                                uint64_t element, uint64_t room, uint64_t wide, uint64_t big);
#endif
