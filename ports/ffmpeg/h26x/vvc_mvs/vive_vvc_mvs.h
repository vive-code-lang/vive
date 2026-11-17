/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_MVS_H
#define VIVE_VVC_MVS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_vvc_mv_same(const uint8_t *a, size_t a_bytes, uint64_t index, const uint8_t *b, size_t b_bytes,
                      uint64_t previous, uint64_t ibc, uint64_t *equal);

bool vive_vvc_mv_index(uint64_t x, uint64_t y, uint64_t shift, uint64_t stride, uint64_t *index);

bool vive_vvc_mv_neighbours(uint8_t *neighbours, size_t neighbours_bytes, const uint8_t *blocks,
                            size_t blocks_bytes, uint64_t x, uint64_t y, uint64_t w, uint64_t h,
                            uint64_t ctb_shift, uint64_t left_ctb, uint64_t pic_height, uint64_t cb_shift,
                            uint64_t cb_stride, uint64_t left, uint64_t top, uint64_t right,
                            uint64_t corner, uint64_t big);

bool vive_vvc_mv_check_neighbour(uint8_t *neighbour, size_t neighbour_bytes, const uint8_t *blocks,
                                 size_t blocks_bytes, const uint8_t *fields, size_t fields_bytes,
                                 uint64_t x, uint64_t y, uint64_t mode, uint64_t ctb_shift, uint64_t wpp,
                                 uint64_t cb_shift, uint64_t cb_stride, uint64_t pu_shift,
                                 uint64_t pu_stride, uint64_t merge_shift, uint64_t require_mer,
                                 uint64_t big, uint64_t *found);

bool vive_vvc_ibc_predict(const uint8_t *blocks, size_t blocks_bytes, const uint8_t *fields,
                          size_t fields_bytes, const uint8_t *history, size_t history_bytes, uint64_t x,
                          uint64_t y, uint64_t width, uint64_t height, uint64_t ctb_shift, uint64_t wpp,
                          uint64_t cb_shift, uint64_t cb_stride, uint64_t pu_shift, uint64_t pu_stride,
                          uint64_t left, uint64_t top, uint64_t index, uint64_t add_delta, uint64_t delta_x,
                          uint64_t delta_y, uint64_t precision, uint64_t big, uint64_t *vx, uint64_t *vy);

bool vive_vvc_ibc_crosses_ctb(uint64_t extent, uint64_t y, uint64_t height, uint64_t vector_y,
                              uint64_t *invalid);

bool vive_vvc_hmvp_update(const uint8_t *table, size_t table_bytes, const uint8_t *fields,
                          size_t fields_bytes, uint64_t count, uint64_t capacity, uint64_t ibc, uint64_t x,
                          uint64_t y, uint64_t width, uint64_t height, uint64_t merge_shift,
                          uint64_t pu_shift, uint64_t pu_stride, uint64_t *updated, uint64_t *removed,
                          uint64_t *source);
#endif
