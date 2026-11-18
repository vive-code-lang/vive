/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VP8_NATIVE_PICTURE_H
#define VIVE_VP8_NATIVE_PICTURE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_vp8_native_frame_slots(uint64_t refs, uint64_t key, uint64_t last,
                                uint64_t golden, uint64_t alt, uint64_t discard,
                                uint64_t loop, uint64_t level, uint64_t *plan, uint64_t *next);
bool vive_vp8_native_dimension_reset(uint64_t width, uint64_t height, uint64_t old_width,
                                    uint64_t old_height, uint64_t old_cols, uint64_t old_rows,
                                    uint64_t allocated, uint64_t *reset);
bool vive_vp8_native_picture_layout(uint64_t width, uint64_t height, uint64_t sliced,
                                   uint64_t threads, uint64_t *cols, uint64_t *rows, uint64_t *full,
                                   uint64_t *blocks, uint64_t *modes, uint64_t *borders);
bool vive_vp8_native_picture_row(uint64_t cols, uint64_t rows, uint64_t full, uint64_t row,
                                uint64_t pitch, uint64_t uv_pitch, uint64_t *block, uint64_t *segment,
                                uint64_t *y_offset, uint64_t *uv_offset);
bool vive_vp8_axis_bounds(uint64_t extent, uint64_t coordinate, uint64_t *low, uint64_t *high);
bool vive_vp8_axis_advance(uint64_t low, uint64_t high, uint64_t step, uint64_t *next_low, uint64_t *next_high);
bool vive_vp8_picture_workers(uint64_t frame_threaded, uint64_t partitions, uint64_t threads, uint64_t *jobs);
bool vive_vp8_row_workers(uint64_t row, uint64_t rows, uint64_t job, uint64_t worker, uint64_t jobs,
                         uint64_t partitions, uint64_t *coefficient, uint64_t *previous, uint64_t *following);
bool vive_vp8_native_thread_context(uint64_t cols, uint64_t rows, uint64_t dst_cols, uint64_t dst_rows,
                                    uint64_t allocated, uint64_t refresh, uint64_t owner, uint64_t stride,
                                    uint64_t current, uint64_t previous, uint64_t golden, uint64_t alternate,
                                    uint64_t *reset, uint64_t *bank, uint64_t *cur, uint64_t *prev,
                                    uint64_t *gold, uint64_t *alt);
bool vive_vp8_entropy_bank(uint64_t refresh, uint64_t *bank);
#endif
