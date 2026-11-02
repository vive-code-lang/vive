/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_STACK_H
#define VIVE_FFMPEG_STACK_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_stack_options(uint64_t job, const uint8_t *name, size_t name_size,
                        const uint8_t *fill, size_t fill_size, uint64_t layout, uint64_t rows,
                        uint64_t cols, uint64_t count, uint64_t *vertical, uint64_t *horizontal,
                        uint64_t *out_rows, uint64_t *out_cols, uint64_t *inputs,
                        uint64_t *filled, uint64_t *problem);
bool ff_vive_stack_color(uint64_t job, uint64_t *parsed);
bool ff_vive_stack_rate(uint64_t job, uint64_t i, uint64_t *num, uint64_t *den);
bool vive_stack_formats(uint64_t filled, uint64_t bitstream, uint64_t hardware,
                        uint64_t palette, uint64_t *reject);
bool vive_stack_timing(uint64_t job, uint64_t count, uint64_t num, uint64_t den,
                       uint64_t shortest, uint64_t stop, uint64_t infinity,
                       uint64_t *variable, uint64_t *after);
bool vive_stack_grid(uint64_t job, uint64_t mode, uint64_t rows, uint64_t columns,
                     uint64_t first_w, uint64_t first_h, uint64_t chroma_shift, uint64_t invalid,
                     uint64_t *width, uint64_t *height, uint64_t *result);
bool vive_stack_layout(uint64_t job, uint8_t *layout, size_t bytes, uint64_t count,
                       uint64_t shift, uint64_t long_bits, uint64_t invalid,
                       uint64_t *width, uint64_t *height, uint64_t *result);
bool ff_vive_stack_input(uint64_t job, uint64_t index, uint64_t *width, uint64_t *height);
bool ff_vive_stack_place(uint64_t job, uint64_t index, uint64_t w, uint64_t h, uint64_t chroma_h,
                         uint64_t x, uint64_t y, uint64_t chroma_y, uint64_t set_x, uint64_t set_y,
                         uint64_t *status);
bool ff_vive_stack_mismatch(uint64_t job, uint64_t reason, uint64_t index, uint64_t found, uint64_t expected);
bool ff_vive_stack_shape(uint64_t job, uint64_t index, uint64_t w, uint64_t h, uint64_t chroma_h,
                         uint64_t *status);
bool ff_vive_stack_offset(uint64_t job, uint64_t index, uint64_t x, uint64_t y, uint64_t chroma_y,
                          uint64_t *status);
bool ff_vive_stack_range(void);
bool ff_vive_stack_scan_eof(void);
bool vive_stack_collisions(uint64_t job, uint64_t inputs, uint64_t planes, uint64_t *shared);
bool ff_vive_stack_rectangle(uint64_t job, uint64_t input, uint64_t plane, uint64_t *x, uint64_t *y, uint64_t *width, uint64_t *height);
bool vive_stack_frame(uint64_t job, uint64_t inputs, uint64_t planes, uint64_t filled, uint64_t threads,
                      uint64_t nomem, uint64_t invalid, uint64_t *status);
bool ff_vive_stack_view(uint64_t job, uint64_t raw, uint64_t kind, uint64_t index, uint64_t plane,
                        uint64_t *base, uint64_t *width, uint64_t *rows, uint64_t *pitch);
bool ff_vive_stack_acquire(uint64_t job, uint64_t input, uint64_t *status);
bool ff_vive_stack_allocate(uint64_t job, uint64_t *raw);
bool ff_vive_stack_prepare(uint64_t job, uint64_t raw);
bool ff_vive_stack_execute(uint64_t job, uint64_t raw, uint64_t jobs);
bool ff_vive_stack_release(uint64_t raw);
bool ff_vive_stack_submit(uint64_t job, uint64_t raw, uint64_t *status);
bool vive_stack_slice(uint64_t job, uint64_t worker, uint64_t workers, uint64_t inputs, uint64_t planes);
bool vive_stack_copy(const uint8_t *src, size_t src_size, uint8_t *dst, size_t dst_size, uint64_t *copied);
bool ff_vive_stack_tile_size(uint64_t job, uint64_t input, uint64_t plane, uint64_t *rows, uint64_t *bulk);
bool ff_vive_stack_copy_run(uint64_t job, uint64_t input, uint64_t plane, uint64_t row, uint64_t count);
#endif
