/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_SHOWWAVES_H
#define VIVE_FFMPEG_SHOWWAVES_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_wave_activate(uint64_t ctx, uint8_t *global, size_t global_size, uint64_t width, uint64_t n,
                        uint64_t d, uint64_t oom, uint64_t not_ready, uint64_t *code);
bool vive_wave_picture_input(uint64_t ctx, uint8_t *global, size_t global_size, uint64_t input, uint64_t oom,
                             uint64_t *code);
bool vive_wave_picture_request(uint64_t ctx, uint8_t *global, size_t global_size, uint64_t width,
                               uint64_t eof, uint64_t invalid, uint64_t *code);
bool vive_wave_uninit(uint64_t ctx);
bool vive_wave_init(uint64_t ctx, uint64_t single);
bool vive_wave_formats(uint64_t job, uint64_t *code);
bool vive_wave_config(uint64_t ctx, uint8_t *global, size_t global_size, uint64_t single, uint64_t rate,
                      uint64_t width, uint64_t channels, uint64_t user_n, uint64_t user_d, uint64_t rate_num,
                      uint64_t rate_den, uint64_t split, uint64_t full, uint64_t oom, uint64_t invalid,
                      uint64_t *code);
bool vive_wave_colors(uint64_t ctx, const uint8_t *source, size_t source_size, uint8_t *colors,
                      size_t colors_size, uint64_t channels, uint64_t pixel_bytes, uint64_t intensity);
bool vive_wave_picture_config(uint64_t ctx, uint64_t channels, uint64_t oom, uint64_t *code);
bool vive_wave_clear(uint8_t *pic, size_t pic_size, uint64_t stride, uint64_t width, uint64_t height,
                     uint64_t pixel_bytes);
bool vive_wave_stream(const uint8_t *src, size_t src_size, uint8_t *pic, size_t pic_size, uint8_t *history,
                      size_t history_size, uint8_t *previous, size_t previous_size, uint8_t *global,
                      size_t global_size, const uint8_t *colors, size_t colors_size, uint64_t stride,
                      uint64_t width, uint64_t height, uint64_t channels, uint64_t depth, uint64_t mode,
                      uint64_t scale, uint64_t full, uint64_t split, uint64_t n, uint64_t d, uint64_t big,
                      uint64_t *delay);
bool vive_wave_accumulate(const uint8_t *src, size_t src_size, uint8_t *pic, size_t pic_size,
                          uint8_t *previous, size_t previous_size, uint8_t *sums, size_t sums_size,
                          uint8_t *progress, size_t progress_size, const uint8_t *colors, size_t colors_size,
                          uint64_t stride, uint64_t width, uint64_t height, uint64_t channels,
                          uint64_t depth, uint64_t scale, uint64_t full, uint64_t split, uint64_t peak,
                          uint64_t per_column, uint64_t last, uint64_t big);

bool vwx_backward(uint64_t, uint64_t *);
bool vwx_colors(uint64_t, uint64_t, uint64_t);
bool vwx_configure_link(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vwx_consume(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vwx_dispose(uint64_t);
bool vwx_enqueue(uint64_t, uint64_t, uint64_t *);
bool vwx_first_node(uint64_t, uint64_t *);
bool vwx_forward_status(uint64_t, uint64_t *);
bool vwx_has_picture(uint64_t, uint64_t *);
bool vwx_input_format(uint64_t, uint64_t *);
bool vwx_log_columns(uint64_t, uint64_t);
bool vwx_new_picture(uint64_t);
bool vwx_output_formats(uint64_t, uint64_t *);
bool vwx_parse_color(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t *);
bool vwx_picture_mode(uint64_t);
bool vwx_pop(uint64_t, uint64_t *);
bool vwx_prepare(uint64_t);
bool vwx_pts(uint64_t, uint64_t *);
bool vwx_release(uint64_t);
bool vwx_request(uint64_t);
bool vwx_request_one(uint64_t, uint64_t *);
bool vwx_scan_node(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vwx_stop(uint64_t, uint64_t);
bool vwx_storage(uint64_t, uint64_t, uint64_t);
bool vwx_submit(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vwx_sums(uint64_t, uint64_t);
bool vwx_too_few(uint64_t);
bool vwx_trace(uint64_t, uint64_t, uint64_t *);
bool vwx_wanted(uint64_t, uint64_t *);
#endif
