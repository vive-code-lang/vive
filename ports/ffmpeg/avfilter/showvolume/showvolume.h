/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_SHOWVOLUME_H
#define VIVE_FFMPEG_SHOWVOLUME_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_show_gradient(uint8_t *lut, size_t lut_size, uint64_t channel, uint64_t width, uint64_t expr);
bool vive_show_fade_table(uint8_t *ramp, size_t ramp_size, uint64_t factor);
bool vive_show_background(uint8_t *pic, size_t pic_size, const uint8_t *ramp, size_t ramp_size,
                          uint64_t stride, uint64_t width, uint64_t height, uint64_t alpha, uint64_t factor,
                          uint64_t fresh, uint64_t big);
bool vive_show_label(uint8_t *pic, size_t pic_size, const uint8_t *font, size_t font_size,
                     const uint8_t *text, size_t text_size, uint64_t stride, uint64_t width, uint64_t height,
                     uint64_t thickness, uint64_t border, uint64_t channel, uint64_t vertical,
                     uint64_t value);
bool vive_show_start(uint64_t ctx, uint64_t has_expression, uint64_t *code);
bool vive_show_formats(uint64_t job, uint64_t *code);
bool vive_show_input(uint64_t ctx, uint64_t width, uint64_t channels, uint64_t rate, uint64_t num,
                     uint64_t den, uint64_t duration, uint64_t opacity, uint64_t oom, uint64_t *code);
bool vive_show_output(uint64_t ctx, uint64_t width, uint64_t thickness, uint64_t border, uint64_t channels,
                      uint64_t vertical);
bool vive_show_channel(const uint8_t *src, size_t src_size, uint8_t *pic, size_t pic_size,
                       const uint8_t *colors, size_t colors_size, uint8_t *state, size_t state_size,
                       uint64_t stride, uint64_t width, uint64_t thickness, uint64_t border,
                       uint64_t channel, uint64_t vertical, uint64_t step, uint64_t mode,
                       uint64_t logarithmic, uint64_t keep, uint64_t color, uint64_t big);
bool vive_show_activate(uint64_t ctx, uint64_t samples, uint64_t channels, uint64_t thickness,
                        uint64_t names, uint64_t values, uint64_t oom, uint64_t not_ready, uint64_t *code);

bool vsv_allocate(uint64_t);
bool vsv_background(uint64_t, uint64_t);
bool vsv_backward(uint64_t, uint64_t *);
bool vsv_canvas(uint64_t, uint64_t *);
bool vsv_clone(uint64_t, uint64_t *);
bool vsv_consume(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vsv_eval_color(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vsv_forward_status(uint64_t, uint64_t *);
bool vsv_gradient(uint64_t, uint64_t, uint64_t);
bool vsv_input_format(uint64_t, uint64_t *);
bool vsv_input_storage(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vsv_level(uint64_t, uint64_t, uint64_t);
bool vsv_measure(uint64_t, uint64_t, uint64_t);
bool vsv_name(uint64_t, uint64_t, uint64_t);
bool vsv_output_format(uint64_t, uint64_t *);
bool vsv_parse(uint64_t, uint64_t *);
bool vsv_queued(uint64_t, uint64_t *);
bool vsv_ready(uint64_t, uint64_t);
bool vsv_release(uint64_t);
bool vsv_request(uint64_t);
bool vsv_send(uint64_t, uint64_t, uint64_t *);
bool vsv_set_output(uint64_t, uint64_t, uint64_t);
bool vsv_stop(uint64_t, uint64_t);
bool vsv_timestamp(uint64_t, uint64_t);
bool vsv_wanted(uint64_t, uint64_t *);
bool vsv_write_frame(uint64_t, uint64_t, uint64_t *, uint64_t *);
#endif
