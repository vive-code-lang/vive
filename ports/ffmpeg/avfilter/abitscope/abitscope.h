/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_ABITSCOPE_H
#define VIVE_FFMPEG_ABITSCOPE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_bit_formats(uint64_t job, uint64_t *code);
bool vive_bit_config(uint64_t ctx, uint64_t rate, uint64_t num, uint64_t den, uint64_t channels,
                     uint64_t oom, uint64_t *code);
bool vive_bit_colors(uint64_t ctx, const uint8_t *source, size_t source_size, uint8_t *colors,
                     size_t colors_size, uint64_t channels);
bool vive_bit_clear(uint8_t *pic, size_t pic_size, uint64_t stride, uint64_t width, uint64_t height);
bool vive_bit_activate(uint64_t ctx, uint8_t *state, size_t state_size, uint64_t hop, uint64_t channels,
                       uint64_t height, uint64_t trace, uint64_t oom, uint64_t not_ready, uint64_t *code);
bool vive_bit_uninit(uint64_t ctx);
bool vive_bit_channel(const uint8_t *src, size_t src_size, uint8_t *pic, size_t pic_size, uint8_t *counts,
                      size_t counts_size, uint64_t stride, uint64_t width, uint64_t height,
                      uint64_t channels, uint64_t channel, uint64_t depth, uint64_t trace, uint64_t scanline,
                      uint64_t rgba, uint64_t big);

bool vbt_allocate(uint64_t, uint64_t *);
bool vbt_backward(uint64_t, uint64_t *);
bool vbt_cache(uint64_t, uint64_t);
bool vbt_cached(uint64_t, uint64_t *);
bool vbt_clear(uint64_t, uint64_t);
bool vbt_clock(uint64_t, uint64_t, uint64_t);
bool vbt_clone(uint64_t, uint64_t *);
bool vbt_configure(uint64_t, uint64_t, uint64_t);
bool vbt_consume(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vbt_dispose(uint64_t);
bool vbt_draw(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vbt_forward_status(uint64_t, uint64_t *);
bool vbt_input_formats(uint64_t, uint64_t *);
bool vbt_output_formats(uint64_t, uint64_t *);
bool vbt_parse(uint64_t, const uint8_t *, size_t, uint64_t *);
bool vbt_release(uint64_t);
bool vbt_request(uint64_t);
bool vbt_stop(uint64_t, uint64_t);
bool vbt_submit(uint64_t, uint64_t, uint64_t *);
bool vbt_wanted(uint64_t, uint64_t *);
bool vbt_writable(uint64_t, uint64_t *);
#endif
