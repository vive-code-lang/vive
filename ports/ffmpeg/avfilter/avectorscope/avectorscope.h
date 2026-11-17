/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_AVECTORSCOPE_H
#define VIVE_FFMPEG_AVECTORSCOPE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_vector_fade(uint8_t *pic, size_t pic_size, uint64_t stride, uint64_t width, uint64_t height,
                      uint64_t fade);
bool vive_vector_formats(uint64_t job, uint64_t *code);
bool vive_vector_hop(uint64_t rate, uint64_t num, uint64_t den, uint64_t *samples);
bool vive_vector_geometry(uint8_t *state, size_t state_size, uint64_t width, uint64_t height, uint64_t mode);
bool vive_vector_clear(uint8_t *pic, size_t pic_size, uint64_t stride, uint64_t width, uint64_t height);
bool vive_vector_job(uint64_t ctx, uint64_t height, uint64_t index, uint64_t jobs);
bool vive_vector_activate(uint64_t ctx, uint64_t hop, uint64_t height, uint64_t threads, uint64_t oom,
                          uint64_t not_ready, uint64_t *code);
bool vive_vector_project(const uint8_t *src, size_t src_size, uint8_t *pic, size_t pic_size, uint8_t *state,
                         size_t state_size, uint64_t stride, uint64_t width, uint64_t height,
                         uint64_t word_bytes, uint64_t mode, uint64_t scale, uint64_t swap, uint64_t mirror,
                         uint64_t zoom, uint64_t draw, uint64_t contrast, uint64_t big);

bool vvs_allocate(uint64_t);
bool vvs_backward(uint64_t, uint64_t *);
bool vvs_clear(uint64_t);
bool vvs_clock(uint64_t, uint64_t);
bool vvs_clone(uint64_t, uint64_t *);
bool vvs_consume(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vvs_fade_rows(uint64_t, uint64_t, uint64_t);
bool vvs_fits(uint64_t, uint64_t *);
bool vvs_forward_status(uint64_t, uint64_t *);
bool vvs_input_formats(uint64_t, uint64_t *);
bool vvs_output_formats(uint64_t, uint64_t *);
bool vvs_queued(uint64_t, uint64_t *);
bool vvs_ready(uint64_t, uint64_t);
bool vvs_release(uint64_t);
bool vvs_render(uint64_t, uint64_t);
bool vvs_request(uint64_t);
bool vvs_run_fade(uint64_t, uint64_t);
bool vvs_stereo(uint64_t, uint64_t *);
bool vvs_stop(uint64_t, uint64_t);
bool vvs_submit(uint64_t, uint64_t, uint64_t *);
bool vvs_wanted(uint64_t, uint64_t *);
bool vvs_writable(uint64_t, uint64_t *);
#endif
