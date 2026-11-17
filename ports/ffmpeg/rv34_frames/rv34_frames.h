/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_RV34_FRAMES_H
#define VIVE_RV34_FRAMES_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_rv34_driver_dimensions(uint64_t job, uint64_t *width, uint64_t *height, uint64_t *columns,
                                    uint64_t *rows, uint64_t *pitch, uint64_t *x, uint64_t *y,
                                    uint64_t *reinit);
bool ff_vive_rv34_driver_picture(uint64_t job, uint64_t *current, uint64_t *last, uint64_t *next,
                                 uint64_t *type, uint64_t *left);
bool ff_vive_rv34_driver_header(uint64_t job, uint64_t at, uint64_t size, uint64_t active,
                                uint64_t *result, uint64_t *type, uint64_t *first, uint64_t *width,
                                uint64_t *height, uint64_t *q, uint64_t *pts);
bool ff_vive_rv34_driver_note(uint64_t job, uint64_t event, uint64_t a, uint64_t b);
bool ff_vive_rv34_driver_filter(uint64_t job, uint64_t row);

bool ff_vive_rv34_driver_free(uint64_t job);
bool ff_vive_rv34_driver_alloc(uint64_t job, uint64_t stride, uint64_t entries, uint64_t history,
                               uint64_t *success);
bool ff_vive_rv34_driver_history_base(uint64_t job, uint64_t offset);
bool ff_vive_rv34_driver_reinit(uint64_t job);
bool ff_vive_rv34_driver_init_mpv(uint64_t job, uint64_t *status);
bool ff_vive_rv34_driver_format(uint64_t job);
bool ff_vive_rv34_driver_common(uint64_t job, uint64_t *status);
bool ff_vive_rv34_driver_predictors(uint64_t job);
bool ff_vive_rv34_driver_codes(uint64_t job);
bool ff_vive_rv34_driver_close_mpv(uint64_t job, uint64_t *status);
bool ff_vive_rv34_driver_copy_mpv(uint64_t job, uint64_t *status);
bool ff_vive_rv34_driver_copy_clock(uint64_t job);

bool ff_vive_rv34_driver_start_slice(uint64_t job, uint64_t end, uint64_t quant, uint64_t left,
                                     uint64_t x, uint64_t y);
bool ff_vive_rv34_driver_history(uint64_t job, uint64_t rotate);
bool ff_vive_rv34_driver_init_block(uint64_t job);
bool ff_vive_rv34_driver_stream(uint64_t job, uint64_t *skip, uint64_t *bits);
bool ff_vive_rv34_driver_tail(uint64_t job, uint64_t width, uint64_t *bits);
bool ff_vive_rv34_driver_macroblock(uint64_t job, uint64_t inter, uint64_t origin, uint64_t *status);
bool ff_vive_rv34_driver_position(uint64_t job, uint64_t x, uint64_t y);
bool ff_vive_rv34_driver_after_block(uint64_t job, uint64_t remaining, uint64_t first_line);
bool ff_vive_rv34_driver_progress(uint64_t job, uint64_t row);
bool ff_vive_rv34_driver_conceal(uint64_t job, uint64_t sx, uint64_t sy, uint64_t x, uint64_t y,
                                 uint64_t error);

bool ff_vive_rv34_driver_ref(uint64_t job, uint64_t source, uint64_t *result);
bool ff_vive_rv34_driver_unref_next(uint64_t job);
bool ff_vive_rv34_driver_got(uint64_t job, uint64_t value);
bool ff_vive_rv34_driver_export(uint64_t job, uint64_t source);
bool ff_vive_rv34_driver_end_er(uint64_t job);
bool ff_vive_rv34_driver_end_frame(uint64_t job);
bool ff_vive_rv34_driver_clear_left(uint64_t job);
bool ff_vive_rv34_driver_size_check(uint64_t job, uint64_t w, uint64_t h, uint64_t *status);
bool ff_vive_rv34_driver_sar(uint64_t job, uint64_t *num, uint64_t *den);
bool ff_vive_rv34_driver_multiply(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t *num,
                                  uint64_t *den);
bool ff_vive_rv34_driver_set_size(uint64_t job, uint64_t w, uint64_t h, uint64_t n, uint64_t d,
                                  uint64_t *status);
bool ff_vive_rv34_driver_resize(uint64_t job, uint64_t *status);
bool ff_vive_rv34_driver_start_frame(uint64_t job, uint64_t type, uint64_t *status);
bool ff_vive_rv34_driver_start_er(uint64_t job);
bool ff_vive_rv34_driver_scratch(uint64_t job, uint64_t *present, uint64_t *pitch, uint64_t *uv);
bool ff_vive_rv34_driver_scratch_alloc(uint64_t job, uint64_t size, uint64_t *success);
bool ff_vive_rv34_driver_scratch_plane(uint64_t job, uint64_t chroma, uint64_t index, uint64_t offset);
bool ff_vive_rv34_driver_clock(uint64_t job, uint64_t *last, uint64_t *next);
bool ff_vive_rv34_driver_reference_time(uint64_t job, uint64_t current, uint64_t previous);
bool ff_vive_rv34_driver_bidir_time(uint64_t job, uint64_t current, uint64_t mw1, uint64_t mw2,
                                    uint64_t w1, uint64_t w2, uint64_t scaled);
bool ff_vive_rv34_driver_ready(uint64_t job);
bool ff_vive_rv34_driver_previous_start(uint64_t job, uint64_t *index);
bool ff_vive_rv34_driver_window(uint64_t job, uint64_t end, uint64_t left);
bool ff_vive_rv34_driver_end(uint64_t job, uint64_t end);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_rv34_frame(const uint8_t *packet, size_t, uint64_t ctx, uint64_t discard, uint64_t threads,
                     uint64_t filter, uint64_t invalid, uint64_t nomem, uint64_t *status);
bool vive_rv34_open(uint64_t ctx, uint64_t nomem, uint64_t *status);
bool vive_rv34_close(uint64_t ctx, uint64_t *status);
bool vive_rv34_update(uint64_t ctx, uint64_t identical, uint64_t initialized, uint64_t nomem, uint64_t *status);
bool vive_rv34_tail(const uint8_t *data, size_t, uint8_t *state, size_t, uint64_t width, uint64_t *value);
bool vive_rv34_history(uint8_t *history, size_t, uint64_t rotate);
#endif
#endif
