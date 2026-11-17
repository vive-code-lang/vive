/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWS_ROWS_H
#define VIVE_SWS_ROWS_H
#include <stdbool.h>
#include <stdint.h>

bool ff_vive_sws_row_window(uint64_t state, uint64_t plane, uint64_t *source_y, uint64_t *target_y,
                            uint64_t *height, uint64_t *capacity);
bool ff_vive_sws_row_replace(uint64_t state, uint64_t plane, uint64_t y, uint64_t height);
bool ff_vive_sws_row_height(uint64_t state, uint64_t plane, uint64_t height);
bool ff_vive_sws_h_sample(uint64_t state, uint64_t action, uint64_t plane, uint64_t source,
                          uint64_t target, uint64_t sw, uint64_t dw);
bool ff_vive_sws_h_chroma_pair(uint64_t state, uint64_t u, uint64_t v, uint64_t du, uint64_t dv,
                               uint64_t sw, uint64_t dw);
bool ff_vive_sws_h_range(uint64_t state, uint64_t chroma, uint64_t u, uint64_t v, uint64_t width);
bool ff_vive_sws_h_read(uint64_t state, uint64_t action, uint64_t luma, uint64_t chroma,
                        uint64_t target, uint64_t width);
bool ff_vive_sws_h_allocate(uint64_t state, uint64_t storage, uint64_t *ok);
bool ff_vive_sws_h_connect(uint64_t state, uint64_t stage, uint64_t alpha);
bool vive_swd_h_init(uint64_t state, uint64_t stage, uint64_t source_alpha, uint64_t target_alpha,
                     uint64_t nomem, uint64_t *status);
bool vive_swd_h_rows(uint64_t state, uint64_t stage, uint64_t y, uint64_t count,
                     uint64_t source_width, uint64_t target_width, uint64_t source_h, uint64_t dest_h,
                     uint64_t source_v, uint64_t alpha, uint64_t flags, uint64_t *result);
bool ff_vive_sws_v_create(uint64_t state, uint64_t slot, uint64_t kind, uint64_t count,
                          uint64_t alpha, uint64_t *ok);
bool ff_vive_sws_v_ready(uint64_t state);
bool ff_vive_sws_v_axis(uint64_t state, uint64_t slot, uint64_t packed, uint64_t axis, uint64_t mmx);
bool ff_vive_sws_v_callback(uint64_t state, uint64_t slot, uint64_t kind, uint64_t packed);
bool ff_vive_sws_v_position(uint64_t state, uint64_t axis, uint64_t row, uint64_t *position);
bool ff_vive_sws_v_weights(uint64_t state, uint64_t axis, uint64_t row, uint64_t *a, uint64_t *b);
bool ff_vive_sws_v_planar(uint64_t state, uint64_t kind, uint64_t plane, uint64_t first,
                          uint64_t target, uint64_t weights, uint64_t width, uint64_t dither);
bool ff_vive_sws_v_color(uint64_t state, uint64_t kind, uint64_t y, uint64_t cy, uint64_t first_y,
                         uint64_t first_c, uint64_t weights_y, uint64_t weights_c, uint64_t width,
                         uint64_t alpha_y, uint64_t alpha_c);
bool ff_vive_sws_v_mmx_weights(uint64_t state, uint64_t luma, uint64_t chroma);
bool ff_vive_sws_v_warn(uint64_t state);
bool vive_swd_v_init(uint64_t state, uint64_t yuv, uint64_t gray, uint64_t alpha, uint64_t need_alpha,
                     uint64_t packed, uint64_t nomem, uint64_t *status);
bool vive_swd_v_bind(uint64_t state, uint64_t total, uint64_t gamma, uint64_t yuv, uint64_t gray,
                     uint64_t alpha, uint64_t lum, uint64_t chr, uint64_t mmx, uint64_t interleaved,
                     uint64_t one, uint64_t two, uint64_t packed);
bool vive_swd_v_rows(uint64_t state, uint64_t kind, uint64_t y, uint64_t dest_width,
                     uint64_t horizontal, uint64_t vertical, uint64_t alpha, uint64_t lum,
                     uint64_t chr, uint64_t mmx, uint64_t dither, uint64_t flags, uint64_t *written);
#endif
