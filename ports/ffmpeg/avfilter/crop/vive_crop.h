/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_CROP_H
#define VIVE_CROP_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_crop_pointer(uint64_t index, uint64_t x, uint64_t y, uint64_t hsub, uint64_t vsub, uint64_t pal,
                       uint64_t pixel_step, uint64_t stride, uint64_t origin, uint64_t low, uint64_t high,
                       uint64_t w, uint64_t h, uint64_t *next);
bool vive_crop_margins(uint64_t frame, uint64_t old_start, uint64_t old_end, uint64_t offset, uint64_t size,
                       uint64_t *start, uint64_t *remainder);
bool vive_crop_clear(uint64_t ctx, uint64_t *cleared);
bool vive_crop_config(uint64_t ctx, uint64_t link, uint64_t iw, uint64_t ih, uint64_t oldw, uint64_t oldh,
                      uint64_t sn, uint64_t sd, uint64_t chromaw, uint64_t chromah, uint64_t hardware,
                      uint64_t exact, uint64_t keep, uint64_t invalid, uint64_t *status);
bool vive_crop_frame(uint64_t link, uint64_t ctx, uint64_t raw, uint64_t iw, uint64_t ih, uint64_t w, uint64_t h,
                     uint64_t oldx, uint64_t oldy, uint64_t xs, uint64_t ys, uint64_t exact, uint64_t hw,
                     uint64_t pal, uint64_t invalid, uint64_t *status);
bool vive_crop_command(uint64_t job, const uint8_t *name, size_t name_size, uint64_t oldx, uint64_t oldy,
                       uint64_t oldw, uint64_t oldh, uint64_t unsupported, uint64_t *status);
bool vive_crop_link(uint64_t hw, uint64_t input_w, uint64_t input_h, uint64_t w, uint64_t h, uint64_t *outw,
                    uint64_t *outh);
bool vive_crop_query(uint64_t bitstream, uint64_t flat_subsampled, uint64_t *rejected);

#endif

bool ff_vive_crop_begin(uint64_t handle, uint64_t hsub, uint64_t vsub);
bool ff_vive_crop_size_expr(uint64_t handle, uint64_t axis, uint64_t *bits, uint64_t *code);
bool ff_vive_crop_lrint(uint64_t bits, uint64_t *value);
bool ff_vive_crop_set_size(uint64_t handle, uint64_t axis, uint64_t value);
bool ff_vive_crop_take_expr(uint64_t handle, uint64_t axis, uint64_t *raw);
bool ff_vive_crop_free_expr(uint64_t raw);
bool ff_vive_crop_parse(uint64_t handle, uint64_t axis, uint64_t *raw, uint64_t *code);
bool ff_vive_crop_put_expr(uint64_t handle, uint64_t axis, uint64_t raw);
bool ff_vive_crop_sar(uint64_t handle, uint64_t n, uint64_t d);
bool ff_vive_crop_xy(uint64_t handle, uint64_t x, uint64_t y);
bool ff_vive_crop_report(uint64_t handle, uint64_t reason);
bool ff_vive_crop_frame_vars(uint64_t handle, uint64_t raw);
bool ff_vive_crop_position_expr(uint64_t handle, uint64_t axis, uint64_t *bits);
bool ff_vive_crop_trace(uint64_t handle);
bool ff_vive_crop_hw(uint64_t raw, uint64_t x, uint64_t y, uint64_t w, uint64_t h);
bool ff_vive_crop_dimensions(uint64_t raw, uint64_t w, uint64_t h);
bool ff_vive_crop_plane(uint64_t handle, uint64_t raw, uint64_t index, uint64_t x, uint64_t y, uint64_t pal);
bool ff_vive_crop_free(uint64_t raw);
bool ff_vive_crop_send(uint64_t handle, uint64_t raw, uint64_t *status);
bool ff_vive_crop_option(uint64_t handle, uint64_t *code);
bool ff_vive_crop_reconfigure(uint64_t handle, uint64_t side, uint64_t *code);
bool ff_vive_crop_restore(uint64_t handle, uint64_t x, uint64_t y, uint64_t w, uint64_t h);
#endif
