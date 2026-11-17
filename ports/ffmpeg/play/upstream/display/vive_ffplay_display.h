/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFPLAY_DISPLAY_H
#define VIVE_FFPLAY_DISPLAY_H
#include <stdbool.h>
#include <stdint.h>

bool vive_ffplay_display_rect(uint64_t left, uint64_t top, uint64_t screen_w, uint64_t screen_h, uint64_t pic_w, uint64_t pic_h, uint64_t sar_n, uint64_t sar_d, uint64_t *x, uint64_t *y, uint64_t *w, uint64_t *h);
bool vive_ffplay_display_default_size(uint64_t screen_w, uint64_t screen_h, uint64_t pic_w, uint64_t pic_h, uint64_t sar_n, uint64_t sar_d, uint64_t *w, uint64_t *h);
bool vive_ffplay_display_fill(uint64_t x, uint64_t y, uint64_t w, uint64_t h);
bool vive_ffplay_display_format(uint64_t input, uint64_t *texture, uint64_t *mode);
bool vive_ffplay_display_allocate(uint64_t slot, uint64_t format, uint64_t w, uint64_t h, uint64_t blend, uint64_t initialize, uint64_t *code);
bool vive_ffplay_display_upload(uint64_t slot, uint64_t frame, uint64_t sdl, uint64_t blend, uint64_t w, uint64_t h, uint64_t *status);

bool ffplay_display_draw_box(uint64_t x, uint64_t y, uint64_t w, uint64_t h);
bool ffplay_display_constants(uint64_t *red, uint64_t *red1, uint64_t *blue, uint64_t *blue1, uint64_t *none, uint64_t *blend, uint64_t *unknown, uint64_t *iyuv, uint64_t *argb, uint64_t *count);
bool ffplay_display_map(uint64_t i, uint64_t *format, uint64_t *texture);
bool ffplay_display_handle(uint64_t slot, uint64_t *handle);
bool ffplay_display_dimensions(uint64_t handle, uint64_t *format, uint64_t *w, uint64_t *h);
bool ffplay_display_destroy(uint64_t handle);
bool ffplay_display_create(uint64_t slot, uint64_t format, uint64_t w, uint64_t h, uint64_t *handle);
bool ffplay_display_blend(uint64_t handle, uint64_t mode);
bool ffplay_display_lock(uint64_t handle, uint64_t *address, uint64_t *pitch);
bool ffplay_display_clear(uint64_t address, uint64_t count);
bool ffplay_display_unlock(uint64_t handle);
bool ffplay_display_log(uint64_t w, uint64_t h, uint64_t format);
bool ffplay_display_plane(uint64_t frame, uint64_t index, uint64_t *data, uint64_t *stride);
bool ffplay_display_update(uint64_t handle, uint64_t data, uint64_t stride, uint64_t *code);
bool ffplay_display_update_yuv(uint64_t handle, uint64_t y, uint64_t ys, uint64_t u, uint64_t us, uint64_t v, uint64_t vs, uint64_t *code);
bool ffplay_display_mixed(void);
#endif
