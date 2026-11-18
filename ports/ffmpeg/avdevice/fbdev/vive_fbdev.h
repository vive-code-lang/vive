/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FBDEV_H
#define VIVE_FBDEV_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool ff_vive_fb_advance(uint64_t, uint64_t);
bool ff_vive_fb_allocate(uint64_t, uint64_t, uint64_t *);
bool ff_vive_fb_clock(uint64_t *);
bool ff_vive_fb_close_fd(uint64_t);
bool ff_vive_fb_delay(uint64_t);
bool ff_vive_fb_describe(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_fb_dimensions(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_fb_discard(uint64_t);
bool ff_vive_fb_draw_packet(uint64_t, uint64_t, uint64_t *);
bool ff_vive_fb_format(uint64_t, uint64_t *);
bool ff_vive_fb_grab(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_fb_in_connect(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_fb_in_refresh(uint64_t);
bool ff_vive_fb_in_release(uint64_t);
bool ff_vive_fb_info(uint64_t, uint64_t, uint64_t *);
bool ff_vive_fb_list_close(uint64_t);
bool ff_vive_fb_list_describe(uint64_t, uint64_t *);
bool ff_vive_fb_list_drop(uint64_t);
bool ff_vive_fb_list_new(uint64_t, uint64_t *);
bool ff_vive_fb_list_open(uint64_t, uint64_t, uint64_t *);
bool ff_vive_fb_list_publish(uint64_t, uint64_t *);
bool ff_vive_fb_list_query(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_fb_map(uint64_t, uint64_t *);
bool ff_vive_fb_open_fd(uint64_t, uint64_t *);
bool ff_vive_fb_out_connect(uint64_t, uint64_t *);
bool ff_vive_fb_out_refresh(uint64_t);
bool ff_vive_fb_out_release(uint64_t);
bool ff_vive_fb_same_format(uint64_t, uint64_t *);
bool ff_vive_fb_schedule(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_fb_stream(uint64_t, uint64_t *);
bool ff_vive_fb_unmap(uint64_t);
bool ff_vive_fb_video_stream(uint64_t, uint64_t *);
bool vive_fbdev_close(uint64_t x0);
bool vive_fbdev_copy(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t x9, uint64_t x10, uint64_t *result);
bool vive_fbdev_draw(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t x9, uint64_t x10, uint64_t x11, uint64_t x12, uint64_t *result);
bool vive_fbdev_input_close(uint64_t x0, uint64_t *result);
bool vive_fbdev_input_open(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t *result);
bool vive_fbdev_input_packet(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t *result);
bool vive_fbdev_list(uint64_t x0, uint64_t x1, uint64_t *result);
bool vive_fbdev_open(uint64_t x0, uint64_t x1, uint64_t *result0, uint64_t *result1);
bool vive_fbdev_output_close(uint64_t x0, uint64_t *result);
bool vive_fbdev_output_open(uint64_t x0, uint64_t x1, uint64_t *result);
bool vive_fbdev_output_packet(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t *result);
bool vive_fbdev_pixel(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t *result);
#endif
