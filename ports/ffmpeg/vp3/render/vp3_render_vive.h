/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VP3_RENDER_H
#define VIVE_VP3_RENDER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool ff_vp3r_edge(uint64_t job, uint64_t ref, uint64_t x, uint64_t y, uint8_t *dst, size_t length,
                  uint64_t origin, uint64_t pitch, uint64_t size);
bool ff_vp3r_predict(uint64_t job, uint64_t ref, uint64_t sx, uint64_t sy, uint64_t x, uint64_t y,
                     uint64_t phase, uint64_t cross, const uint8_t *temp, size_t length, uint64_t origin);
bool ff_vp3r_await(uint64_t job, uint64_t ref, uint64_t row);
bool ff_vp3r_transform(uint64_t job, uint64_t x, uint64_t y, uint64_t kind, uint8_t *block, size_t length);
bool ff_vp3r_frame_filter(uint64_t job, uint64_t x, uint64_t y, uint64_t vertical);
bool ff_vp3r_overflow(uint64_t job);
bool ff_vp3r_report(uint64_t job, uint64_t row);
bool ff_vp3r_draw(uint64_t job, uint64_t next, uint64_t first, uint64_t chroma, uint64_t rows);
bool ff_vp3r_band(uint64_t job, uint64_t y);
bool ff_vp3r_plane(uint64_t job, uint64_t plane, uint64_t slice);
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_vp3_render_band(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7);
bool vive_vp3_render_filter(uint64_t x0, const uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6);
bool vive_vp3_render_plane(uint64_t x0, const uint8_t *p1, size_t n1, const uint8_t *p2, size_t n2, uint8_t *p3, size_t n3, uint8_t *p4, size_t n4, uint8_t *p5, size_t n5, const uint8_t *p6, size_t n6, const uint8_t *p7, size_t n7, const uint8_t *p8, size_t n8, uint8_t *p9, size_t n9, uint8_t *p10, size_t n10, uint64_t x11, uint64_t x12, uint64_t x13, uint64_t x14, uint64_t x15, uint64_t x16, uint64_t x17, uint64_t x18, uint64_t x19, uint64_t x20, uint64_t x21, uint64_t x22, uint64_t x23, uint64_t x24, uint64_t x25);
bool vive_vp3_render_slice(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5);
#endif
#endif
