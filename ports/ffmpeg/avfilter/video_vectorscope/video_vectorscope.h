/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VIDEO_VECTORSCOPE_H
#define VIVE_VIDEO_VECTORSCOPE_H
#include <stddef.h>
#include <stdint.h>
#include <stdbool.h>

bool vive_vectorscope_config(uint8_t *p0, size_t n0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t x9, uint64_t x10, uint64_t x11, uint64_t x12, uint64_t *result0, uint64_t *result1);
bool vive_vectorscope_envelope(uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5);
bool vive_vectorscope_fill(uint8_t *p0, size_t n0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5);
bool vive_vectorscope_finish(uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint8_t *p2, size_t n2, uint8_t *p3, size_t n3, const uint8_t *p4, size_t n4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t x9, uint64_t x10, uint64_t x11, uint64_t x12, uint64_t x13, uint64_t x14, uint64_t x15);
bool vsc_formats_in(uint64_t, uint64_t, uint64_t *);
bool vsc_format_at(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vsc_formats_out(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vectorscope_formats(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t *result);
bool vsc_allocate(uint64_t, uint64_t *);
bool vsc_release(uint64_t);
bool vsc_clear_plane(uint64_t, uint64_t, uint64_t, uint64_t);
bool vsc_projection(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vsc_envelope(uint64_t, uint64_t, uint64_t, uint64_t);
bool vsc_finish(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vsc_graticule(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vsc_flip(uint64_t, uint64_t, uint64_t);
bool vsc_submit(uint64_t, uint64_t *);
bool vive_vectorscope_frame(const uint8_t *p0, size_t n0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t x9, uint64_t x10, uint64_t x11, uint64_t x12, uint64_t x13, uint64_t x14, uint64_t *result);
bool vive_vectorscope_graticule(uint8_t *p0, size_t n0, const uint8_t *p1, size_t n1, const uint8_t *p2, size_t n2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t x9, uint64_t x10, uint64_t x11, uint64_t x12);
bool vive_vectorscope_project(const uint8_t *p0, size_t n0, const uint8_t *p1, size_t n1, const uint8_t *p2, size_t n2, const uint8_t *p3, size_t n3, uint8_t *p4, size_t n4, uint8_t *p5, size_t n5, uint8_t *p6, size_t n6, uint64_t x7, uint64_t x8, uint64_t x9, uint64_t x10, uint64_t x11, uint64_t x12, uint64_t x13, uint64_t x14, uint64_t x15, uint64_t x16, uint64_t x17, uint64_t x18, uint64_t x19, uint64_t x20);
#endif
