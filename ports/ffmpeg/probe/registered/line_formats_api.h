/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFPROBE_LINE_FORMATS_API_H
#define VIVE_FFPROBE_LINE_FORMATS_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_ffprobe_line_field(uint64_t x0, uint8_t *p1, size_t n1, const uint8_t *p2, size_t n2, const uint8_t *p3, size_t n3, const uint8_t *p4, size_t n4, uint64_t x5, uint64_t x6, uint64_t x7, uint64_t x8, uint64_t x9, uint64_t x10, uint64_t x11);
bool vive_ffprobe_line_options(const uint8_t *p0, size_t n0, const uint8_t *p1, size_t n1, uint64_t x2, uint64_t *result0, uint64_t *result1, uint64_t *result2);
bool vive_ffprobe_line_section(uint64_t x0, uint8_t *p1, size_t n1, uint64_t x2, const uint8_t *p3, size_t n3, const uint8_t *p4, size_t n4, const uint8_t *p5, size_t n5, const uint8_t *p6, size_t n6, uint64_t x7, uint64_t x8, uint64_t x9, uint64_t x10, uint64_t x11, uint64_t x12, uint64_t x13, uint64_t x14, uint64_t x15, uint64_t x16, uint64_t x17, uint64_t x18, uint64_t x19, uint64_t *result0, uint64_t *result1);

bool ff_vive_line_append(uint64_t, const uint8_t *, size_t);
bool ff_vive_line_append_byte(uint64_t, uint64_t);
bool ff_vive_line_append_chunk(uint64_t, uint8_t *, size_t, uint64_t);
bool ff_vive_line_clear(uint64_t);
bool ff_vive_line_emit_path(uint64_t, uint64_t);
bool ff_vive_line_present(uint64_t, uint64_t *);
#endif
