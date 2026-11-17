/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFPROBE_TEXT_CORE_API_H
#define VIVE_FFPROBE_TEXT_CORE_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_ffprobe_text_dump(uint64_t x0, const uint8_t *p1, size_t n1, uint8_t *p2, size_t n2, uint64_t x3);
bool vive_ffprobe_text_field(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t *result);
bool vive_ffprobe_text_hash(uint64_t x0, const uint8_t *p1, size_t n1, const uint8_t *p2, size_t n2, uint8_t *p3, size_t n3, uint64_t *result);
bool vive_ffprobe_text_section(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7);
bool vive_ffprobe_text_utf8(uint64_t x0, const uint8_t *p1, size_t n1, uint8_t *p2, size_t n2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t *result0, uint64_t *result1);
bool vive_ffprobe_value_quantity(uint8_t *p0, size_t n0, const uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t x7);
bool vive_ffprobe_value_rational(uint8_t *p0, size_t n0, uint64_t x1, uint64_t x2, uint64_t x3);
bool vive_ffprobe_value_timestamp(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5);

bool ff_vive_text_append(uint64_t, uint8_t *, size_t, uint64_t);
bool ff_vive_text_assert_integer(uint64_t);
bool ff_vive_text_bad_level(uint64_t, uint64_t);
bool ff_vive_text_bad_section(uint64_t, uint64_t);
bool ff_vive_text_checked_part(uint64_t, uint64_t, uint64_t *);
bool ff_vive_text_count_field(uint64_t);
bool ff_vive_text_enter(uint64_t, uint64_t, uint64_t);
bool ff_vive_text_finish_parent(uint64_t, uint64_t);
bool ff_vive_text_hash_hex(uint64_t, uint8_t *, size_t);
bool ff_vive_text_integer(uint64_t);
bool ff_vive_text_invalid_bytes(uint64_t, uint8_t *, size_t, uint64_t);
bool ff_vive_text_invalid_pair(uint64_t);
bool ff_vive_text_invalid_string(uint64_t);
bool ff_vive_text_newline(uint64_t);
bool ff_vive_text_parent(uint64_t, uint64_t, uint64_t *);
bool ff_vive_text_replaced(uint64_t, uint64_t);
bool ff_vive_text_replacement(uint64_t);
bool ff_vive_text_reset_hash(uint64_t);
bool ff_vive_text_retained(uint64_t, uint64_t, uint64_t);
bool ff_vive_text_section_footer(uint64_t);
bool ff_vive_text_section_header(uint64_t, uint64_t);
bool ff_vive_text_selected(uint64_t, uint64_t *);
bool ff_vive_text_set_level(uint64_t, uint64_t);
bool ff_vive_text_string(uint64_t);
bool ff_vive_text_update_hash(uint64_t, const uint8_t *, size_t);
bool ff_vive_value_absent(uint64_t, uint64_t);
bool ff_vive_value_float(uint64_t, uint64_t, uint8_t *, size_t, uint64_t *);
bool ff_vive_value_log(uint64_t, uint64_t, uint64_t *);
bool ff_vive_value_native_trunc(uint64_t, uint64_t, uint64_t *);
bool ff_vive_value_seconds(uint64_t, uint64_t, uint64_t);
bool ff_vive_value_ticks(uint64_t, uint64_t, uint64_t);
bool ff_vive_value_timebase(uint64_t, uint64_t *, uint64_t *);
#endif
