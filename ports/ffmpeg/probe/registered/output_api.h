/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFPROBE_OUTPUT_API_H
#define VIVE_FFPROBE_OUTPUT_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_field_integer(uint64_t, const uint8_t *, size_t, uint64_t);
bool ff_vive_field_ts(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t);
bool ff_vive_field_time(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_field_ratio(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_field_text(uint64_t, const uint8_t *, size_t, const uint8_t *, size_t, uint64_t);
bool ff_vive_field_string(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t);
bool ff_vive_field_decimal(uint64_t, const uint8_t *, size_t, uint64_t);
bool ff_vive_field_unit(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t);
bool ff_vive_field_character(uint64_t, const uint8_t *, size_t, uint64_t);
#endif
