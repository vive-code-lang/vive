/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_MATH_TABLES_H
#define VIVE_AAC_MATH_TABLES_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_aac_gain_tables(uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool vive_aac_cbrt_odd(uint8_t *, size_t, uint64_t, uint64_t);
bool vive_aac_cbrt_pack(uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_aac_kbd_window(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_aac_sine_window(uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
#endif
