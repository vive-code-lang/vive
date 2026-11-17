/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HALF_TABLES_H
#define VIVE_HALF_TABLES_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_ffhalf_widen_tables(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool vive_ffhalf_narrow_tables(uint8_t *, size_t, uint8_t *, size_t, uint64_t);
#endif
