/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWSCALE_PIXEL_TABLES_H
#define VIVE_SWSCALE_PIXEL_TABLES_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_sws_table_palette(const uint8_t *, size_t, const uint8_t *, size_t,
                            uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
#endif
