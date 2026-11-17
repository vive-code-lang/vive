/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_H26X_VUI_H
#define VIVE_H26X_VUI_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_h26x_vui(const uint8_t *src, size_t src_size, uint8_t *dst, size_t dst_size,
                   uint64_t start, uint64_t limit, uint64_t *next, uint64_t *fields,
                   uint64_t *unknown_sar);
#endif
