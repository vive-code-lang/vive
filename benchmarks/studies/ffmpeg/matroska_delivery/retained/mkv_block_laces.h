/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MATROSKA_BLOCK_LACES_H
#define VIVE_MATROSKA_BLOCK_LACES_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_mkv_block_laces(const uint8_t *src, size_t size, uint64_t mode,
                          uint8_t *sizes_le, size_t capacity,
                          uint64_t *offset, uint64_t *frames);
#endif
