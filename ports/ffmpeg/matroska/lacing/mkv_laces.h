/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MKV_LACES_H
#define VIVE_MKV_LACES_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

bool vive_mkv_block_sizes(const uint8_t *, size_t, uint64_t, uint64_t, uint8_t *, size_t,
                          uint64_t *, uint64_t *, uint64_t *, uint64_t *);
#endif
