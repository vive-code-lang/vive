/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_WMA_PRO_H
#define VIVE_WMA_PRO_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_wmapro_tiles(const uint8_t *src, size_t size, uint8_t *record, size_t record_size,
    uint8_t *scratch, size_t scratch_size, uint64_t start, uint64_t limit, uint64_t samples,
    uint64_t shortest, uint64_t tiles, uint64_t channels, uint64_t sizes, uint64_t long_size,
    uint64_t *next, uint64_t *accepted);
bool vive_wmapro_fragment(const uint8_t *src, size_t size, uint8_t *dest, size_t capacity,
    uint64_t start, uint64_t limit, uint64_t length, uint64_t append, uint64_t max_size,
    uint64_t saved, uint64_t written, uint64_t origin, uint64_t *next, uint64_t *logical,
    uint64_t *used, uint64_t *first, uint64_t *accepted);
#endif
