/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AV_BASE64_H
#define VIVE_AV_BASE64_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

static inline bool ff_vive_b64_tail_byte(uint64_t tail, uint64_t at, uint64_t *byte)
{
    *byte = ((const uint8_t *)(uintptr_t)tail)[at];
    return true;
}

bool vive_av_b64_encoded_size(uint64_t size, uint64_t capacity, uint64_t *need);
bool vive_av_b64_encode(const uint8_t *before, size_t before_size,
                        const uint8_t *after, size_t after_size,
                        uint8_t *dst, size_t capacity,
                        const uint8_t *alphabet, size_t alphabet_size,
                        uint64_t middle, uint64_t shared);
bool vive_av_b64_decode(const uint8_t *before, size_t before_size,
                        const uint8_t *after, size_t after_size,
                        uint8_t *dst, size_t capacity,
                        const uint8_t *table, size_t table_size,
                        uint64_t middle, uint64_t shared, uint64_t tail, uint64_t *written);
#endif
