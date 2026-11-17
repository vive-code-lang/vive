/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVUTIL_CRC_H
#define VIVE_AVUTIL_CRC_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_crc_init(uint8_t *, size_t, uint64_t reflected, uint64_t bits,
                   uint64_t polynomial, uint64_t machine, uint64_t small, uint64_t big);
bool vive_crc_init_builtin(uint8_t *, size_t, uint64_t id, uint64_t machine, uint64_t small, uint64_t big);
bool vive_crc_lookup(uint64_t id, uint64_t machine, uint64_t *storage);
bool vive_crc_update(const uint8_t *table, size_t table_bytes, const uint8_t *src,
                     size_t len, uint64_t seed, uint64_t alignment, uint64_t big, uint64_t *out);
#endif
