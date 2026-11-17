/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVUTIL_RIPEMD_H
#define VIVE_AVUTIL_RIPEMD_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
bool vive_ripe_init(uint8_t *, size_t, uint64_t bits, uint64_t *words, uint64_t *accepted);
bool vive_ripe_absorb(uint8_t *, size_t, uint8_t *, size_t, const uint8_t *, size_t,
                      uint64_t mode, uint64_t total, uint64_t *next);
bool vive_ripe_final(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                     uint64_t mode, uint64_t width, uint64_t total, uint64_t *next);
#endif
