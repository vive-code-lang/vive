/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVUTIL_LFG_H
#define VIVE_AVUTIL_LFG_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_lfg_seed(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_lfg_seed_bytes(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                         uint64_t, uint64_t, uint64_t);
bool vive_lfg_draw(uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_lfg_gaussian(uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *);
#endif
