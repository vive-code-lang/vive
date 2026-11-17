/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVUTIL_MURMUR3_H
#define VIVE_AVUTIL_MURMUR3_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_murmur_seed(uint8_t *, size_t, uint64_t seed);
bool vive_murmur_init(uint8_t *, size_t);
bool vive_murmur_update(uint8_t *, size_t, const uint8_t *, size_t);
bool vive_murmur_finish(uint8_t *, size_t, uint8_t *, size_t);
#endif
