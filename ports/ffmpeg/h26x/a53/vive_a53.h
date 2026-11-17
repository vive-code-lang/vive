/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_A53_H
#define VIVE_FFMPEG_A53_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_a53_allocation(uint64_t payload, uint64_t prefix, uint64_t *wire, uint64_t *total);
bool vive_a53_write(const uint8_t *, size_t, uint8_t *, size_t);
bool vive_a53_read(const uint8_t *, size_t, uint8_t *, size_t, uint64_t old,
                   uint64_t max_input, uint64_t *count, uint64_t *size);
#endif
