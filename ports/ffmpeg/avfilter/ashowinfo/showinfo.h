/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_ASHOWINFO_H
#define VIVE_FFMPEG_ASHOWINFO_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vash_message(uint64_t, uint64_t, const uint8_t *, size_t);
bool vash_reserve(uint64_t, uint64_t);
bool vash_plane(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vash_header(uint64_t, uint64_t);
bool vash_print_plane(uint64_t, uint64_t);
bool vash_side(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vash_enum(uint64_t, uint64_t *);
bool vash_levels(uint64_t);
bool vash_gains(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vash_decimal(uint64_t, uint64_t);
bool vash_unknown(uint64_t);
bool vash_forward(uint64_t, uint64_t, uint64_t *);
bool vash_free(uint64_t);
bool vive_ashowinfo_checksum(const uint8_t *, size_t, uint64_t *);
bool vive_ashowinfo_frame(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t *);
#endif
