/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MATROSKA_SEEK_H
#define VIVE_MATROSKA_SEEK_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_mkv_time_us(const uint8_t *, size_t, uint64_t *);
bool vive_mkv_seek_cue(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                       uint64_t *, uint64_t *, uint64_t *);
bool vive_mkv_seek_packet(const uint8_t *, size_t, const uint8_t *, size_t,
                          uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_mkv_seek_index(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool mkv_seek_entry(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
#endif
