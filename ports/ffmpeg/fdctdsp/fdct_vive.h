/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_FDCT_H
#define VIVE_FFMPEG_FDCT_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_fdct_selection(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_fdct_integer(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_fdct_faan(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_fdct_neon(uint8_t *, size_t, uint64_t);
bool vive_fdct_sse2(uint8_t *, size_t, uint64_t);
bool vive_fdct_altivec(uint8_t *, size_t, uint8_t *, size_t, uint64_t);
#endif
