/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_XIPH_ABI_H
#define VIVE_FFMPEG_XIPH_ABI_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_xiph_split_headers(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *, uint64_t *,
    uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
#endif
