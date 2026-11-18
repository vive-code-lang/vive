/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_TIMESTAMP_H
#define VIVE_FFMPEG_TIMESTAMP_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_ff_timestamp_trim(uint8_t *, size_t, uint64_t, uint64_t);
bool vive_ff_timestamp_text(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_timestamp_print(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
