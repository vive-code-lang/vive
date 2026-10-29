/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SRT_CALLS_H
#define VIVE_SRT_CALLS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_srt_header(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_srt_packet(uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t,
                     uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
#endif
