/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VIDEO_STARTCODE_H
#define VIVE_VIDEO_STARTCODE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_ff_start_candidate(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_ff_start_arm(const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_ff_start_code(const uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *);
#endif
