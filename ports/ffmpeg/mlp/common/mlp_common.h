/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_MLP_COMMON_H
#define VIVE_FFMPEG_MLP_COMMON_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_mlp_checksum16(const uint8_t *, size_t, uint64_t *);
bool vive_mlp_checksum8(const uint8_t *, size_t, uint64_t *);
bool vive_mlp_restart_checksum(const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_mlp_parity(const uint8_t *, size_t, uint64_t *);
bool vive_mlp_major(const uint8_t *, size_t, uint8_t *, size_t, uint64_t *, uint64_t *);
#endif
