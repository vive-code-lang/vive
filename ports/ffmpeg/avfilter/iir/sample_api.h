/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_AIIR_SAMPLE_API_H
#define VIVE_FFMPEG_AIIR_SAMPLE_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_aiir_direct_row(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                          uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_aiir_lattice_row(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                           uint8_t *, size_t, uint8_t *, size_t,
                           uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_aiir_sos_row(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                       uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
