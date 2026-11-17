/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MP4_PCM_H
#define VIVE_MP4_PCM_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_mp4_pcm_read(const uint8_t *, size_t, uint64_t tag, uint64_t stream,
                       uint64_t *status, uint64_t *kind, uint64_t *bits);
bool vive_mp4_srat_read(const uint8_t *, size_t, uint64_t size, uint64_t stream, uint64_t audio,
                        uint64_t isom, uint64_t *action, uint64_t *rate);
bool vive_mp4_pcm_write(uint8_t *, size_t, const uint8_t *, size_t, uint64_t codec, uint64_t big,
                        uint64_t raw_width, uint64_t exact_width, uint64_t *used);
bool vive_mp4_srat_write(uint8_t *, size_t, uint64_t rate, uint64_t *used);
#endif
