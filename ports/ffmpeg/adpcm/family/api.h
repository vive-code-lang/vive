/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_ADPCM_LIFECYCLE_H
#define VIVE_FFMPEG_ADPCM_LIFECYCLE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_adpcm_admit(uint64_t codec, uint64_t channels, uint64_t bits, uint64_t align,
                      uint64_t version, uint64_t *error, uint64_t *planar);
bool vive_adpcm_seed(const uint8_t *extra, size_t bytes, uint64_t codec,
                     uint64_t *seeded, uint64_t *version, uint64_t *first, uint64_t *second,
                     uint64_t *index0, uint64_t *index1, uint64_t *step);
#endif
