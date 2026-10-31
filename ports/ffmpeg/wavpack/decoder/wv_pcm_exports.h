/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_WV_PCM_EXPORTS_H
#define VIVE_WV_PCM_EXPORTS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_wv_extra_checksum(const uint8_t *data, size_t bytes, uint64_t *checksum);
bool vive_wv_integer_sample(const uint8_t *data, size_t bytes, uint64_t pos, uint64_t limit,
                            uint64_t sample, uint64_t has_extra, uint64_t width, uint64_t mask_and,
                            uint64_t mask_or, uint64_t shift, uint64_t hybrid, uint64_t minimum,
                            uint64_t maximum, uint64_t post_shift, uint64_t flags, uint64_t checksum,
                            uint64_t *value, uint64_t *next, uint64_t *crc);
bool vive_wv_float_sample(const uint8_t *data, size_t bytes, uint64_t pos, uint64_t limit,
                          uint64_t cap, uint64_t padding, uint64_t sample, uint64_t has_extra,
                          uint64_t flags, uint64_t shift, uint64_t max_exp, uint64_t checksum,
                          uint64_t *value, uint64_t *next, uint64_t *crc);
#endif
#endif
