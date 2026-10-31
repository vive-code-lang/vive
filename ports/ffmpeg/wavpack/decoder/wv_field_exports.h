/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_WV_FIELD_EXPORTS_H
#define VIVE_WV_FIELD_EXPORTS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_wv_term_fields(const uint8_t *data, size_t size, uint8_t *state, size_t extent, uint64_t *terms);
bool vive_wv_weight_fields(const uint8_t *data, size_t size, uint8_t *state, size_t extent, uint64_t terms, uint64_t stereo);
bool vive_wv_history_fields(const uint8_t *data, size_t size, uint8_t *state, size_t extent, uint64_t terms, uint64_t stereo);
bool vive_wv_median_fields(const uint8_t *data, size_t size, uint8_t *state, size_t extent, uint64_t stereo);
bool vive_wv_hybrid_fields(const uint8_t *data, size_t size, uint8_t *state, size_t extent, uint64_t stereo, uint64_t bitrate);
#endif
#endif
