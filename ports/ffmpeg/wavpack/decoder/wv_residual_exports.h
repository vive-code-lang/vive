/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_WV_RESIDUAL_EXPORTS_H
#define VIVE_WV_RESIDUAL_EXPORTS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_wv_residual(const uint8_t *data, size_t extent, uint8_t *state, size_t state_bytes,
                      uint64_t pos, uint64_t limit, uint64_t channel, uint64_t stereo,
                      uint64_t hybrid, uint64_t hybrid_rate, uint64_t *sample,
                      uint64_t *next, uint64_t *terminal);
#endif
#endif
