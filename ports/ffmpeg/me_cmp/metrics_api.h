/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_ME_METRICS_API_H
#define VIVE_FFMPEG_ME_METRICS_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_me_tile(uint64_t, uint64_t, uint64_t, uint64_t *);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_me_metric_select(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_me_metric_tiles(uint64_t, uint64_t, uint64_t *);
bool vive_me_coeff_abs(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_me_hadamard(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_me_zero(uint64_t *);
#endif
#endif
