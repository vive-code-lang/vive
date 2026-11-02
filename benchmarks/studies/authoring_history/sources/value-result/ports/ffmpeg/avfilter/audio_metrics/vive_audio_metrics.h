/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AUDIO_METRICS_H
#define VIVE_AUDIO_METRICS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_metric_plane_bytes(uint64_t, uint64_t, uint64_t *);
#ifdef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
#include <vive_link_frames.h>
static inline bool ff_vive_metric_accumulate(uint64_t, uint64_t, uint64_t, uint64_t *);
static inline bool ff_vive_metric_difference(uint64_t, uint64_t, uint64_t, uint64_t *);
static inline bool ff_vive_metric_add_product(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#else
bool ff_vive_metric_accumulate(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_metric_difference(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_metric_add_product(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_metric_pair(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_metric_reduce(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
#endif
#endif
