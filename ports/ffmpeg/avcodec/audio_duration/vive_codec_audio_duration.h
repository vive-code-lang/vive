/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_CODEC_AUDIO_DURATION_H
#define VIVE_CODEC_AUDIO_DURATION_H
#include <stdbool.h>
#include <stdint.h>

bool vive_acdur_bits(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_acdur_pcm(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_acdur_duration(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_acdur_bitrate(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_acdur_pixel_bits(uint64_t format, uint64_t *bits);

/* Host projections used by the checked workers. */
bool ff_vive_acdur_pixel_bits(uint64_t, uint64_t *);
#endif
