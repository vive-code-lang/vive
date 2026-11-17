/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_PULSATOR_H
#define VIVE_FFMPEG_PULSATOR_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vpu_format(uint64_t, uint64_t *);
bool vpu_stereo(uint64_t, uint64_t *);
bool vpu_output(uint64_t, uint64_t, uint64_t *);
bool vpu_render(uint64_t, uint64_t, uint64_t);
bool vpu_free(uint64_t);
bool vpu_send(uint64_t, uint64_t, uint64_t *);

bool vive_pulsator_frequency(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_pulsator_samples(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t,
                           uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_pulsator_frame(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_pulsator_formats(uint64_t, uint64_t *);
#endif
