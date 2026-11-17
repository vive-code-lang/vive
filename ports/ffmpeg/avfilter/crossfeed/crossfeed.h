/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_CROSSFEED_H
#define VIVE_FFMPEG_CROSSFEED_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "crossfeed_frame_io.h"

bool vxf_sin(uint64_t, uint64_t *);
bool vxf_cos(uint64_t, uint64_t *);
bool vxf_sqrt(uint64_t, uint64_t *);
bool vxf_exp10(uint64_t, uint64_t *);
bool vxf_tune(uint64_t);
bool vxf_reserve(uint64_t, uint64_t);
bool vive_crossfeed_coefficients(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_crossfeed_samples(const uint8_t *, size_t, const uint8_t *, size_t,
                            uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                            uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_crossfeed_setup(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

#endif
