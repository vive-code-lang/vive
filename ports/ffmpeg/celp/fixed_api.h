/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_CELP_FIXED_API_H
#define VIVE_FFMPEG_CELP_FIXED_API_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_celp_convolve(uint8_t *, size_t,
                        const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t,
                        const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t,
                        uint64_t);
bool vive_celp_lp_synthesis(uint8_t *, size_t,
                            const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t,
                            const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t,
                            uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
#endif
