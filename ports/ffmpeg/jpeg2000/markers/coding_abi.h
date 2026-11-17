/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_J2KM_CODING_ABI_H
#define VIVE_J2KM_CODING_ABI_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_j2km_coding_note(uint64_t ctx, uint64_t reason, uint64_t a, uint64_t b);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_j2km_cap(uint64_t, const uint8_t *, size_t, uint64_t, uint8_t *, size_t,
                   uint64_t *, uint64_t *);
bool vive_j2km_coding(uint64_t, const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                      uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                      uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_j2km_roi(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                   uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_j2km_quantization(uint64_t, const uint8_t *, size_t, uint8_t *, size_t,
                            uint8_t *, size_t, uint8_t *, size_t, const uint8_t *, size_t,
                            uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
#endif
#endif
