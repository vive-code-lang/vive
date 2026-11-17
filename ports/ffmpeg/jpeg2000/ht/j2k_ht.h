/* SPDX-License-Identifier: LGPL-2.1-or-later AND BSD-3-Clause */
#ifndef VIVE_J2K_HT_H
#define VIVE_J2K_HT_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_j2k_ht_header(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                        uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                        uint64_t *, uint64_t *);
bool vive_j2k_ht_cleanup(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *,
                         size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                         uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_j2k_ht_refine(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                        uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                        uint64_t, uint64_t, uint64_t);
bool vive_j2k_ht_reconstruct(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t,
                             uint64_t, uint64_t, uint64_t, uint64_t);
#endif
#endif
