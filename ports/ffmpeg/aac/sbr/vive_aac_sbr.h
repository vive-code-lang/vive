/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_AAC_SBR_H
#define VIVE_FFMPEG_AAC_SBR_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_aac_sbr_header(const uint8_t *, size_t, uint8_t *, size_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                         uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_aac_ps_read(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_aac_sbr_extension_float(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_aac_sbr_extension_fixed(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_aac_sbr_usac(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_aac_sbr_grid(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                       uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                       uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                       uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_aac_sbr_copy_grid(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                            const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                            uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_aac_sbr_deltas(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_aac_sbr_inverse(const uint8_t *, size_t, uint8_t *, size_t,
                          uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_aac_sbr_levels(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                         uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t *, uint64_t *, uint64_t *);
bool vive_aac_sbr_master(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_aac_sbr_derived(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_aac_sbr_patches(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_aac_sbr_limiter(uint8_t *, size_t, uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
