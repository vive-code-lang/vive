/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_AAC_PSDSP_RVV_H
#define VIVE_FFMPEG_AAC_PSDSP_RVV_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_aac_psdsp_rvv_select(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_aac_psdsp_rvv_energy(uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t);
bool vive_aac_psdsp_filter_rvv(uint8_t *, size_t, uint8_t *, size_t, const uint8_t *, size_t,
                              const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_aac_psdsp_rvv_interpolate(uint8_t *, size_t, uint8_t *, size_t, const uint8_t *, size_t,
                                    const uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
#endif
