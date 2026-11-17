/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_AAC_PSDSP_H
#define VIVE_FFMPEG_AAC_PSDSP_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

bool vive_aac_psdsp_interleave(uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t);
bool vive_aac_psdsp_deinterleave(uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t);

#define VIVE_AAC_PSDSP_KERNELS(kind) \
bool vive_aac_psdsp_energy_##kind(uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t); \
bool vive_aac_psdsp_scale_##kind(uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, \
                                uint64_t, uint64_t); \
bool vive_aac_psdsp_filter_##kind(uint8_t *, size_t, uint8_t *, size_t, const uint8_t *, size_t, \
                                 const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t); \
bool vive_aac_psdsp_decorrelate_##kind(uint8_t *, size_t, uint8_t *, size_t, const uint8_t *, size_t, \
                                      const uint8_t *, size_t, const uint8_t *, size_t, \
                                      const uint8_t *, size_t, uint64_t, uint64_t, uint64_t); \
bool vive_aac_psdsp_interpolate_##kind(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, \
                                      const uint8_t *, size_t, const uint8_t *, size_t, \
                                      uint64_t, uint64_t, uint64_t);
VIVE_AAC_PSDSP_KERNELS(float)
VIVE_AAC_PSDSP_KERNELS(fixed)
#undef VIVE_AAC_PSDSP_KERNELS

#endif
