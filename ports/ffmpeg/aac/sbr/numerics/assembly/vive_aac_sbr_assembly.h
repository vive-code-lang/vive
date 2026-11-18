/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_AAC_SBR_ASSEMBLY_H
#define VIVE_FFMPEG_AAC_SBR_ASSEMBLY_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#define VIVE_ASSEMBLY_DECL(kind) \
bool ff_vive_sbr_assembly_gain_##kind(uint64_t, uint8_t *, size_t, const uint8_t *, size_t, \
                                      uint64_t, uint64_t, uint64_t); \
bool ff_vive_sbr_assembly_noise_##kind(uint64_t, uint8_t *, size_t, const uint8_t *, size_t, \
                                       const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t); \
bool vive_aac_sbr_assemble_##kind(uint64_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, \
                                  uint8_t *, size_t, uint8_t *, size_t, const uint8_t *, size_t, \
                                  const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, \
                                  uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, \
                                  uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);

VIVE_ASSEMBLY_DECL(float)
VIVE_ASSEMBLY_DECL(fixed)
#undef VIVE_ASSEMBLY_DECL

bool ff_vive_sbr_assembly_overflow(uint64_t, uint64_t, uint64_t);
#endif
