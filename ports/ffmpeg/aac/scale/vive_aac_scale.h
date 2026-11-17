/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_SCALE_H
#define VIVE_AAC_SCALE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_aac_sections(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                       uint64_t, uint64_t, uint64_t, uint8_t *, size_t,
                       uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_aac_scale_clip(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_aac_scalefactors(const uint8_t *, size_t, uint64_t, uint64_t,
                           const uint8_t *, size_t, const uint8_t *, size_t,
                           uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                           uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_aac_scale_dequant(const uint8_t *, size_t, const uint8_t *, size_t,
                            uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
