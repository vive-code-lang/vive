/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HEVC_CROSS_H
#define VIVE_HEVC_CROSS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_hevc_cross_begin(uint64_t job, uint64_t component, uint64_t permitted, uint64_t coded,
                           uint64_t inter, uint64_t mode, uint64_t *active, uint64_t *scale);
bool vive_hevc_cross_apply(const uint8_t *luma, size_t luma_bytes, uint8_t *chroma,
                           size_t chroma_bytes, uint64_t scale, uint64_t add, uint64_t big);
bool ff_vive_hevc_cross_magnitude(uint64_t job, uint64_t index, uint64_t bin, uint64_t *bit);
bool ff_vive_hevc_cross_sign(uint64_t job, uint64_t index, uint64_t *bit);
#endif
