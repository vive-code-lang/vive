/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_RV34_TRANSFORM_H
#define VIVE_RV34_TRANSFORM_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_rv34_inverse(uint8_t *block, size_t, uint8_t *scratch, size_t, uint64_t big);
bool vive_rv34_inverse_dc(uint8_t *block, size_t, uint64_t big);
bool vive_rv34_add(uint8_t *pixels, size_t, uint8_t *block, size_t, uint8_t *scratch, size_t,
                   uint64_t origin, uint64_t stride, uint64_t big);
bool vive_rv34_add_dc(uint8_t *pixels, size_t, uint64_t origin, uint64_t stride, uint64_t dc);
bool vive_svq3_luma_dc(const uint8_t *input, size_t, uint8_t *output, size_t,
                       uint8_t *scratch, size_t, uint64_t qp, uint64_t big);
bool vive_svq3_add(uint8_t *pixels, size_t, uint8_t *block, size_t, uint8_t *scratch, size_t,
                   uint64_t origin, uint64_t stride, uint64_t qp, uint64_t mode, uint64_t big);
#endif
#endif
