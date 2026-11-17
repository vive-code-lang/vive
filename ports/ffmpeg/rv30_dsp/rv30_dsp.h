/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_RV30_DSP_H
#define VIVE_RV30_DSP_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_rv30_luma(const uint8_t *src, size_t, uint8_t *dst, size_t, uint8_t *scratch, size_t,
                    uint64_t origin, uint64_t target, uint64_t stride, uint64_t side,
                    uint64_t fx, uint64_t fy, uint64_t average);
#endif
#endif
