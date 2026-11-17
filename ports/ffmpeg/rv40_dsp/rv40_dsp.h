/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_RV40_DSP_H
#define VIVE_RV40_DSP_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_rv40_qpel_support(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_rv40_qpel(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                    uint64_t so, uint64_t target, uint64_t stride, uint64_t size,
                    uint64_t phase, uint64_t avg);
bool vive_rv40_chroma(const uint8_t *, size_t, uint8_t *, size_t, uint64_t so, uint64_t target,
                      uint64_t stride, uint64_t w, uint64_t h, uint64_t fx, uint64_t fy, uint64_t avg);
bool vive_rv40_weight(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                      uint64_t origin, uint64_t stride, uint64_t size, uint64_t w1,
                      uint64_t w2, uint64_t scaled);
#endif
#endif
