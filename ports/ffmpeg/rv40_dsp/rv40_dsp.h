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
bool vive_rv40_edge_strength(const uint8_t *, size_t, uint64_t origin, uint64_t step, uint64_t advance,
                             uint64_t beta, uint64_t beta2, uint64_t edge,
                             uint64_t *p, uint64_t *q, uint64_t *strong);
bool vive_rv40_edge_weak(uint8_t *, size_t, uint64_t origin, uint64_t step, uint64_t advance,
                         uint64_t p, uint64_t q, uint64_t alpha, uint64_t beta,
                         uint64_t limit, uint64_t q_limit, uint64_t p_limit);
bool vive_rv40_edge_strong(uint8_t *, size_t, uint64_t origin, uint64_t step, uint64_t advance,
                           uint64_t alpha, uint64_t limit, uint64_t dmode, uint64_t chroma);
#endif
#endif
