/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_INTERPOLATION_H
#define VIVE_VVC_INTERPOLATION_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vvc_fir_finish(uint64_t job, const uint8_t *prediction, size_t size);
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_vvc_fir_windows(uint64_t stride, uint64_t dststride, uint64_t width, uint64_t height,
                          uint64_t depth, uint64_t taps, uint64_t mx, uint64_t my, uint64_t mode,
                          uint64_t *back, uint64_t *size, uint64_t *first, uint64_t *origin, uint64_t *dest);
bool vive_vvc_fir_block(uint64_t job, const uint8_t *src, size_t size, const uint8_t *hf, size_t hbytes,
                        const uint8_t *vf, size_t vbytes, uint8_t *tmp, size_t tmplen, uint8_t *pred, size_t predlen,
                        uint64_t first, uint64_t stride, uint64_t width, uint64_t height, uint64_t depth,
                        uint64_t big, uint64_t taps, uint64_t mx, uint64_t my);
bool vive_vvc_fir_compose(const uint8_t *prediction, size_t size, uint8_t *dst, size_t dst_size, uint64_t origin,
                         uint64_t stride, uint64_t width, uint64_t height, uint64_t depth, uint64_t big,
                         uint64_t mode, uint64_t denom, uint64_t weight, uint64_t offset);
#endif
#endif
