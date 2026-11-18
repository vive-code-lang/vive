/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HALFPEL_H
#define VIVE_HALFPEL_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_hpel_predict(const uint8_t *src, size_t src_bytes, uint8_t *dst, size_t dst_bytes,
                       uint64_t first_source, uint64_t first_dest, uint64_t stride,
                       uint64_t width, uint64_t height, uint64_t dx, uint64_t dy,
                       uint64_t rounding, uint64_t blend);
bool vive_hpel_predict_shared(uint8_t *data, size_t size, uint64_t first_source, uint64_t first_dest,
                              uint64_t stride, uint64_t width, uint64_t height, uint64_t dx, uint64_t dy,
                              uint64_t rounding, uint64_t blend);
#endif
#endif
