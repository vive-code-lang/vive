/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HEVC_TRANSFORMS_H
#define VIVE_HEVC_TRANSFORMS_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
#include "hevc_mc.h"
#include "hevc_filter.h"

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_ff_plane_window(uint64_t stride, uint64_t rows, uint64_t row_bytes, uint64_t *origin, uint64_t *span);
bool vive_hevc_inverse_transform(uint8_t *, size_t, uint8_t *, size_t, uint64_t size,
                                 uint64_t limit, uint64_t depth, uint64_t big, uint64_t sine);
bool vive_hevc_inverse_dc(uint8_t *, size_t, uint64_t depth, uint64_t big);
bool vive_hevc_dequant(uint8_t *, size_t, uint64_t log_size, uint64_t depth, uint64_t big);
bool vive_hevc_rdpcm(uint8_t *, size_t, uint64_t size, uint64_t vertical, uint64_t big);
bool vive_hevc_add_residual(uint8_t *, size_t, const uint8_t *, size_t, uint64_t origin,
                            uint64_t stride, uint64_t size, uint64_t depth, uint64_t big);
bool vive_hevc_pcm(const uint8_t *, size_t, uint8_t *, size_t, uint64_t origin,
                   uint64_t stride, uint64_t width, uint64_t height, uint64_t depth,
                   uint64_t bits, uint64_t start, uint64_t big, uint64_t *end);
#endif
#endif
