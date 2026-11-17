/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_AVC_CABAC_RESIDUAL_H
#define VIVE_FFMPEG_AVC_CABAC_RESIDUAL_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avc_cabac_residual(const uint8_t *src, size_t bytes, uint8_t *states, size_t states_size,
                             uint8_t *cache, size_t cache_size, uint8_t *block, size_t block_size,
                             const uint8_t *scan, size_t scan_size, const uint8_t *quant, size_t quant_size,
                             uint64_t initial, uint64_t range, uint64_t end, uint64_t unchecked,
                             uint64_t field, uint64_t cat, uint64_t n, uint64_t at, uint64_t count,
                             uint64_t dc, uint64_t chroma422, uint64_t chroma444, uint64_t shift,
                             uint64_t big, uint64_t left, uint64_t top, uint64_t *low, uint64_t *span,
                             uint64_t *consumed, uint64_t *cbp);
#endif
#endif
