/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVC_DEBLOCK_H
#define VIVE_AVC_DEBLOCK_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avc_edge_thresholds(const uint8_t *strengths, size_t size, uint64_t big, uint64_t step,
                              uint64_t qp, uint64_t a, uint64_t b, uint64_t chroma, uint64_t intra,
                              uint64_t *mode, uint64_t *alpha, uint64_t *beta, uint64_t *clips);
bool vive_avc_deblock_mb(const uint8_t *nz, size_t nz_size, uint64_t ctx, uint64_t x, uint64_t y,
                         uint64_t pitch, uint64_t depth, uint64_t alpha_offset, uint64_t beta_offset,
                         uint64_t format, uint64_t gray, uint64_t mbaff, uint64_t field, uint64_t cabac);
#endif

bool vad_mb_type(uint64_t ctx, uint64_t xy, uint64_t *kind, uint64_t *intra,
                 uint64_t *interlaced);
bool vad_left(uint64_t ctx, uint64_t side, uint64_t *xy, uint64_t *kind,
              uint64_t *intra, uint64_t *interlaced, uint64_t *dct8);
bool vad_cbp(uint64_t ctx, uint64_t xy, uint64_t *pattern);
bool vad_coeff(uint64_t ctx, uint64_t xy, uint64_t at, uint64_t *nnz);
bool vad_quants(uint64_t ctx, uint64_t xy, uint64_t *y, uint64_t *cb, uint64_t *cr);
bool vad_mbaff(uint64_t ctx, uint64_t plane, uint64_t row, uint64_t scale, uint64_t packed,
               uint64_t qp, uint64_t a, uint64_t b, uint64_t chroma);
bool vad_direction(uint64_t ctx, uint64_t xy, uint64_t kind, uint64_t limit, uint64_t first,
                   uint64_t a, uint64_t b, uint64_t chroma, uint64_t direction);
#endif
