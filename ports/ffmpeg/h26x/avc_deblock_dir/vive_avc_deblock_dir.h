/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVC_DEBLOCK_DIR_H
#define VIVE_AVC_DEBLOCK_DIR_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_avc_dir_mb_kind(uint64_t ctx, uint64_t mb, uint64_t *kind);
bool ff_vive_avc_dir_neighbor_coeff(uint64_t ctx, uint64_t mb, uint64_t coded, uint64_t *bits);
bool ff_vive_avc_dir_neighbor_qp(uint64_t ctx, uint64_t mb, uint64_t *y, uint64_t *cb, uint64_t *cr);
bool ff_vive_avc_dir_apply(uint64_t ctx, uint64_t plane, uint64_t op, uint64_t x, uint64_t y,
                           uint64_t stride, uint64_t strengths, uint64_t qp, uint64_t boundary);
bool ff_vive_avc_dir_trace(uint64_t ctx, uint64_t dir, uint64_t qp, uint64_t stride,
                           uint64_t strengths, uint64_t detailed);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avc_deblock_direction(uint64_t ctx, const uint8_t *nnz, size_t nnz_size,
                                const uint8_t *refs, size_t ref_size, const uint8_t *mv, size_t mv_size,
                                uint64_t dir, uint64_t mb, uint64_t mb_y, uint64_t mb_stride,
                                uint64_t top, uint64_t left_type, uint64_t top_type, uint64_t type,
                                uint64_t mbaff, uint64_t field_picture, uint64_t cabac, uint64_t cbp,
                                uint64_t lists, uint64_t limit, uint64_t big, uint64_t qp,
                                uint64_t cb, uint64_t cr, uint64_t format, uint64_t chroma, uint64_t first);
#endif
#endif
