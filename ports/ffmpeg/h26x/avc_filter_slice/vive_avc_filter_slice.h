/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVC_FILTER_SLICE_H
#define VIVE_AVC_FILTER_SLICE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avc_border_copy(const uint8_t *, size_t, uint8_t *, size_t);
bool vive_avc_border(uint64_t ctx, uint64_t simple, uint64_t paired, uint64_t odd, uint64_t field, uint64_t shift,
                     uint64_t format, uint64_t gray, uint64_t stride, uint64_t uvstride);
bool vive_avc_slice_filter(uint64_t ctx, uint64_t start, uint64_t end, uint64_t row, uint64_t pitch, uint64_t shift,
                           uint64_t format, uint64_t chroma_y, uint64_t paired, uint64_t field, uint64_t stride,
                           uint64_t uvstride, uint64_t postponed, uint64_t enabled, uint64_t qscale);
#endif

bool vafs_copy_border(uint64_t ctx, uint64_t bank, uint64_t plane, uint64_t offset,
                      uint64_t at, uint64_t width);
bool vafs_kind(uint64_t ctx, uint64_t xy, uint64_t *kind, uint64_t *interlaced);
bool vafs_set_field(uint64_t ctx, uint64_t field);
bool vafs_position(uint64_t ctx, uint64_t x, uint64_t y, uint64_t xy, uint64_t luma,
                   uint64_t chroma, uint64_t stride, uint64_t uvstride);
bool vafs_backup(uint64_t ctx);
bool vafs_caches(uint64_t ctx, uint64_t kind, uint64_t *skip);
bool vafs_quant(uint64_t ctx, uint64_t xy, uint64_t *qp);
bool vafs_set_qp(uint64_t ctx, uint64_t qp);
bool vafs_finish(uint64_t ctx, uint64_t x, uint64_t y);
bool vafs_filter_mbaff(uint64_t ctx);
bool vafs_filter_frame(uint64_t ctx);
#endif
