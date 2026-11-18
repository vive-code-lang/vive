/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_VVC_INTER_PARTITIONS_H
#define VIVE_FFMPEG_VVC_INTER_PARTITIONS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
extern const uint8_t ff_vvc_gpm_weights[6][112*112];
bool ff_vive_part_plane(uint64_t handle, uint64_t c, uint64_t *hs, uint64_t *vs, uint64_t *shift, uint64_t *stride);
bool ff_vive_part_gpm_source(uint64_t handle, uint64_t index, uint64_t *flag);
bool ff_vive_part_gpm_ref(uint64_t handle, uint64_t index, uint64_t list, uint64_t *valid, uint64_t *scaled);
bool ff_vive_part_gpm_mc(uint64_t handle, uint64_t index, uint64_t c, uint64_t x, uint64_t y, uint64_t w, uint64_t h);
bool ff_vive_part_gpm_scaled(uint64_t handle, uint64_t index, uint64_t c, uint64_t x, uint64_t y, uint64_t w, uint64_t h);
bool ff_vive_part_blend(uint64_t handle, uint64_t c, uint64_t offset, uint64_t stride, uint64_t w, uint64_t h,
                        uint64_t bank, uint64_t first, uint64_t sx, uint64_t sy);
bool ff_vive_part_other_motion(uint64_t frame, uint64_t x, uint64_t y, uint64_t *ax, uint64_t *ay,
                               uint64_t *bx, uint64_t *by);
bool ff_vive_part_affine_refs(uint64_t handle, uint64_t x, uint64_t y, uint64_t *status);
bool ff_vive_part_affine_scaled(uint64_t handle, uint64_t list, uint64_t *scaled);
bool ff_vive_part_scaled_luma(uint64_t handle, uint64_t list, uint64_t offset, uint64_t stride,
                              uint64_t x, uint64_t y, uint64_t w, uint64_t h);
bool ff_vive_part_prof_uni(uint64_t handle, uint64_t list, uint64_t offset, uint64_t stride,
                           uint64_t x, uint64_t y, uint64_t w, uint64_t h);
bool ff_vive_part_prof_bi(uint64_t handle, uint64_t offset, uint64_t stride,
                          uint64_t x, uint64_t y, uint64_t w, uint64_t h);
bool ff_vive_part_chroma_block(uint64_t handle, uint64_t x, uint64_t y, uint64_t w, uint64_t h,
                               uint64_t cw, uint64_t ch);
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_vvc_partition_gpm(uint64_t job, uint64_t x, uint64_t y, uint64_t w, uint64_t h,
                            uint64_t format, uint64_t partition, uint64_t l0);
bool vive_vvc_partition_affine(uint64_t job, uint64_t x, uint64_t y, uint64_t w, uint64_t h, uint64_t cols,
                               uint64_t rows, uint64_t format, uint64_t hs, uint64_t vs, uint64_t flags,
                               uint64_t bidir, uint64_t l0);
bool vive_vvc_partition_chroma(uint64_t frame, uint64_t x, uint64_t y, uint64_t w, uint64_t h,
                               uint64_t hs, uint64_t vs, uint64_t ax, uint64_t ay, uint64_t bx, uint64_t by,
                               uint64_t *lx, uint64_t *ly, uint64_t *rx, uint64_t *ry);
#endif
#endif
