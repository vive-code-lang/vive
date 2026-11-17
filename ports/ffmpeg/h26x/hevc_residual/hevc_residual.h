/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HEVC_RESIDUAL_H
#define VIVE_HEVC_RESIDUAL_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool ff_vive_res_read(uint64_t job, uint64_t bank, uint64_t cells, uint64_t capacity, uint64_t end,
                      uint64_t intra, uint64_t mode, uint64_t *count, uint64_t *x, uint64_t *y,
                      uint64_t *skip, uint64_t *rdpcm, uint64_t *direction, uint64_t *errors);
bool ff_vive_res_error(uint64_t job, uint64_t index);
bool ff_vive_res_quant(uint64_t job, uint64_t bank, uint64_t cells, uint64_t count, uint64_t matrix,
                       uint64_t pps_offset, uint64_t slice_offset, uint64_t cu_offset, uint64_t intra, uint64_t skip);
bool ff_vive_res_transform(uint64_t job, uint64_t bank, uint64_t cells, uint64_t intra, uint64_t mode,
                           uint64_t skip, uint64_t rdpcm, uint64_t dir, uint64_t x, uint64_t y);
bool ff_vive_res_cross(uint64_t job, uint64_t cells, uint64_t component);
bool ff_vive_res_add(uint64_t job, uint64_t bank, uint64_t worker, uint64_t offset);
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
#include <vive_hevc_quant.h>
#include <vive_hevc_cross.h>
bool vive_hevc_residual_block(uint64_t job, uint64_t log_size, uint64_t component, uint64_t x,
    uint64_t y, uint64_t stride, uint64_t hs, uint64_t vs, uint64_t pixel_shift, uint64_t prediction,
    uint64_t intra_tag, uint64_t luma_mode, uint64_t chroma_mode, uint64_t available, uint64_t padding,
    uint64_t matrix, uint64_t pps_cb, uint64_t pps_cr, uint64_t slice_cb, uint64_t slice_cr,
    uint64_t cu_cb, uint64_t cu_cr, uint64_t cross);
bool vive_hevc_residual_read(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
    uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
    uint64_t initial, uint64_t size, uint64_t end, uint64_t unchecked, uint64_t ctx,
    uint64_t log_size, uint64_t chroma, uint64_t scan, uint64_t big, uint64_t bypass,
    uint64_t intra, uint64_t mode, uint64_t skip_enabled, uint64_t skip_limit,
    uint64_t explicit_rdpcm, uint64_t implicit_rdpcm, uint64_t skip_context,
    uint64_t persistent, uint64_t hiding, uint64_t *low, uint64_t *range, uint64_t *next,
    uint64_t *count, uint64_t *last_x, uint64_t *last_y, uint64_t *skip,
    uint64_t *rdpcm, uint64_t *direction, uint64_t *diagnostics);
bool vive_hevc_residual_transform(uint8_t *, size_t, uint8_t *, size_t, uint64_t log_size,
    uint64_t depth, uint64_t big, uint64_t chroma, uint64_t bypass, uint64_t intra,
    uint64_t mode, uint64_t skip, uint64_t rdpcm, uint64_t direction, uint64_t implicit_rdpcm,
    uint64_t rotate, uint64_t x, uint64_t y);
#endif
#endif
