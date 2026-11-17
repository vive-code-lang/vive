/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_HEVC_TRANSFORM_TREE_H
#define VIVE_FFMPEG_HEVC_TRANSFORM_TREE_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_hevc_transform_tree(uint64_t job, uint64_t x, uint64_t y, uint64_t base_x, uint64_t base_y,
    uint64_t shift, uint64_t depth, uint64_t quadrant, uint64_t flags, uint64_t format,
    uint64_t minimum, uint64_t maximum, uint64_t max_depth, uint64_t intra_split, uint64_t pred,
    uint64_t part, uint64_t inter_depth, uint64_t disabled, uint64_t enable_bypass,
    uint64_t bypass, uint64_t *status);
bool vive_hevc_transform_mark(uint8_t *, size_t, uint64_t pitch, uint64_t width, uint64_t height,
    uint64_t x, uint64_t y, uint64_t shift, uint64_t minimum, uint64_t value);
#endif
bool ff_vive_tt_modes(uint64_t job, uint64_t luma, uint64_t chroma);
bool ff_vive_tt_split(uint64_t job, uint64_t shift, uint64_t *bit);
bool ff_vive_tt_chroma(uint64_t job, uint64_t depth, uint64_t *bit);
bool ff_vive_tt_luma(uint64_t job, uint64_t depth, uint64_t *bit);
bool ff_vive_tt_unit(uint64_t job, uint64_t x, uint64_t y, uint64_t base_x, uint64_t base_y,
    uint64_t shift, uint64_t quadrant, uint64_t luma, uint64_t flags, uint64_t *status);
bool ff_vive_tt_mark_luma(uint64_t job, uint64_t x, uint64_t y, uint64_t shift);
bool ff_vive_tt_strength(uint64_t job, uint64_t x, uint64_t y, uint64_t shift);
bool ff_vive_tt_bypass(uint64_t job, uint64_t x, uint64_t y, uint64_t shift);
#endif
