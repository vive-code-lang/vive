/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HW_ENCODE_HEVC_H
#define VIVE_HW_ENCODE_HEVC_H
#include <stdbool.h>
#include <stdint.h>

bool ff_hwe_reset(uint64_t job);
bool ff_hwe_format(uint64_t job, uint64_t *components, uint64_t *hs, uint64_t *vs, uint64_t *depth);
bool ff_hwe_bad_format(uint64_t job);
bool ff_hwe_settings(uint64_t job, uint64_t *profile, uint64_t *level_known, uint64_t *level,
    uint64_t *tier, uint64_t *gop, uint64_t *bdepth, uint64_t *b_per_p);
bool ff_hwe_extents(uint64_t job, uint64_t *surface_w, uint64_t *surface_h, uint64_t *width,
    uint64_t *height);
bool ff_hwe_rate(uint64_t job, uint64_t *fnumer, uint64_t *fden, uint64_t *tnumer, uint64_t *tden);
bool ff_hwe_aspect(uint64_t job, uint64_t *numerator, uint64_t *denominator);
bool ff_hwe_colour(uint64_t job, uint64_t *range, uint64_t *primaries, uint64_t *transfer,
    uint64_t *matrix, uint64_t *location);
bool ff_hwe_options(uint64_t job, uint64_t *qp, uint64_t *cu_delta);
bool ff_hwe_grid(uint64_t job, uint64_t *cols, uint64_t *rows, uint64_t *cblocks, uint64_t *rblocks);
bool ff_hwe_tile_size(uint64_t job, uint64_t axis, uint64_t index, uint64_t *size);
bool ff_hwe_headers(uint64_t job, uint64_t vps, uint64_t sps, uint64_t pps, uint64_t temporal);
bool ff_hwe_video(uint64_t job, uint64_t internal, uint64_t available, uint64_t nesting,
    uint64_t buffering, uint64_t reorder, uint64_t included);
bool ff_hwe_profile(uint64_t job, uint64_t idc, uint64_t tier, uint64_t progressive,
    uint64_t packed_constraint, uint64_t frame_only, uint64_t intra, uint64_t low_rate);
bool ff_hwe_compatible(uint64_t job, uint64_t idc);
bool ff_hwe_depth(uint64_t job, uint64_t max14, uint64_t max12, uint64_t max10, uint64_t max8);
bool ff_hwe_chroma(uint64_t job, uint64_t max422, uint64_t max420, uint64_t monochrome);
bool ff_hwe_guess(uint64_t job, uint64_t dpb, uint64_t *handle, uint64_t *level);
bool ff_hwe_known_level(uint64_t job, uint64_t handle);
bool ff_hwe_high_tier(uint64_t job);
bool ff_hwe_level(uint64_t job, uint64_t level, uint64_t tier);
bool ff_hwe_timing(uint64_t job, uint64_t present, uint64_t units, uint64_t scale, uint64_t proportional);
bool ff_hwe_share_profile(uint64_t job);
bool ff_hwe_sequence(uint64_t job, uint64_t nesting, uint64_t chroma, uint64_t width, uint64_t height,
    uint64_t crop, uint64_t right, uint64_t bottom, uint64_t depth, uint64_t poc, uint64_t buffer,
    uint64_t reorder);
bool ff_hwe_transforms(uint64_t job, uint64_t coding, uint64_t transform, uint64_t inter, uint64_t intra,
    uint64_t amp);
bool ff_hwe_sample_aspect(uint64_t job, uint64_t present, uint64_t idc, uint64_t width, uint64_t height);
bool ff_hwe_visual(uint64_t job, uint64_t present, uint64_t format, uint64_t full, uint64_t description,
    uint64_t signal, uint64_t primaries, uint64_t transfer, uint64_t matrix);
bool ff_hwe_location(uint64_t job, uint64_t present, uint64_t location);
bool ff_hwe_limits(uint64_t job, uint64_t restricted, uint64_t mv, uint64_t lists, uint64_t horizontal,
    uint64_t vertical);
bool ff_hwe_picture(uint64_t job, uint64_t qp_delta, uint64_t cu_delta, uint64_t across_slices);
bool ff_hwe_tiles(uint64_t job, uint64_t enabled, uint64_t cols, uint64_t rows, uint64_t uniform,
    uint64_t across_tiles);
bool ff_hwe_put_tile(uint64_t job, uint64_t axis, uint64_t index, uint64_t size_minus1);
bool vive_hwe_chroma_format(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_hwe_parameters(uint64_t job, uint64_t *status);
#endif
