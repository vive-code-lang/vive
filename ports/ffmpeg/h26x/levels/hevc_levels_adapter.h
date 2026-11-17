/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_h26x_levels.h>

/* The two public structs use different field order. Keep their layout
 * mapping together; the Surface selector owns constraint/compatibility rules. */
#define H265_PROFILE_FLAGS(X) \
    X(max_14bit) X(max_12bit) X(max_10bit) X(max_8bit) X(max_422chroma) \
    X(max_420chroma) X(max_monochrome) X(intra) X(one_picture_only) X(lower_bit_rate)

bool ff_vive_level_profile_id(uint64_t i, uint64_t *id)
{
    *id = h265_profiles[i].profile_idc;
    return true;
}

bool ff_vive_level_profile_flag(uint64_t i, uint64_t j, uint64_t *out)
{
#define H265_OFFSET(name) offsetof(H265ProfileDescriptor, name),
    static const size_t offsets[] = { H265_PROFILE_FLAGS(H265_OFFSET) };
#undef H265_OFFSET
    *out = ((const uint8_t *)&h265_profiles[i])[offsets[j]];
    return true;
}

bool ff_vive_level_profile_limits(uint64_t i, uint64_t *id, uint64_t *throughput,
                                  uint64_t *intra, uint64_t *factor, uint64_t *dpb)
{
    const H265ProfileDescriptor *p = &h265_profiles[i];
    *id = p->profile_idc;
    *throughput = p->high_throughput;
    *intra = p->intra;
    *factor = p->cpb_nal_factor;
    *dpb = p->max_dpb_pic_buf;
    return true;
}

bool ff_vive_level_hevc_row(uint64_t i, uint64_t *fs, uint64_t *segments, uint64_t *rows,
                            uint64_t *cols, uint64_t *main, uint64_t *high)
{
    const H265LevelDescriptor *l = &h265_levels[i];
    *fs = l->max_luma_ps;
    *segments = l->max_slice_segments_per_picture;
    *rows = l->max_tile_rows;
    *cols = l->max_tile_cols;
    *main = l->max_br_main;
    *high = l->max_br_high;
    return true;
}

const H265ProfileDescriptor *ff_h265_get_profile(const H265RawProfileTierLevel *ptl)
{
#define H265_PARAM(name) ptl->general_##name##_constraint_flag,
    const uint8_t flags[] = { H265_PROFILE_FLAGS(H265_PARAM) };
#undef H265_PARAM
    size_t n = FF_ARRAY_ELEMS(h265_profiles);
    uint64_t i;
    if (!vive_h265_profile(ptl->general_profile_compatibility_flag,
                           sizeof(ptl->general_profile_compatibility_flag), flags, sizeof(flags),
                           ptl->general_profile_space, ptl->general_profile_idc, n, &i) || i == n)
        return NULL;
    return &h265_profiles[i];
}
#undef H265_PROFILE_FLAGS

const H265LevelDescriptor *ff_h265_guess_level(const H265RawProfileTierLevel *ptl,
                                               int64_t bitrate, int width, int height,
                                               int slices, int rows, int cols, int buffers)
{
    const H265ProfileDescriptor *profile = ptl ? ff_h265_get_profile(ptl) : NULL;
    uint64_t selected = profile ? (uint64_t)(profile - h265_profiles) : UINT64_MAX;
    uint64_t i;
    size_t n = FF_ARRAY_ELEMS(h265_levels);
    if (!vive_h265_level(selected, ptl ? ptl->general_tier_flag : 0,
                         ptl ? ptl->general_lower_bit_rate_constraint_flag : 1, bitrate,
                         (int64_t)width, (int64_t)height, (int64_t)slices, (int64_t)rows,
                         (int64_t)cols, (int64_t)buffers, n, &i) || i == n)
        return NULL;
    return &h265_levels[i];
}
