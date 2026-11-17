/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_DOVI_ENCODER_COLOR_ADAPTER_H
#define VIVE_DOVI_ENCODER_COLOR_ADAPTER_H

static inline const AVDOVIColorMetadata *dve_color(uint64_t color)
{
    return (const AVDOVIColorMetadata *)(uintptr_t)color;
}

#define DVE_COLOR(name, ...) bool ff_vive_dvecol_##name(__VA_ARGS__); bool ff_vive_dvecol_##name(__VA_ARGS__)

DVE_COLOR(ids, uint64_t color, uint64_t *id, uint64_t *refresh)
{
    const AVDOVIColorMetadata *dm = dve_color(color);
    *id = dm->dm_metadata_id;
    *refresh = dm->scene_refresh_flag;
    return true;
}

DVE_COLOR(rational, uint64_t color, uint64_t group, uint64_t i, uint64_t *num, uint64_t *den)
{
    const AVDOVIColorMetadata *dm = dve_color(color);
    const AVRational *const matrices[] = {dm->ycc_to_rgb_matrix, dm->ycc_to_rgb_offset,
                                         dm->rgb_to_lms_matrix};
    const AVRational q = matrices[group][i];
    *num = (uint64_t)(int64_t)q.num;
    *den = (uint64_t)(int64_t)q.den;
    return true;
}

DVE_COLOR(eotf, uint64_t color, uint64_t *eotf, uint64_t *p0, uint64_t *p1, uint64_t *p2)
{
    const AVDOVIColorMetadata *dm = dve_color(color);
    *eotf = dm->signal_eotf;
    *p0 = dm->signal_eotf_param0;
    *p1 = dm->signal_eotf_param1;
    *p2 = dm->signal_eotf_param2;
    return true;
}

DVE_COLOR(signal, uint64_t color, uint64_t *depth, uint64_t *space, uint64_t *chroma,
          uint64_t *full, uint64_t *low, uint64_t *high, uint64_t *diagonal)
{
    const AVDOVIColorMetadata *dm = dve_color(color);
    *depth = dm->signal_bit_depth;
    *space = dm->signal_color_space;
    *chroma = dm->signal_chroma_format;
    *full = dm->signal_full_range_flag;
    *low = dm->source_min_pq;
    *high = dm->source_max_pq;
    *diagonal = dm->source_diagonal;
    return true;
}
#undef DVE_COLOR
#endif
