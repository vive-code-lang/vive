/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_DOVI_ENCODER_EXTENSIONS_ADAPTER_H
#define VIVE_DOVI_ENCODER_EXTENSIONS_ADAPTER_H
#include <vive_dovi_encoder.h>

#define DV_EEXT(name, ...) bool ff_vive_dveext_##name(__VA_ARGS__); bool ff_vive_dveext_##name(__VA_ARGS__)

static inline const AVDOVIDmData *dveext_dm(uint64_t block)
{
    return (const AVDOVIDmData *)(uintptr_t)block;
}

DV_EEXT(level, uint64_t block, uint64_t *level)
{
    *level = dveext_dm(block)->level;
    return true;
}

DV_EEXT(luminance, uint64_t block, uint64_t *low, uint64_t *high, uint64_t *avg)
{
    const AVDOVIDmData *dm = dveext_dm(block);
    if (dm->level == 1) {
        *low = dm->l1.min_pq;
        *high = dm->l1.max_pq;
        *avg = dm->l1.avg_pq;
    } else {
        *low = dm->l3.min_pq_offset;
        *high = dm->l3.max_pq_offset;
        *avg = dm->l3.avg_pq_offset;
    }
    return true;
}

DV_EEXT(trim, uint64_t block, uint64_t *target, uint64_t *slope, uint64_t *offset, uint64_t *power, uint64_t *chroma, uint64_t *saturation, uint64_t *weight)
{
    const AVDOVIDmData *dm = dveext_dm(block);
    if (dm->level == 2) {
        *target = dm->l2.target_max_pq;
        *slope = dm->l2.trim_slope;
        *offset = dm->l2.trim_offset;
        *power = dm->l2.trim_power;
        *chroma = dm->l2.trim_chroma_weight;
        *saturation = dm->l2.trim_saturation_gain;
        *weight = dm->l2.ms_weight;
    } else {
        *target = dm->l8.target_display_index;
        *slope = dm->l8.trim_slope;
        *offset = dm->l8.trim_offset;
        *power = dm->l8.trim_power;
        *chroma = dm->l8.trim_chroma_weight;
        *saturation = dm->l8.trim_saturation_gain;
        *weight = dm->l8.ms_weight;
    }
    return true;
}

DV_EEXT(tail, uint64_t block, uint64_t *contrast, uint64_t *clip)
{
    const AVDOVIDmLevel8 *dm = &dveext_dm(block)->l8;
    *contrast = dm->target_mid_contrast;
    *clip = dm->clip_trim;
    return true;
}

DV_EEXT(anchor, uint64_t block, uint64_t *pq, uint64_t *power)
{
    const AVDOVIDmLevel4 *dm = &dveext_dm(block)->l4;
    *pq = dm->anchor_pq;
    *power = dm->anchor_power;
    return true;
}

DV_EEXT(offsets, uint64_t block, uint64_t *left, uint64_t *right, uint64_t *top, uint64_t *bottom)
{
    const AVDOVIDmLevel5 *dm = &dveext_dm(block)->l5;
    *left = dm->left_offset;
    *right = dm->right_offset;
    *top = dm->top_offset;
    *bottom = dm->bottom_offset;
    return true;
}

DV_EEXT(hdr10, uint64_t block, uint64_t *high, uint64_t *low, uint64_t *cll, uint64_t *fall)
{
    const AVDOVIDmLevel6 *dm = &dveext_dm(block)->l6;
    *high = dm->max_luminance;
    *low = dm->min_luminance;
    *cll = dm->max_cll;
    *fall = dm->max_fall;
    return true;
}

DV_EEXT(mode, uint64_t block, uint64_t *mode, uint64_t *revision)
{
    const AVDOVIDmData *dm = dveext_dm(block);
    if (dm->level == 254) {
        *mode = dm->l254.dm_mode;
        *revision = dm->l254.dm_version_index;
    } else {
        *mode = dm->l255.dm_run_mode;
        *revision = dm->l255.dm_run_version;
    }
    return true;
}

DV_EEXT(display, uint64_t block, uint64_t *index, uint64_t *high, uint64_t *low, uint64_t *primary)
{
    const AVDOVIDmData *dm = dveext_dm(block);
    if (dm->level == 9) {
        *index = dm->l9.source_primary_index;
        *high = 0;
        *low = 0;
        *primary = 0;
    } else {
        *index = dm->l10.target_display_index;
        *high = dm->l10.target_max_pq;
        *low = dm->l10.target_min_pq;
        *primary = dm->l10.target_primary_index;
    }
    return true;
}

DV_EEXT(content, uint64_t block, uint64_t *kind, uint64_t *white, uint64_t *reference)
{
    const AVDOVIDmLevel11 *dm = &dveext_dm(block)->l11;
    *kind = dm->content_type;
    *white = dm->whitepoint;
    *reference = dm->reference_mode_flag;
    return true;
}

DV_EEXT(vector, uint64_t block, uint64_t field, uint64_t index, uint64_t *entry)
{
    const AVDOVIDmData *dm = dveext_dm(block);
    const uint8_t *vector = field == 0 ? dm->l8.saturation_vector_field :
                            field == 1 ? dm->l8.hue_vector_field : dm->l255.dm_debug;
    *entry = vector[index];
    return true;
}

static inline const AVCIExy *dveext_primary(const AVDOVIDmData *dm, uint64_t which)
{
    const AVColorPrimariesDesc *p = dm->level == 9 ? &dm->l9.source_display_primaries :
                                                    &dm->l10.target_display_primaries;
    const AVCIExy *points[] = { &p->prim.r, &p->prim.g, &p->prim.b, &p->wp };
    return points[which];
}

DV_EEXT(numerators, uint64_t block, uint64_t which, uint64_t *x, uint64_t *y)
{
    const AVCIExy *xy = dveext_primary(dveext_dm(block), which);
    *x = xy->x.num;
    *y = xy->y.num;
    return true;
}

DV_EEXT(scaled, uint64_t block, uint64_t which, uint64_t denominator, uint64_t *x, uint64_t *y)
{
    const AVCIExy *xy = dveext_primary(dveext_dm(block), which);
    *x = dve_q2den(xy->x, denominator);
    *y = dve_q2den(xy->y, denominator);
    return true;
}

#undef DV_EEXT
#endif
