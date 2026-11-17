/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_DOVI_ENCODER_MAPPING_H
#define VIVE_DOVI_ENCODER_MAPPING_H
#include <stdbool.h>
#include <stdint.h>

#define DVE_MAP_HOST(name, ...) \
    bool ff_vive_dvemap_##name(__VA_ARGS__); \
    bool ff_vive_dvemap_##name(__VA_ARGS__)
#define DVE_MAPPING ((const AVDOVIDataMapping *)(uintptr_t)mapping)
#define DVE_CURVE ((const AVDOVIReshapingCurve *)(uintptr_t)curve)

DVE_MAP_HOST(layout, uint64_t header, uint64_t *kind, uint64_t *shift,
             uint64_t *base, uint64_t *enhancement)
{
    const AVDOVIRpuDataHeader *h = (const AVDOVIRpuDataHeader *)(uintptr_t)header;
    *kind = h->coef_data_type;
    *shift = h->coef_log2_denom;
    *base = h->bl_bit_depth;
    *enhancement = h->el_bit_depth;
    return true;
}
DVE_MAP_HOST(shape, uint64_t mapping, uint64_t *space, uint64_t *chroma,
             uint64_t *nlq, uint64_t *x, uint64_t *y)
{
    *space = DVE_MAPPING->mapping_color_space;
    *chroma = DVE_MAPPING->mapping_chroma_format_idc;
    *nlq = (int64_t)DVE_MAPPING->nlq_method_idc;
    *x = DVE_MAPPING->num_x_partitions;
    *y = DVE_MAPPING->num_y_partitions;
    return true;
}
DVE_MAP_HOST(curve, uint64_t mapping, uint64_t c, uint64_t *curve, uint64_t *count)
{
    const AVDOVIReshapingCurve *value = &DVE_MAPPING->curves[c];
    *curve = (uintptr_t)value;
    *count = value->num_pivots;
    return true;
}
DVE_MAP_HOST(pivot, uint64_t curve, uint64_t i, uint64_t *value)
{
    *value = DVE_CURVE->pivots[i];
    return true;
}
DVE_MAP_HOST(method, uint64_t curve, uint64_t i, uint64_t *method)
{
    *method = DVE_CURVE->mapping_idc[i];
    return true;
}
DVE_MAP_HOST(poly_order, uint64_t curve, uint64_t i, uint64_t *order)
{
    *order = DVE_CURVE->poly_order[i];
    return true;
}
DVE_MAP_HOST(poly_value, uint64_t curve, uint64_t i, uint64_t k, uint64_t *value)
{
    *value = DVE_CURVE->poly_coef[i][k];
    return true;
}
DVE_MAP_HOST(mmr, uint64_t curve, uint64_t i, uint64_t *order, uint64_t *constant)
{
    *order = DVE_CURVE->mmr_order[i];
    *constant = DVE_CURVE->mmr_constant[i];
    return true;
}
DVE_MAP_HOST(mmr_value, uint64_t curve, uint64_t i, uint64_t j, uint64_t k, uint64_t *value)
{
    *value = DVE_CURVE->mmr_coef[i][j][k];
    return true;
}
DVE_MAP_HOST(nlq_pivots, uint64_t mapping, uint64_t *first, uint64_t *second)
{
    *first = DVE_MAPPING->nlq_pivots[0];
    *second = DVE_MAPPING->nlq_pivots[1];
    return true;
}
DVE_MAP_HOST(nlq, uint64_t mapping, uint64_t c, uint64_t *offset,
             uint64_t *maximum, uint64_t *slope, uint64_t *threshold)
{
    const AVDOVINLQParams *nlq = &DVE_MAPPING->nlq[c];
    *offset = nlq->nlq_offset;
    *maximum = nlq->vdr_in_max;
    *slope = nlq->linear_deadzone_slope;
    *threshold = nlq->linear_deadzone_threshold;
    return true;
}

#undef DVE_CURVE
#undef DVE_MAPPING
#undef DVE_MAP_HOST
#endif
