/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_DOVI_MAPPING_ADAPTER_H
#define VIVE_DOVI_MAPPING_ADAPTER_H
#include <stdbool.h>
#include <stdint.h>
#include "libavutil/intfloat.h"

#define DVM_HOST(name, ...) \
    bool ff_vive_dvmap_##name(__VA_ARGS__); \
    bool ff_vive_dvmap_##name(__VA_ARGS__)
#define DVM_CTX ((DOVIContext *)(uintptr_t)ctx)
#define DVM_MAPPING ((AVDOVIDataMapping *)(uintptr_t)mapping)
#define DVM_GB ((GetBitContext *)(uintptr_t)gb)

DVM_HOST(read, uint64_t gb, uint64_t width, uint64_t *value)
{
    *value = get_bits_long(DVM_GB, width);
    return true;
}
DVM_HOST(ue31, uint64_t gb, uint64_t *value)
{
    *value = get_ue_golomb_31(DVM_GB);
    return true;
}
DVM_HOST(ue, uint64_t gb, uint64_t *value)
{
    *value = get_ue_golomb_long(DVM_GB);
    return true;
}
DVM_HOST(se, uint64_t gb, uint64_t *value)
{
    *value = get_se_golomb_long(DVM_GB);
    return true;
}
DVM_HOST(float_integer, uint64_t bits, uint64_t signed_result, uint64_t *value)
{
    const float scaled = av_int2float(bits);
    *value = signed_result ? (uint64_t)(int64_t)scaled : (uint64_t)scaled;
    return true;
}
DVM_HOST(format, uint64_t ctx, uint64_t *floating, uint64_t *shift, uint64_t *bl, uint64_t *el)
{
    const AVDOVIRpuDataHeader *hdr = &DVM_CTX->header;
    *floating = hdr->coef_data_type;
    *shift = hdr->coef_log2_denom;
    *bl = hdr->bl_bit_depth;
    *el = hdr->el_bit_depth;
    return true;
}
DVM_HOST(at, uint64_t ctx, uint64_t id, uint64_t *mapping)
{
    *mapping = (uintptr_t)DVM_CTX->vdr[id];
    return true;
}
DVM_HOST(alloc, uint64_t ctx, uint64_t id, uint64_t *mapping)
{
    DVM_CTX->vdr[id] = av_refstruct_allocz(sizeof(*DVM_CTX->vdr[id]));
    *mapping = (uintptr_t)DVM_CTX->vdr[id];
    return true;
}
DVM_HOST(select, uint64_t ctx, uint64_t mapping)
{
    DVM_CTX->mapping = DVM_MAPPING;
    return true;
}
DVM_HOST(label, uint64_t mapping, uint64_t id, uint64_t space, uint64_t chroma)
{
    DVM_MAPPING->vdr_rpu_id = id;
    DVM_MAPPING->mapping_color_space = space;
    DVM_MAPPING->mapping_chroma_format_idc = chroma;
    return true;
}
DVM_HOST(pieces, uint64_t mapping, uint64_t c, uint64_t *n)
{
    *n = DVM_MAPPING->curves[c].num_pivots - 1;
    return true;
}
DVM_HOST(pivot_count, uint64_t mapping, uint64_t c, uint64_t n)
{
    DVM_MAPPING->curves[c].num_pivots = n;
    return true;
}
DVM_HOST(pivot, uint64_t mapping, uint64_t c, uint64_t i, uint64_t value)
{
    DVM_MAPPING->curves[c].pivots[i] = value;
    return true;
}
DVM_HOST(nlq_method, uint64_t mapping, uint64_t method)
{
    DVM_MAPPING->nlq_method_idc = (int)method;
    return true;
}
DVM_HOST(nlq_pivot, uint64_t mapping, uint64_t i, uint64_t value)
{
    DVM_MAPPING->nlq_pivots[i] = value;
    return true;
}
DVM_HOST(partitions, uint64_t mapping, uint64_t x, uint64_t y)
{
    DVM_MAPPING->num_x_partitions = x;
    DVM_MAPPING->num_y_partitions = y;
    return true;
}
DVM_HOST(method, uint64_t mapping, uint64_t c, uint64_t i, uint64_t method)
{
    DVM_MAPPING->curves[c].mapping_idc[i] = method;
    return true;
}
DVM_HOST(poly_order, uint64_t mapping, uint64_t c, uint64_t i, uint64_t order)
{
    DVM_MAPPING->curves[c].poly_order[i] = order;
    return true;
}
DVM_HOST(poly_coef, uint64_t mapping, uint64_t c, uint64_t i, uint64_t k, uint64_t value)
{
    DVM_MAPPING->curves[c].poly_coef[i][k] = value;
    return true;
}
DVM_HOST(mmr_order, uint64_t mapping, uint64_t c, uint64_t i, uint64_t order)
{
    DVM_MAPPING->curves[c].mmr_order[i] = order;
    return true;
}
DVM_HOST(mmr_constant, uint64_t mapping, uint64_t c, uint64_t i, uint64_t value)
{
    DVM_MAPPING->curves[c].mmr_constant[i] = value;
    return true;
}
DVM_HOST(mmr_coef, uint64_t mapping, uint64_t c, uint64_t i, uint64_t j, uint64_t k, uint64_t value)
{
    DVM_MAPPING->curves[c].mmr_coef[i][j][k] = value;
    return true;
}
DVM_HOST(nlq, uint64_t mapping, uint64_t c, uint64_t offset, uint64_t maximum,
              uint64_t slope, uint64_t threshold)
{
    AVDOVINLQParams *nlq = &DVM_MAPPING->nlq[c];
    nlq->nlq_offset = offset;
    nlq->vdr_in_max = maximum;
    nlq->linear_deadzone_slope = slope;
    nlq->linear_deadzone_threshold = threshold;
    return true;
}

static bool ff_vive_dvmap_refuse(DOVIContext *ctx, uint64_t *status, int error)
{
    ff_dovi_ctx_unref(ctx);
    *status = (uint32_t)error;
    return true;
}
#define DVM_RANGE(name, field, maximum) \
    DVM_HOST(name, uint64_t ctx, uint64_t value, uint64_t *status) \
    { \
        av_log(DVM_CTX->logctx, AV_LOG_ERROR, \
               "RPU validation failed: 0 <= " #field " = %d <= " #maximum "\n", (int)value); \
        return ff_vive_dvmap_refuse(DVM_CTX, status, AVERROR_INVALIDDATA); \
    }
DVM_RANGE(bad_prev_id, prev_vdr_rpu_id, DOVI_MAX_DM_ID)
DVM_RANGE(bad_id, vdr_rpu_id, DOVI_MAX_DM_ID)
DVM_RANGE(bad_pivots, num_pivots_minus_2, AV_DOVI_MAX_PIECES - 1)
DVM_RANGE(bad_nlq, mapping->nlq_method_idc, AV_DOVI_NLQ_LINEAR_DZ)
DVM_RANGE(bad_method, mapping_idc, 1)
DVM_RANGE(bad_poly, poly_order_minus1, 1)
DVM_RANGE(bad_mmr, mmr_order_minus1, 2)
DVM_HOST(missing_id, uint64_t ctx, uint64_t id, uint64_t *status)
{
    av_log(DVM_CTX->logctx, AV_LOG_ERROR, "Unknown previous RPU ID: %u\n", (unsigned)id);
    return ff_vive_dvmap_refuse(DVM_CTX, status, AVERROR_INVALIDDATA);
}
DVM_HOST(no_memory, uint64_t ctx, uint64_t *status)
{
    return ff_vive_dvmap_refuse(DVM_CTX, status, AVERROR(ENOMEM));
}
DVM_HOST(linear_unsupported, uint64_t ctx, uint64_t *status)
{
    avpriv_request_sample(DVM_CTX->logctx, "Dolby Vision linear interpolation");
    return ff_vive_dvmap_refuse(DVM_CTX, status, AVERROR_PATCHWELCOME);
}

#undef DVM_RANGE
#undef DVM_GB
#undef DVM_MAPPING
#undef DVM_CTX
#undef DVM_HOST
#endif
