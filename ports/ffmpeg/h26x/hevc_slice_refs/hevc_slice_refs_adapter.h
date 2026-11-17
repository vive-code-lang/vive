/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_hevc_slice_refs.h>
#include <h26x_bit_context.h>
typedef struct ViveHEVCWeights { SliceHeader *sh; void *logctx; } ViveHEVCWeights;
typedef struct ViveHEVCLongRefs { const HEVCSPS *sps; LongTermRPS *refs; } ViveHEVCLongRefs;

#define FIELD(name, ...) bool name(__VA_ARGS__); bool name(__VA_ARGS__)
FIELD(ff_vive_hwr_denom, uint64_t job, uint64_t plane, uint64_t value)
{
    SliceHeader *sh = ((ViveHEVCWeights *)(uintptr_t)job)->sh;
    if (plane) sh->chroma_log2_weight_denom = value;
    else sh->luma_log2_weight_denom = value;
    return true;
}
FIELD(ff_vive_hwr_bad_denom, uint64_t job, uint64_t plane, uint64_t value)
{
    void *ctx = ((ViveHEVCWeights *)(uintptr_t)job)->logctx;
    if (plane) av_log(ctx, AV_LOG_ERROR, "chroma_log2_weight_denom %"PRId64" is invalid\n", (int64_t)value);
    else av_log(ctx, AV_LOG_ERROR, "luma_log2_weight_denom %d is invalid\n", (int)value);
    return true;
}
FIELD(ff_vive_hwr_luma, uint64_t job, uint64_t list, uint64_t i, uint64_t weight, uint64_t offset)
{
    SliceHeader *sh = ((ViveHEVCWeights *)(uintptr_t)job)->sh;
    (list ? sh->luma_weight_l1 : sh->luma_weight_l0)[i] = weight;
    (list ? sh->luma_offset_l1 : sh->luma_offset_l0)[i] = offset;
    return true;
}
FIELD(ff_vive_hwr_chroma, uint64_t job, uint64_t list, uint64_t i, uint64_t plane, uint64_t weight, uint64_t offset)
{
    SliceHeader *sh = ((ViveHEVCWeights *)(uintptr_t)job)->sh;
    (list ? sh->chroma_weight_l1 : sh->chroma_weight_l0)[i][plane] = weight;
    (list ? sh->chroma_offset_l1 : sh->chroma_offset_l0)[i][plane] = offset;
    return true;
}
FIELD(ff_vive_hlt_table, uint64_t job, uint64_t i, uint64_t *value)
{
    *value = ((ViveHEVCLongRefs *)(uintptr_t)job)->sps->lt_ref_pic_poc_lsb_sps[i];
    return true;
}
FIELD(ff_vive_hlt_count, uint64_t job, uint64_t n)
{
    ((ViveHEVCLongRefs *)(uintptr_t)job)->refs->nb_refs = n;
    return true;
}
FIELD(ff_vive_hlt_base, uint64_t job, uint64_t i, uint64_t low, uint64_t used)
{
    LongTermRPS *r = ((ViveHEVCLongRefs *)(uintptr_t)job)->refs;
    r->poc[i] = low;
    r->used[i] = used;
    return true;
}
FIELD(ff_vive_hlt_msb, uint64_t job, uint64_t i, uint64_t value)
{
    ((ViveHEVCLongRefs *)(uintptr_t)job)->refs->poc_msb_present[i] = value;
    return true;
}
FIELD(ff_vive_hlt_poc, uint64_t job, uint64_t i, uint64_t value)
{
    ((ViveHEVCLongRefs *)(uintptr_t)job)->refs->poc[i] = value;
    return true;
}
#undef FIELD

static int ff_vive_pred_weights(SliceHeader *sh, void *logctx, const HEVCSPS *sps, GetBitContext *gb)
{
    ViveHEVCWeights job = { sh, logctx };
    FFViveH26xBits bits = ff_vive_h26x_bits(gb);
    uint64_t ok, next;
    if (!vive_hevc_slice_weights(bits.data, bits.bytes, bits.pos, bits.limit, (uintptr_t)&job,
                                 sps->chroma_format_idc, sh->nb_refs[L0], sh->nb_refs[L1],
                                 sh->slice_type == HEVC_SLICE_B, sh->chroma_log2_weight_denom, &ok, &next))
        return AVERROR_INVALIDDATA;
    ff_vive_h26x_at(gb, next);
    return ok ? 0 : AVERROR_INVALIDDATA;
}

static int ff_vive_long_refs(const HEVCSPS *sps, LongTermRPS *refs, GetBitContext *gb, int current, int lsb)
{
    ViveHEVCLongRefs job = { sps, refs };
    FFViveH26xBits bits = ff_vive_h26x_bits(gb);
    uint64_t ok, next;
    if (!vive_hevc_slice_long_term(bits.data, bits.bytes, bits.pos, bits.limit, (uintptr_t)&job,
                                   sps->long_term_ref_pics_present, sps->num_long_term_ref_pics_sps,
                                   sps->used_by_curr_pic_lt, sps->log2_max_poc_lsb, (int64_t)current,
                                   (int64_t)lsb, &ok, &next))
        return AVERROR_INVALIDDATA;
    ff_vive_h26x_at(gb, next);
    return ok ? 0 : AVERROR_INVALIDDATA;
}
