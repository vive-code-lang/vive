/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_AVC_SLICE_SETUP_LOCAL
#include VIVE_AVC_SLICE_SETUP_LOCAL
#else
#include <vive_avc_slice_setup.h>
#endif

typedef struct AvcImplicitWeights {
    const H264Context *h;
    H264SliceContext *sl;
} AvcImplicitWeights;

static AvcImplicitWeights *avc_weights(uint64_t job)
{
    return (AvcImplicitWeights *)(uintptr_t)job;
}

bool vvas_reset_weight_flags(uint64_t job)
{
    H264PredWeightTable *wt = &avc_weights(job)->sl->pwt;
    wt->luma_weight_flag[0] = wt->luma_weight_flag[1] = 0;
    wt->chroma_weight_flag[0] = wt->chroma_weight_flag[1] = 0;
    return true;
}

bool vvas_weighted_mode(uint64_t job, uint64_t mode, uint64_t denom)
{
    H264PredWeightTable *wt = &avc_weights(job)->sl->pwt;
    wt->use_weight = wt->use_weight_chroma = mode;
    wt->luma_log2_weight_denom = wt->chroma_log2_weight_denom = denom;
    return true;
}

bool vvas_disable_weights(uint64_t job)
{
    H264PredWeightTable *wt = &avc_weights(job)->sl->pwt;
    wt->use_weight = wt->use_weight_chroma = 0;
    return true;
}

bool vvas_current_position(uint64_t job, uint64_t field, uint64_t *poc)
{
    const H264Picture *p = avc_weights(job)->h->cur_pic_ptr;
    *poc = field == 2 ? p->poc : p->field_poc[field];
    return true;
}

bool vvas_reference_position(uint64_t job, uint64_t list, uint64_t index, uint64_t *poc)
{
    *poc = avc_weights(job)->sl->ref_list[list][index].poc;
    return true;
}

bool vvas_long_reference(uint64_t job, uint64_t list, uint64_t index, uint64_t *value)
{
    *value = avc_weights(job)->sl->ref_list[list][index].parent->long_ref;
    return true;
}

bool vvas_put_weight(uint64_t job, uint64_t ref0, uint64_t ref1, uint64_t field, uint64_t value)
{
    avc_weights(job)->sl->pwt.implicit_weight[ref0][ref1][field] = value;
    return true;
}

static void implicit_weight_table(const H264Context *h, H264SliceContext *sl, int field)
{
    AvcImplicitWeights wt = { h, sl };
    av_assert0(vive_avc_slice_implicit((uintptr_t)&wt, field, h->picture_structure, FRAME_MBAFF(h),
                                       sl->ref_count[0], sl->ref_count[1]));
}

static void init_scan_tables(H264Context *h)
{
#define AVC_SCAN(name, field, cavlc) \
    av_assert0(vive_avc_slice_scan(h->name, sizeof(h->name), h->name ## _q0, sizeof(h->name ## _q0), \
                                  field, cavlc, h->ps.sps->transform_bypass))
    AVC_SCAN(zigzag_scan, 0, 0);
    AVC_SCAN(field_scan, 1, 0);
    AVC_SCAN(zigzag_scan8x8, 0, 0);
    AVC_SCAN(field_scan8x8, 1, 0);
    AVC_SCAN(zigzag_scan8x8_cavlc, 0, 1);
    AVC_SCAN(field_scan8x8_cavlc, 1, 1);
#undef AVC_SCAN
}
