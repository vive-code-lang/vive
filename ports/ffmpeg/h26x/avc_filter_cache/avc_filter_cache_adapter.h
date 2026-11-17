/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_AVC_FILTER_CACHE_LOCAL
#include VIVE_AVC_FILTER_CACHE_LOCAL
#else
#include <vive_avc_filter_cache.h>
#endif

typedef struct AVCFilterCache {
    const H264Context *h;
    H264SliceContext *sl;
} AVCFilterCache;

static inline AVCFilterCache *vafc_cache(uint64_t ctx)
{
    return (AVCFilterCache *)(uintptr_t)ctx;
}

bool vafc_kind(uint64_t ctx, uint64_t xy, uint64_t *kind)
{
    *kind = vafc_cache(ctx)->h->cur_pic.mb_type[(int)xy];
    return true;
}

bool vafc_qp(uint64_t ctx, uint64_t xy, uint64_t *qp)
{
    *qp = vafc_cache(ctx)->h->cur_pic.qscale_table[(int)xy];
    return true;
}

bool vafc_cbp(uint64_t ctx, uint64_t xy, uint64_t *cbp)
{
    *cbp = vafc_cache(ctx)->h->cbp_table[(int)xy];
    return true;
}

bool vafc_set_cbp(uint64_t ctx, uint64_t cbp)
{
    vafc_cache(ctx)->sl->cbp = cbp;
    return true;
}

bool vafc_slice_id(uint64_t ctx, uint64_t xy, uint64_t *id)
{
    *id = vafc_cache(ctx)->h->slice_table[(int)xy];
    return true;
}

bool vafc_set_neighbors(uint64_t ctx, uint64_t top, uint64_t left, uint64_t right)
{
    H264SliceContext *sl = vafc_cache(ctx)->sl;
    sl->top_mb_xy = top;
    sl->left_mb_xy[LTOP] = left;
    sl->left_mb_xy[LBOT] = right;
    return true;
}

bool vafc_set_types(uint64_t ctx, uint64_t top, uint64_t left, uint64_t right)
{
    H264SliceContext *sl = vafc_cache(ctx)->sl;
    sl->top_type = top;
    sl->left_type[LTOP] = left;
    sl->left_type[LBOT] = right;
    return true;
}

bool vafc_nnz_row(uint64_t ctx, uint64_t xy, uint64_t row, uint64_t *word)
{
    *word = AV_RL32(&vafc_cache(ctx)->h->non_zero_count[(int)xy][4 * row]);
    return true;
}

bool vafc_block_origin(uint64_t ctx, uint64_t xy, uint64_t *origin)
{
    *origin = vafc_cache(ctx)->h->mb2b_xy[(int)xy];
    return true;
}

bool vafc_motion_word(uint64_t ctx, uint64_t list, uint64_t index, uint64_t *word)
{
    *word = AV_RL32(vafc_cache(ctx)->h->cur_pic.motion_val[list][(int)index]);
    return true;
}

bool vafc_mapped_ref(uint64_t ctx, uint64_t list, uint64_t index, uint64_t slice,
                     uint64_t base, uint64_t *value)
{
    const H264Context *h = vafc_cache(ctx)->h;
    int ref = h->cur_pic.ref_index[list][(int)index];
    *value = (uint8_t)h->ref2frm[slice & (MAX_SLICES - 1)][list][(int)base + ref];
    return true;
}

bool vafc_motion(uint64_t ctx, uint64_t kind, uint64_t top, uint64_t left, uint64_t topkind,
                 uint64_t leftkind, uint64_t xy, uint64_t list)
{
    AVCFilterCache *c = vafc_cache(ctx);
    H264SliceContext *sl = c->sl;
    return vive_avc_cache_inter((uint8_t *)sl->ref_cache[list], sizeof(sl->ref_cache[list]),
                                (uint8_t *)sl->mv_cache[list], sizeof(sl->mv_cache[list]),
                                ctx, list, xy, sl->mb_x, sl->mb_y, c->h->b_stride, sl->slice_num,
                                MB_MBAFF(sl) ? 20 : 2, IS_INTERLACED(MB_TYPE_INTERLACED),
                                kind, top, topkind, left, leftkind);
}

static int ff_vive_fill_filter_caches(const H264Context *h, H264SliceContext *sl, int kind)
{
    AVCFilterCache c = { h, sl };
    uint64_t skip;
    return !vive_avc_fill_cache(sl->non_zero_count_cache, sizeof(sl->non_zero_count_cache),
                        (uintptr_t)&c, sl->mb_xy, sl->mb_y, h->mb_stride, !!MB_FIELD(sl),
                        !!FRAME_MBAFF(h), (uint32_t)kind, sl->qp_thresh, sl->deblocking_filter,
                        sl->slice_num, sl->list_count, !CABAC(h) && h->ps.pps->transform_8x8_mode,
                        &skip) || skip;
}
