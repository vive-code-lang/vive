/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_hevc_mvs.h>

typedef struct ViveHEVCMotion {
    HEVCLocalContext *lc;
    const HEVCContext *s;
    const HEVCSPS *sps;
    const HEVCPPS *pps;
} ViveHEVCMotion;

static inline ViveHEVCMotion *hevc_motion(uint64_t job)
{
    return (ViveHEVCMotion *)(uintptr_t)job;
}

static inline uint32_t hevc_pack_mv(Mv v)
{
    return (uint16_t)v.x | (uint32_t)(uint16_t)v.y << 16;
}

static inline Mv hevc_unpack_mv(uint32_t v)
{
    return (Mv){ (int16_t)v, (int16_t)(v >> 16) };
}

static unsigned hevc_ctb_flags(const HEVCLocalContext *lc)
{
    return lc->ctb_left_flag | lc->ctb_up_flag << 1 | lc->ctb_up_left_flag << 2
           | lc->ctb_up_right_flag << 3;
}

static void hevc_store_neighbours(NeighbourAvailable *na, unsigned mask)
{
    na->cand_left = mask & 1;
    na->cand_up = mask >> 1 & 1;
    na->cand_up_right_sap = mask >> 2 & 1;
    na->cand_bottom_left = mask >> 3 & 1;
    na->cand_up_left = mask >> 4 & 1;
    na->cand_up_right = mask >> 5 & 1;
}

bool ff_vive_hevc_mvs_ref(uint64_t job, uint64_t list, uint64_t idx, uint64_t *poc,
                          uint64_t *longterm)
{
    const RefPicList *r = &hevc_motion(job)->s->cur_frame->refPicList[list];
    *poc = (int64_t)r->list[idx];
    *longterm = r->isLongTerm[idx];
    return true;
}

bool ff_vive_hevc_mvs_slice(uint64_t job, uint64_t *poc, uint64_t *is_b, uint64_t *temporal,
                            uint64_t *limit, uint64_t *n0, uint64_t *n1)
{
    const HEVCContext *s = hevc_motion(job)->s;
    *poc = (int64_t)s->poc;
    *is_b = s->sh.slice_type == HEVC_SLICE_B;
    *temporal = s->sh.slice_temporal_mvp_enabled_flag;
    *limit = s->sh.max_num_merge_cand;
    *n0 = s->sh.nb_refs[0];
    *n1 = s->sh.nb_refs[1];
    return true;
}

bool ff_vive_hevc_mvs_pu_geometry(uint64_t job, uint64_t *width, uint64_t *height,
                                  uint64_t *pu_shift, uint64_t *ctb_shift)
{
    const HEVCSPS *sps = hevc_motion(job)->sps;
    *width = sps->width;
    *height = sps->height;
    *pu_shift = sps->log2_min_pu_size;
    *ctb_shift = sps->log2_ctb_size;
    return true;
}

bool ff_vive_hevc_mvs_layout(uint64_t job, uint64_t *stride, uint64_t *tb_shift, uint64_t *mask)
{
    const HEVCSPS *sps = hevc_motion(job)->sps;
    *stride = sps->min_pu_width;
    *tb_shift = sps->log2_min_tb_size;
    *mask = sps->tb_mask;
    return true;
}

bool ff_vive_hevc_mvs_merge_inputs(uint64_t job, uint64_t *shift, uint64_t *x,
                                  uint64_t *y, uint64_t *part)
{
    const ViveHEVCMotion *m = hevc_motion(job);
    *shift = m->pps->log2_parallel_merge_level;
    *x = m->lc->cu.x;
    *y = m->lc->cu.y;
    *part = m->lc->cu.part_mode;
    return true;
}

bool ff_vive_hevc_mvs_tile(uint64_t job, uint64_t *x, uint64_t *y, uint64_t *flags)
{
    const HEVCLocalContext *lc = hevc_motion(job)->lc;
    *x = lc->end_of_tiles_x;
    *y = lc->end_of_tiles_y;
    *flags = hevc_ctb_flags(lc);
    return true;
}

bool ff_vive_hevc_mvs_scan_order(uint64_t job, uint64_t offset, uint64_t *order)
{
    *order = hevc_motion(job)->pps->min_tb_addr_zs[offset];
    return true;
}

bool ff_vive_hevc_mvs_field(uint64_t job, uint64_t cell, uint64_t *v0, uint64_t *v1, uint64_t *meta)
{
    const MvField *f = &hevc_motion(job)->s->cur_frame->tab_mvf[cell];
    *v0 = hevc_pack_mv(f->mv[0]);
    *v1 = hevc_pack_mv(f->mv[1]);
    *meta = (uint8_t)f->ref_idx[0] | (uint8_t)f->ref_idx[1] << 8 | (uint8_t)f->pred_flag << 16;
    return true;
}

bool ff_vive_hevc_mvs_neighbours(uint64_t job, uint64_t *mask)
{
    const NeighbourAvailable *na = &hevc_motion(job)->lc->na;
    *mask = na->cand_left | na->cand_up << 1 | na->cand_up_right_sap << 2 |
            na->cand_bottom_left << 3 | na->cand_up_left << 4 | na->cand_up_right << 5;
    return true;
}

bool ff_vive_hevc_mvs_store_na(uint64_t job, uint64_t mask)
{
    hevc_store_neighbours(&hevc_motion(job)->lc->na, mask);
    return true;
}

#include <temporal_ffmpeg.h>

void ff_hevc_set_neighbour_available(HEVCLocalContext *lc, int x, int y, int width,
                                     int height, int shift)
{
    uint64_t mask;
    vive_hevc_motion_neighbours(x, y, width, height, shift, lc->end_of_tiles_x,
                                lc->end_of_tiles_y, hevc_ctb_flags(lc), &mask);
    hevc_store_neighbours(&lc->na, mask);
}

void ff_hevc_luma_mv_merge_mode(HEVCLocalContext *lc, const HEVCPPS *pps, int x, int y,
                                int width, int height, int log_cb, int part, int target, MvField *mv)
{
    ViveHEVCMotion job = { .lc = lc, .s = lc->parent, .sps = pps->sps, .pps = pps };
    uint8_t scratch[2 * MRG_MAX_NUM_CANDS * 12];
    uint64_t a, b, meta;
    vive_hevc_merge(scratch, sizeof(scratch), (uintptr_t)&job, x, y, width, height, log_cb, part, target, &a, &b, &meta);
    mv->mv[0] = hevc_unpack_mv(a);
    mv->mv[1] = hevc_unpack_mv(b);
    mv->ref_idx[0] = (int8_t)meta;
    mv->ref_idx[1] = (int8_t)(meta >> 8);
    mv->pred_flag = meta >> 16;
}

void ff_hevc_luma_mv_mvp_mode(HEVCLocalContext *lc, const HEVCPPS *pps, int x, int y,
                              int width, int height, int log_cb, int part, int merge_idx,
                              MvField *mv, int target, int list)
{
    ViveHEVCMotion job = { .lc = lc, .s = lc->parent, .sps = pps->sps, .pps = pps };
    uint8_t scratch[MRG_MAX_NUM_CANDS * 12];
    uint64_t vector;
    vive_hevc_predict_vector(scratch, sizeof(scratch), (uintptr_t)&job, x, y, width, height, list, mv->ref_idx[list], target, &vector);
    mv->mv[list] = hevc_unpack_mv(vector);
}
