/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#ifdef VIVE_VVC_PARTITIONS_LOCAL
#include VIVE_VVC_PARTITIONS_LOCAL
#else
#include "vvc_inter_partitions.h"
#endif

typedef struct FFVvcPart {
    VVCLocalContext *lc;
    VVCRefPic *refs[2], *gpm_ref;
    const MvField *mv;
    const Mv *gpm_mv;
    int16_t *tmp[2];
} FFVvcPart;

static inline FFVvcPart *ff_vvc_part(uint64_t handle)
{
    return (FFVvcPart *)(uintptr_t)handle;
}

bool ff_vive_part_plane(uint64_t handle, uint64_t c, uint64_t *hs, uint64_t *vs, uint64_t *shift, uint64_t *stride)
{
    const VVCFrameContext *fc = ff_vvc_part(handle)->lc->fc;
    *hs = fc->ps.sps->hshift[c];
    *vs = fc->ps.sps->vshift[c];
    *shift = fc->ps.sps->pixel_shift;
    *stride = fc->frame->linesize[c];
    return true;
}

bool ff_vive_part_gpm_source(uint64_t handle, uint64_t index, uint64_t *flag)
{
    *flag = ff_vvc_part(handle)->lc->cu->pu.gpm_mv[index].pred_flag;
    return true;
}

bool ff_vive_part_gpm_ref(uint64_t handle, uint64_t index, uint64_t list, uint64_t *valid, uint64_t *scaled)
{
    FFVvcPart *p = ff_vvc_part(handle);
    const MvField *mv = &p->lc->cu->pu.gpm_mv[index];
    p->gpm_ref = p->lc->sc->rpl[list].refs + mv->ref_idx[list];
    p->gpm_mv = &mv->mv[list];
    *valid = p->gpm_ref->ref != NULL;
    *scaled = p->gpm_ref->is_scaled;
    return true;
}

bool ff_vive_part_gpm_mc(uint64_t handle, uint64_t index, uint64_t c, uint64_t x, uint64_t y, uint64_t w, uint64_t h)
{
    FFVvcPart *p = ff_vvc_part(handle);
    mc(p->lc, p->tmp[index], p->gpm_ref->ref, p->gpm_mv, x, y, w, h, c);
    return true;
}

bool ff_vive_part_gpm_scaled(uint64_t handle, uint64_t index, uint64_t c, uint64_t x, uint64_t y, uint64_t w, uint64_t h)
{
    FFVvcPart *p = ff_vvc_part(handle);
    mc_scaled(p->lc, p->tmp[index], p->gpm_ref, p->gpm_mv, x, y, w, h, c);
    return true;
}

bool ff_vive_part_blend(uint64_t handle, uint64_t c, uint64_t offset, uint64_t stride, uint64_t w, uint64_t h,
                        uint64_t bank, uint64_t first, uint64_t sx, uint64_t sy)
{
    FFVvcPart *p = ff_vvc_part(handle);
    const VVCFrameContext *fc = p->lc->fc;
    fc->vvcdsp.inter.put_gpm(fc->frame->data[c] + (ptrdiff_t)offset, (ptrdiff_t)stride, w, h,
                             p->tmp[0], p->tmp[1], ff_vvc_gpm_weights[bank]+first, (int32_t)sx, (int32_t)sy);
    return true;
}

static void pred_gpm_blk(VVCLocalContext *lc)
{
    const CodingUnit *cu = lc->cu;
    FFVvcPart p;
    p.lc = lc;
    p.tmp[0] = lc->tmp;
    p.tmp[1] = lc->tmp1;
    av_assert0(vive_vvc_partition_gpm((uintptr_t)&p, cu->x0, cu->y0, cu->cb_width, cu->cb_height,
                                     lc->fc->ps.sps->r->sps_chroma_format_idc, cu->pu.gpm_partition_idx, PF_L0));
}
