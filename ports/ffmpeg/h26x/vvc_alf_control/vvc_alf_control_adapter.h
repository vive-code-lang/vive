/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_VVC_ALF_CONTROL_LOCAL
#include VIVE_VVC_ALF_CONTROL_LOCAL
#else
#include "vive_vvc_alf_control.h"
#endif
#include "vvc_alf_control/pixel_plane.h"

enum { VVC_ALF_CLASS_BLOCKS = MAX_CTU_SIZE * MAX_CTU_SIZE / (ALF_BLOCK_SIZE * ALF_BLOCK_SIZE) };
typedef struct VVCAlfWorkspace {
    int classes[VVC_ALF_CLASS_BLOCKS], transpose[VVC_ALF_CLASS_BLOCKS];
} VVCAlfWorkspace;

typedef struct VVCAlfJob {
    VVCLocalContext *lc;
    VVCAlfWorkspace *workspace;
    const ALFParams *alf;
    const int16_t *coeff_set;
    const VVCALF *cross_bank;
    const uint8_t *clip_set, *map;
    uint8_t *pixels, *scratch;
    ptrdiff_t stride, pitch, offset;
    int unit, radius, pw, ph;
} VVCAlfJob;

static inline VVCAlfJob *valf_job(uint64_t handle)
{
    return (VVCAlfJob *)(uintptr_t)handle;
}

bool ff_vive_valf_picture(uint64_t handle, uint64_t *w, uint64_t *h, uint64_t *cols, uint64_t *rows,
                         uint64_t *log, uint64_t *size, uint64_t *chroma)
{
    const VVCFrameContext *fc = valf_job(handle)->lc->fc;
    const VVCPPS *p = fc->ps.pps;
    const VVCSPS *s = fc->ps.sps;
    *w = p->width; *h = p->height; *cols = p->ctb_width; *rows = p->ctb_height;
    *log = s->ctb_log2_size_y; *size = s->ctb_size_y; *chroma = s->r->sps_chroma_format_idc;
    return true;
}

bool ff_vive_valf_shifts(uint64_t handle, uint64_t c, uint64_t *hs, uint64_t *vs)
{
    const VVCSPS *s = valf_job(handle)->lc->fc->ps.sps;
    *hs = s->hshift[c]; *vs = s->vshift[c];
    return true;
}

bool ff_vive_valf_restrictions(uint64_t handle, uint64_t *tiles, uint64_t *slices,
                              uint64_t *subs, uint64_t *virtuals, uint64_t *flags)
{
    const VVCLocalContext *lc = valf_job(handle)->lc;
    const H266RawSPS *s = lc->fc->ps.sps->r;
    const H266RawPPS *p = lc->fc->ps.pps->r;
    *tiles = p->pps_loop_filter_across_tiles_enabled_flag;
    *slices = p->pps_loop_filter_across_slices_enabled_flag;
    *subs = s->sps_loop_filter_across_subpic_enabled_flag[lc->sc->sh.r->curr_subpic_idx];
    *virtuals = s->sps_virtual_boundaries_enabled_flag;
    *flags = lc->boundary_flags;
    return true;
}

bool ff_vive_valf_subpic(uint64_t handle, uint64_t *x, uint64_t *y, uint64_t *wm, uint64_t *hm)
{
    const VVCLocalContext *lc = valf_job(handle)->lc;
    const H266RawSPS *s = lc->fc->ps.sps->r;
    const int i = lc->sc->sh.r->curr_subpic_idx;
    *x = s->sps_subpic_ctu_top_left_x[i]; *y = s->sps_subpic_ctu_top_left_y[i];
    *wm = s->sps_subpic_width_minus1[i]; *hm = s->sps_subpic_height_minus1[i];
    return true;
}
bool ff_vive_valf_tile(uint64_t handle, uint64_t vertical, uint64_t pos, uint64_t *tile)
{
    const VVCPPS *p = valf_job(handle)->lc->fc->ps.pps;
    *tile = vertical ? p->ctb_to_col_bd[pos] : p->ctb_to_row_bd[pos];
    return true;
}
bool ff_vive_valf_slice(uint64_t handle, uint64_t rs, uint64_t *slice)
{
    *slice = valf_job(handle)->lc->fc->tab.slice_idx[rs];
    return true;
}
bool ff_vive_valf_boundary(uint64_t handle, uint64_t pos, uint64_t vertical, uint64_t *boundary)
{
    *boundary = get_virtual_boundary(valf_job(handle)->lc->fc, pos, vertical);
    return true;
}
bool ff_vive_valf_parameters(uint64_t handle, uint64_t rs, uint64_t *l, uint64_t *cb, uint64_t *cr,
                            uint64_t *cc_cb, uint64_t *cc_cr, uint64_t *set)
{
    VVCAlfJob *p = valf_job(handle);
    const ALFParams *a = &p->lc->fc->tab.alf[rs];
    p->alf = a;
    *l = a->ctb_flag[LUMA]; *cb = a->ctb_flag[CB]; *cr = a->ctb_flag[CR];
    *cc_cb = a->ctb_cc_idc[0]; *cc_cr = a->ctb_cc_idc[1]; *set = a->ctb_filt_set_idx_y;
    return true;
}

bool ff_vive_valf_bind(uint64_t handle, uint64_t c, uint64_t x, uint64_t y)
{
    VVCAlfJob *j = valf_job(handle);
    VVCFrameContext *fc = j->lc->fc;
    const VVCSPS *s = fc->ps.sps;
    j->unit = 1 << s->pixel_shift;
    j->radius = c ? ALF_BORDER_CHROMA : ALF_BORDER_LUMA;
    j->pw = fc->ps.pps->width >> s->hshift[c]; j->ph = fc->ps.pps->height >> s->vshift[c];
    j->stride = fc->frame->linesize[c];
    j->pixels = fc->frame->data[c] + (ptrdiff_t)y * j->stride + x * j->unit;
    j->scratch = c ? j->lc->alf_buffer_chroma : j->lc->alf_buffer_luma;
    j->pitch = EDGE_EMU_BUFFER_STRIDE * j->unit;
    j->offset = ALF_PADDING_SIZE * (j->pitch + j->unit);
    return true;
}

static inline size_t valf_horizontal_bytes(const VVCAlfJob *j)
{
    return (size_t)j->pw * j->lc->fc->ps.pps->ctb_height * j->radius * j->unit;
}
static inline size_t valf_vertical_bytes(const VVCAlfJob *j)
{
    return (size_t)j->ph * j->lc->fc->ps.pps->ctb_width * j->radius * j->unit;
}

bool ff_vive_valf_save(uint64_t handle, uint64_t c, uint64_t x, uint64_t y, uint64_t w, uint64_t h,
                      uint64_t cx, uint64_t cy, uint64_t side)
{
    VVCAlfJob *j = valf_job(handle);
    VVCFrameContext *fc = j->lc->fc;
    const FFVivePixelPlane src = ff_vive_pixel_plane(j->pixels, w, h, j->stride / j->unit, j->unit);
    return vive_vvc_alf_save_strip(src.data, src.bytes, fc->tab.alf_pixel_buffer_h[c][side], valf_horizontal_bytes(j),
        fc->tab.alf_pixel_buffer_v[c][side], valf_vertical_bytes(j), src.origin * j->unit, j->stride,
        x, y, w, h, j->pw, j->ph, cx, cy, j->radius, j->unit, side);
}

bool ff_vive_valf_pad(uint64_t handle, uint64_t c, uint64_t x, uint64_t y, uint64_t w, uint64_t h,
                     uint64_t cx, uint64_t cy, uint64_t edges)
{
    VVCAlfJob *j = valf_job(handle);
    VVCFrameContext *fc = j->lc->fc;
    const FFVivePixelPlane src = ff_vive_pixel_plane(j->pixels, w, h, j->stride / j->unit, j->unit);
    const size_t hbytes = valf_horizontal_bytes(j), vbytes = valf_vertical_bytes(j);
    return vive_vvc_alf_pad(src.data, src.bytes, fc->tab.alf_pixel_buffer_h[c][1], hbytes,
        fc->tab.alf_pixel_buffer_h[c][0], hbytes, fc->tab.alf_pixel_buffer_v[c][1], vbytes,
        fc->tab.alf_pixel_buffer_v[c][0], vbytes, j->scratch, sizeof(j->lc->alf_buffer_luma),
        src.origin * j->unit, j->stride, j->offset, j->pitch, x, y, w, h,
        j->pw, j->ph, cx, cy, j->radius, j->unit, edges);
}

bool ff_vive_valf_fixed(uint64_t handle, uint64_t index)
{
    static const uint8_t fixed_clip[ALF_NUM_FILTERS_LUMA][ALF_NUM_COEFF_LUMA] = { 0 };
    VVCAlfJob *j = valf_job(handle);
    j->coeff_set = ff_vvc_alf_fix_filt_coeff[0];
    j->clip_set = fixed_clip[0]; j->map = ff_vvc_alf_class_to_filt_map[index];
    return true;
}

bool ff_vive_valf_signalled(uint64_t handle, uint64_t index)
{
    VVCAlfJob *j = valf_job(handle);
    const int id = j->lc->sc->sh.r->sh_alf_aps_id_luma[index];
    const VVCALF *aps = j->lc->fc->ps.alf_list[id];
    j->coeff_set = aps->luma_coeff[0]; j->clip_set = aps->luma_clip_idx[0];
    j->map = ff_vvc_alf_aps_class_to_filt_map;
    return true;
}

bool ff_vive_valf_classify(uint64_t handle, uint64_t w, uint64_t h, uint64_t vb)
{
    VVCAlfJob *j = valf_job(handle);
    j->lc->fc->vvcdsp.alf.classify(j->workspace->classes, j->workspace->transpose, j->scratch + j->offset,
        j->pitch, w, h, (int32_t)vb, j->lc->alf_gradient_tmp);
    return true;
}

bool ff_vive_valf_reconstruct_coeff(uint64_t handle, uint64_t blocks)
{
    VVCAlfJob *j = valf_job(handle);
    j->lc->fc->vvcdsp.alf.recon_coeff_and_clip((int16_t *)j->lc->tmp, (int16_t *)j->lc->tmp1,
        j->workspace->classes, j->workspace->transpose, blocks, j->coeff_set, j->clip_set, j->map);
    return true;
}

bool ff_vive_valf_luma(uint64_t handle, uint64_t w, uint64_t h, uint64_t vb)
{
    VVCAlfJob *j = valf_job(handle);
    j->lc->fc->vvcdsp.alf.filter[LUMA](j->pixels, j->stride, j->scratch + j->offset, j->pitch,
        w, h, (int16_t *)j->lc->tmp, (int16_t *)j->lc->tmp1, (int32_t)vb);
    return true;
}

bool ff_vive_valf_chroma(uint64_t handle, uint64_t c, uint64_t w, uint64_t h, uint64_t vb)
{
    VVCAlfJob *j = valf_job(handle);
    const VVCFrameContext *fc = j->lc->fc;
    const VVCALF *aps = fc->ps.alf_list[j->lc->sc->sh.r->sh_alf_aps_id_chroma];
    const int i = j->alf->alf_ctb_filter_alt_idx[c - 1];
    int16_t clip[ALF_NUM_COEFF_CHROMA];
    av_assert0(vive_vvc_alf_chroma_limits(aps->chroma_clip_idx[i], ALF_NUM_COEFF_CHROMA,
                  (uint8_t *)clip, sizeof(clip), fc->ps.sps->bit_depth, HAVE_BIGENDIAN));
    fc->vvcdsp.alf.filter[CHROMA](j->pixels, j->stride, j->scratch + j->offset, j->pitch,
        w, h, aps->chroma_coeff[i], clip, (int32_t)vb);
    return true;
}

bool ff_vive_valf_cross_bank(uint64_t handle, uint64_t c, uint64_t *present)
{
    VVCAlfJob *j = valf_job(handle);
    const H266RawSliceHeader *sh = j->lc->sc->sh.r;
    const int ids[] = {sh->sh_alf_cc_cb_aps_id, sh->sh_alf_cc_cr_aps_id};
    j->cross_bank = j->lc->fc->ps.alf_list[ids[c - 1]];
    *present = j->cross_bank != NULL;
    return true;
}

bool ff_vive_valf_cross(uint64_t handle, uint64_t c, uint64_t i, uint64_t w, uint64_t h,
                       uint64_t hs, uint64_t vs, uint64_t vb)
{
    VVCAlfJob *j = valf_job(handle);
    j->lc->fc->vvcdsp.alf.filter_cc(j->pixels, j->stride, j->lc->alf_buffer_luma + j->offset, j->pitch,
        w, h, hs, vs, j->cross_bank->cc_coeff[c - 1][i], (int32_t)vb);
    return true;
}

void ff_vvc_alf_copy_ctu_to_hv(VVCLocalContext *lc, const int x, const int y)
{
    VVCAlfJob job;
    job.lc = lc;
    av_assert0(vive_vvc_alf_save_ctu((uintptr_t)&job, x, y));
}

void ff_vvc_alf_filter(VVCLocalContext *lc, const int x, const int y)
{
    VVCAlfWorkspace workspace;
    VVCAlfJob job;
    job.lc = lc; job.workspace = &workspace;
    av_assert0(vive_vvc_alf_filter_ctu((uintptr_t)&job, x, y));
}
