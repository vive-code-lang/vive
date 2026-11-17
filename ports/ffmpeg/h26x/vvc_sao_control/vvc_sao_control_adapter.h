/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vvc_sao_control.h"
#include "vvc_sao_pixels_adapter.h"

typedef struct ViveVVCSequence {
    VVCLocalContext *lc;
    int channel;
    const SAOParams *sao;
} ViveVVCSequence;

static inline ViveVVCSequence *vvc_sao_job(uint64_t handle)
{
    return (ViveVVCSequence *)(uintptr_t)handle;
}

bool ff_vive_vvc_sao_picture(uint64_t handle, uint64_t *width, uint64_t *height,
        uint64_t *cols, uint64_t *rows, uint64_t *log_size, uint64_t *size,
        uint64_t *chroma, uint64_t *shift, uint64_t *maximum, uint64_t *padding)
{
    const VVCFrameContext *fc = vvc_sao_job(handle)->lc->fc;
    *width = fc->ps.pps->width;
    *height = fc->ps.pps->height;
    *cols = fc->ps.pps->ctb_width;
    *rows = fc->ps.pps->ctb_height;
    *log_size = fc->ps.sps->ctb_log2_size_y;
    *size = fc->ps.sps->ctb_size_y;
    *chroma = fc->ps.sps->r->sps_chroma_format_idc;
    *shift = fc->ps.sps->pixel_shift;
    *maximum = MAX_PB_SIZE;
    *padding = AV_INPUT_BUFFER_PADDING_SIZE;
    return true;
}

bool ff_vive_vvc_sao_layout(uint64_t handle, uint64_t c, uint64_t *hs,
                            uint64_t *vs, uint64_t *stride)
{
    ViveVVCSequence *job = vvc_sao_job(handle);
    const VVCFrameContext *fc = job->lc->fc;
    job->channel = c;
    *hs = fc->ps.sps->hshift[c];
    *vs = fc->ps.sps->vshift[c];
    *stride = fc->frame->linesize[c];
    return true;
}

bool ff_vive_vvc_sao_mode(uint64_t handle, uint64_t rs, uint64_t *kind, uint64_t *direction)
{
    ViveVVCSequence *job = vvc_sao_job(handle);
    job->sao = &job->lc->fc->tab.sao[rs];
    *kind = job->sao->type_idx[job->channel];
    *direction = job->sao->eo_class[job->channel];
    return true;
}

bool ff_vive_vvc_sao_restrictions(uint64_t handle, uint64_t *across_tiles, uint64_t *tiles,
        uint64_t *across_slices, uint64_t *subpics, uint64_t *across_subpics, uint64_t *virtuals)
{
    const VVCLocalContext *lc = vvc_sao_job(handle)->lc;
    const H266RawPPS *p = lc->fc->ps.pps->r;
    const H266RawSPS *s = lc->fc->ps.sps->r;
    const int sub = lc->sc->sh.r->curr_subpic_idx;
    *across_tiles = p->pps_loop_filter_across_tiles_enabled_flag;
    *tiles = p->num_tiles_in_pic;
    *across_slices = p->pps_loop_filter_across_slices_enabled_flag;
    *subpics = s->sps_num_subpics_minus1;
    *across_subpics = s->sps_loop_filter_across_subpic_enabled_flag[sub];
    *virtuals = s->sps_virtual_boundaries_enabled_flag;
    return true;
}

bool ff_vive_vvc_sao_slice_index(uint64_t handle, uint64_t rs, uint64_t *slice)
{
    *slice = vvc_sao_job(handle)->lc->fc->tab.slice_idx[rs];
    return true;
}

bool ff_vive_vvc_sao_tile_start(uint64_t handle, uint64_t index, uint64_t vertical, uint64_t *start)
{
    const VVCPPS *pps = vvc_sao_job(handle)->lc->fc->ps.pps;
    *start = (vertical ? pps->ctb_to_col_bd : pps->ctb_to_row_bd)[index];
    return true;
}

bool ff_vive_vvc_sao_subpicture(uint64_t handle, uint64_t *x, uint64_t *y,
                                uint64_t *width_minus1, uint64_t *height_minus1)
{
    const VVCLocalContext *lc = vvc_sao_job(handle)->lc;
    const H266RawSPS *s = lc->fc->ps.sps->r;
    const int sub = lc->sc->sh.r->curr_subpic_idx;
    *x = s->sps_subpic_ctu_top_left_x[sub];
    *y = s->sps_subpic_ctu_top_left_y[sub];
    *width_minus1 = s->sps_subpic_width_minus1[sub];
    *height_minus1 = s->sps_subpic_height_minus1[sub];
    return true;
}

bool ff_vive_vvc_sao_virtual_at(uint64_t handle, uint64_t index, uint64_t vertical, uint64_t *boundary)
{
    *boundary = get_virtual_boundary(vvc_sao_job(handle)->lc->fc, index, vertical);
    return true;
}

bool ff_vive_vvc_sao_save(uint64_t handle, uint64_t origin, uint64_t stride, uint64_t x,
                          uint64_t y, uint64_t w, uint64_t h, uint64_t rx, uint64_t ry, uint64_t top)
{
    ViveVVCSequence *job = vvc_sao_job(handle);
    VVCFrameContext *fc = job->lc->fc;
    copy_ctb_to_hv(fc, fc->frame->data[job->channel] + (ptrdiff_t)origin, (ptrdiff_t)stride,
                   x, y, w, h, job->channel, rx, ry, top);
    return true;
}

static void vvc_sao_borders(int edges[4], uint64_t mask)
{
    for (int i = 0; i < 4; i++)
        edges[i] = (mask >> i) & 1;
}

bool ff_vive_vvc_sao_prepare(uint64_t handle, uint64_t scratch, uint64_t pitch, uint64_t origin,
        uint64_t stride, uint64_t w, uint64_t h, uint64_t x, uint64_t y,
        uint64_t rx, uint64_t ry, uint64_t mask)
{
    ViveVVCSequence *job = vvc_sao_job(handle);
    VVCFrameContext *fc = job->lc->fc;
    int borders[4];
    vvc_sao_borders(borders, mask);
    sao_extends_edges(job->lc->sao_buffer + scratch, (ptrdiff_t)pitch,
        fc->frame->data[job->channel] + (ptrdiff_t)origin, (ptrdiff_t)stride,
        w, h, fc, x, y, rx, ry, borders, job->channel);
    return true;
}

bool ff_vive_vvc_sao_band_dispatch(uint64_t handle, uint64_t slot, uint64_t origin,
                                   uint64_t stride, uint64_t w, uint64_t h)
{
    ViveVVCSequence *job = vvc_sao_job(handle);
    VVCFrameContext *fc = job->lc->fc;
    uint8_t *out = fc->frame->data[job->channel] + (ptrdiff_t)origin;
    fc->vvcdsp.sao.band_filter[slot](out, out, (ptrdiff_t)stride, (ptrdiff_t)stride,
        job->sao->offset_val[job->channel], job->sao->band_position[job->channel], w, h);
    return true;
}

bool ff_vive_vvc_sao_edge_dispatch(uint64_t handle, uint64_t slot, uint64_t origin,
                                   uint64_t stride, uint64_t scratch, uint64_t w, uint64_t h)
{
    ViveVVCSequence *job = vvc_sao_job(handle);
    VVCFrameContext *fc = job->lc->fc;
    fc->vvcdsp.sao.edge_filter[slot](fc->frame->data[job->channel] + (ptrdiff_t)origin,
        job->lc->sao_buffer + scratch, (ptrdiff_t)stride, job->sao->offset_val[job->channel],
        job->sao->eo_class[job->channel], w, h);
    return true;
}

bool ff_vive_vvc_sao_restore_dispatch(uint64_t handle, uint64_t mode, uint64_t flags,
        uint64_t origin, uint64_t stride, uint64_t scratch, uint64_t pitch, uint64_t w, uint64_t h)
{
    ViveVVCSequence *job = vvc_sao_job(handle);
    VVCFrameContext *fc = job->lc->fc;
    int borders[4];
    uint8_t vertical[2], horizontal[2], diagonal[4];
    vvc_sao_borders(borders, flags);
    for (int i = 0; i < 2; i++) {
        vertical[i] = flags >> (4 + i) & 1;
        horizontal[i] = flags >> (6 + i) & 1;
    }
    for (int i = 0; i < 4; i++)
        diagonal[i] = flags >> (8 + i) & 1;
    fc->vvcdsp.sao.edge_restore[mode](fc->frame->data[job->channel] + (ptrdiff_t)origin,
        job->lc->sao_buffer + scratch, (ptrdiff_t)stride, (ptrdiff_t)pitch, job->sao, borders,
        w, h, job->channel, vertical, horizontal, diagonal);
    return true;
}

bool ff_vive_vvc_sao_restore_vb(uint64_t handle, uint64_t origin, uint64_t stride,
        uint64_t scratch, uint64_t pitch, uint64_t w, uint64_t h, uint64_t at, uint64_t vertical)
{
    ViveVVCSequence *job = vvc_sao_job(handle);
    VVCFrameContext *fc = job->lc->fc;
    sao_restore_vb(fc->frame->data[job->channel] + (ptrdiff_t)origin, (ptrdiff_t)stride,
        job->lc->sao_buffer + scratch, (ptrdiff_t)pitch, w, h, at, fc->ps.sps->pixel_shift, vertical);
    return true;
}

void ff_vvc_sao_filter(VVCLocalContext *lc, int x, int y)
{
    ViveVVCSequence job = {.lc = lc};
    av_assert0(vive_vvc_sao_filter_ctu((uintptr_t)&job, x, y));
}

void ff_vvc_sao_copy_ctb_to_hv(VVCLocalContext *lc, int rx, int ry, int last_row)
{
    ViveVVCSequence job = {.lc = lc};
    av_assert0(vive_vvc_sao_save_edges((uintptr_t)&job, rx, ry, last_row));
}
