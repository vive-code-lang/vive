/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_STORAGE_ADAPTER_H
#define VIVE_VVC_STORAGE_ADAPTER_H
#include <vive_vvc_dpb_storage.h>
static FrameProgress *alloc_progress(void);
static VVCFrame *vds_frame(uint64_t h) { return (VVCFrame *)(uintptr_t)h; }
static VVCContext *vds_decoder(uint64_t h) { return (VVCContext *)(uintptr_t)h; }
static VVCFrameContext *vds_context(uint64_t h) { return (VVCFrameContext *)(uintptr_t)h; }

bool ff_vds_state(uint64_t h, uint64_t *backed, uint64_t *params, uint64_t *flags,
                  uint64_t *corrupt, uint64_t *grain)
{
    VVCFrame *f = vds_frame(h);
    *backed = f->frame && f->frame->buf[0];
    *params = !!f->sps || !!f->pps;
    *flags = f->flags;
    *corrupt = VVC_FRAME_FLAG_CORRUPT;
    *grain = f->needs_fg;
    return true;
}
bool ff_vds_set_flags(uint64_t h,uint64_t flags) { vds_frame(h)->flags=flags; return true; }
bool ff_vds_unref_pixels(uint64_t h)
{
    if (vds_frame(h)->frame) av_frame_unref(vds_frame(h)->frame);
    return true;
}
bool ff_vds_unref_grain(uint64_t h)
{
    VVCFrame *f = vds_frame(h);
    av_frame_unref(f->frame_grain);
    f->needs_fg = 0;
    return true;
}
bool ff_vds_unref_ref(uint64_t h, uint64_t field)
{
    VVCFrame *f = vds_frame(h);
    void *fields[] = {&f->sps, &f->pps, &f->progress, &f->tab_dmvr_mvf,
                      &f->rpl, &f->rpl_tab, &f->hwaccel_picture_private};
    av_refstruct_unref(fields[field]);
    return true;
}
bool ff_vds_forget_lists(uint64_t h)
{
    VVCFrame *f = vds_frame(h);
    f->nb_rpl_elems = 0;
    f->collocated_ref = NULL;
    return true;
}
bool ff_vds_slot(uint64_t context, uint64_t index, uint64_t *slot)
{
    *slot = (uintptr_t)&vds_context(context)->DPB[index];
    return true;
}
bool ff_vds_occupied(uint64_t h, uint64_t *present)
{ *present = !!vds_frame(h)->frame->buf[0]; return true; }
bool ff_vds_retain_ps(uint64_t context, uint64_t h)
{
    VVCFrame *f = vds_frame(h);
    const VVCFrameParamSets *ps = &vds_context(context)->ps;
    f->sps = av_refstruct_ref_c(ps->sps);
    f->pps = av_refstruct_ref_c(ps->pps);
    return true;
}
bool ff_vds_lcevc(uint64_t context, uint64_t *present)
{ *present = !!vds_context(context)->sei.common.lcevc.info; return true; }
bool ff_vds_transfer_side(uint64_t d, uint64_t context, uint64_t h)
{
    return ff_frame_new_side_data_from_buf(vds_decoder(d)->avctx, vds_frame(h)->frame,
                 AV_FRAME_DATA_LCEVC, &vds_context(context)->sei.common.lcevc.info) >= 0;
}
bool ff_vds_buffer(uint64_t d,uint64_t h)
{ return ff_thread_get_buffer(vds_decoder(d)->avctx,vds_frame(h)->frame,AV_GET_BUFFER_FLAG_REF) >= 0; }
bool ff_vds_lists(uint64_t h, uint64_t count)
{
    VVCFrame *f = vds_frame(h);
    if (!(f->rpl = av_refstruct_allocz(count * sizeof(*f->rpl)))) return false;
    f->nb_rpl_elems = count;
    return true;
}
bool ff_vds_mv_pool(uint64_t context, uint64_t h)
{ return (vds_frame(h)->tab_dmvr_mvf = av_refstruct_pool_get(vds_context(context)->tab_dmvr_mvf_pool)) != NULL; }
bool ff_vds_tab_pool(uint64_t context, uint64_t h)
{ return (vds_frame(h)->rpl_tab = av_refstruct_pool_get(vds_context(context)->rpl_tab_pool)) != NULL; }
bool ff_vds_geometry(uint64_t context, uint64_t *rows, uint64_t *columns)
{
    const VVCPPS *pps=vds_context(context)->ps.pps;
    *rows=pps->ctb_height; *columns=pps->ctb_width;
    return true;
}
bool ff_vds_table_size(uint64_t h, uint64_t count) { vds_frame(h)->ctb_count=count; return true; }
bool ff_vds_entry(uint64_t h, uint64_t i) { VVCFrame *f=vds_frame(h); f->rpl_tab[i]=f->rpl; return true; }
bool ff_vds_axis(uint64_t context, uint64_t axis, uint64_t *pixels, uint64_t *left, uint64_t *right, uint64_t *shift)
{
    const VVCFrameParamSets *ps = &vds_context(context)->ps;
    const H266RawPPS *pps = ps->pps->r;
    *pixels = axis ? pps->pps_pic_height_in_luma_samples : pps->pps_pic_width_in_luma_samples;
    *left = axis ? pps->pps_scaling_win_top_offset : pps->pps_scaling_win_left_offset;
    *right = axis ? pps->pps_scaling_win_bottom_offset : pps->pps_scaling_win_right_offset;
    *shift = axis ? ps->sps->vshift[CHROMA] : ps->sps->hshift[CHROMA];
    return true;
}
bool ff_vvc_dpb_window(uint64_t h, uint64_t axis, uint64_t first, uint64_t last, uint64_t extent)
{
    VVCFrame *f = vds_frame(h);
    if (axis) {
        f->scaling_win.top_offset=(int64_t)first;
        f->scaling_win.bottom_offset=(int64_t)last;
        f->ref_height=(int64_t)extent;
    } else {
        f->scaling_win.left_offset=(int64_t)first;
        f->scaling_win.right_offset=(int64_t)last;
        f->ref_width=(int64_t)extent;
    }
    return true;
}
bool ff_vds_field_info(uint64_t context, uint64_t *top, uint64_t *bottom)
{
    const VVCSEI *sei = &vds_context(context)->sei;
    *top = sei->frame_field_info.present && sei->frame_field_info.picture_struct == AV_PICTURE_STRUCTURE_TOP_FIELD;
    *bottom = sei->frame_field_info.present && sei->frame_field_info.picture_struct == AV_PICTURE_STRUCTURE_BOTTOM_FIELD;
    return true;
}
bool ff_vds_field_flags(uint64_t h,uint64_t top,uint64_t interlaced)
{
    vds_frame(h)->frame->flags |= (top ? AV_FRAME_FLAG_TOP_FIELD_FIRST : 0) | (interlaced ? AV_FRAME_FLAG_INTERLACED : 0);
    return true;
}
bool ff_vds_progress(uint64_t h) { return (vds_frame(h)->progress=alloc_progress()) != NULL; }
bool ff_vds_hw(uint64_t d,uint64_t h)
{ return ff_hwaccel_frame_priv_alloc(vds_decoder(d)->avctx,&vds_frame(h)->hwaccel_picture_private) >= 0; }
bool ff_vds_full(uint64_t d)
{ av_log(vds_decoder(d)->avctx,AV_LOG_ERROR,"Error allocating frame, DPB full.\n"); return true; }
bool ff_vds_fallback(uint64_t d,uint64_t context,uint64_t *hw,uint64_t *wide,uint64_t *depth)
{
    const VVCSPS *ps = vds_context(context)->ps.sps;
    *hw=!!vds_decoder(d)->avctx->hwaccel; *wide=ps->pixel_shift; *depth=ps->bit_depth;
    return true;
}
bool ff_vds_next_buffer(uint64_t h, uint64_t i,uint64_t value,uint64_t *present)
{
    AVFrame *frame = vds_frame(h)->frame;
    AVBufferRef *b = i < FF_ARRAY_ELEMS(frame->buf) ? frame->buf[i] : NULL;
    *present = !!b;
    return !b || vive_vds_fill_bytes(b->data,b->size,b->size,value);
}
bool ff_vds_plane(uint64_t context,uint64_t h,uint64_t i,uint64_t *present,uint64_t *rows,uint64_t *columns)
{
    const VVCFrameParamSets *ps = &vds_context(context)->ps;
    AVFrame *frame = vds_frame(h)->frame;
    *present = i < FF_ARRAY_ELEMS(frame->data) && !!frame->data[i];
    *rows = *present ? ps->pps->height >> ps->sps->vshift[i] : 0;
    *columns = *present ? ps->pps->width >> ps->sps->hshift[i] : 0;
    return true;
}
bool ff_vds_row(uint64_t h,uint64_t plane,uint64_t y,uint64_t width,uint64_t value)
{
    AVFrame *f = vds_frame(h)->frame;
    uint8_t *row = f->data[plane] + (ptrdiff_t)y * f->linesize[plane];
    return vive_vds_fill_words(row, width * 2, width, value, HAVE_BIGENDIAN);
}
bool ff_vds_finish(uint64_t d,uint64_t h,uint64_t poc)
{
    VVCFrame *f = vds_frame(h);
    f->poc = (int64_t)poc; f->sequence=vds_decoder(d)->seq_decode; f->flags=VVC_FRAME_FLAG_CORRUPT;
    ff_vvc_report_frame_finished(f);
    return true;
}
#endif
