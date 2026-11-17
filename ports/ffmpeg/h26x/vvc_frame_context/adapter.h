/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_vvc_frame_context.h"

typedef uint64_t CWord;
typedef struct VVCCtxJob {
    VVCFrameContext *fc, *prev;
    VVCContext *s;
} VVCCtxJob;
static inline VVCCtxJob *vfc(CWord job) { return (VVCCtxJob *)(uintptr_t)job; }

#define VFC_ACTION(name, ...) bool ff_vive_vfc_##name(CWord job) { \
    VVCFrameContext *fc = vfc(job)->fc; __VA_ARGS__; return true; }
VFC_ACTION(slices, slices_free(fc))
VFC_ACTION(thread, ff_vvc_frame_thread_free(fc))
VFC_ACTION(tables, pic_arrays_free(fc))
VFC_ACTION(output, av_frame_free(&fc->output_frame))
VFC_ACTION(parameters, ff_vvc_frame_ps_free(&fc->ps))
VFC_ACTION(sei, ff_vvc_sei_reset(&fc->sei))
VFC_ACTION(clear_refs, ff_vvc_clear_refs(fc))
#undef VFC_ACTION

bool ff_vive_vfc_new_output(CWord job, CWord *ok)
{
    VVCFrameContext *fc = vfc(job)->fc;
    fc->output_frame = av_frame_alloc();
    *ok = fc->output_frame != NULL;
    return true;
}
bool ff_vive_vfc_new_frame(CWord job, CWord i, CWord grain, CWord *ok)
{
    VVCFrame *r = &vfc(job)->fc->DPB[i];
    AVFrame **slot = grain ? &r->frame_grain : &r->frame;
    *slot = av_frame_alloc();
    *ok = *slot != NULL;
    return true;
}
bool ff_vive_vfc_new_unit_pool(CWord job, CWord transform, CWord *ok)
{
    VVCFrameContext *fc = vfc(job)->fc;
    AVRefStructPool **pool = transform ? &fc->tu_pool : &fc->cu_pool;
    *pool = av_refstruct_pool_alloc(transform ? sizeof(TransformUnit) : sizeof(CodingUnit), 0);
    *ok = *pool != NULL;
    return true;
}
bool ff_vive_vfc_drop_pool(CWord job, CWord transform)
{
    VVCFrameContext *fc = vfc(job)->fc;
    av_refstruct_pool_uninit(transform ? &fc->tu_pool : &fc->cu_pool);
    return true;
}
bool ff_vive_vfc_unref(CWord job, CWord i)
{
    VVCFrameContext *fc = vfc(job)->fc;
    ff_vvc_unref_frame(fc, &fc->DPB[i], ~0);
    return true;
}
bool ff_vive_vfc_drop_frames(CWord job, CWord i)
{
    VVCFrame *r = &vfc(job)->fc->DPB[i];
    av_frame_free(&r->frame);
    av_frame_free(&r->frame_grain);
    return true;
}
bool ff_vive_vfc_prev(CWord job, CWord index)
{
    VVCCtxJob *j = vfc(job);
    j->prev = &j->s->fcs[index];
    return true;
}
bool ff_vive_vfc_has_ref(CWord job, CWord index, CWord *yes)
{
    *yes = vfc(job)->prev->DPB[index].frame->buf[0] != NULL;
    return true;
}
bool ff_vive_vfc_copy_frame(CWord job, CWord index, CWord grain, CWord *status)
{
    VVCCtxJob *j = vfc(job);
    VVCFrame *dst = &j->fc->DPB[index], *src = &j->prev->DPB[index];
    *status = grain ? av_frame_ref(dst->frame_grain, src->frame_grain) : av_frame_ref(dst->frame, src->frame);
    return true;
}
bool ff_vive_vfc_copy_ps(CWord job, CWord index)
{
    VVCCtxJob *j = vfc(job);
    VVCFrame *dst = &j->fc->DPB[index], *src = &j->prev->DPB[index];
    av_refstruct_replace(&dst->sps, src->sps);
    av_refstruct_replace(&dst->pps, src->pps);
    return true;
}
bool ff_vive_vfc_grain(CWord job, CWord index, CWord *grain)
{
    *grain = vfc(job)->prev->DPB[index].needs_fg;
    return true;
}
bool ff_vive_vfc_set_grain(CWord job, CWord index, CWord grain)
{
    vfc(job)->fc->DPB[index].needs_fg = grain;
    return true;
}
bool ff_vive_vfc_copy_refs(CWord job, CWord index)
{
    VVCCtxJob *j = vfc(job);
    VVCFrame *dst = &j->fc->DPB[index], *src = &j->prev->DPB[index];
    av_refstruct_replace(&dst->progress, src->progress);
    av_refstruct_replace(&dst->tab_dmvr_mvf, src->tab_dmvr_mvf);
    av_refstruct_replace(&dst->rpl_tab, src->rpl_tab);
    av_refstruct_replace(&dst->rpl, src->rpl);
    av_refstruct_replace(&dst->hwaccel_picture_private, src->hwaccel_picture_private);
    return true;
}
bool ff_vive_vfc_copy_fields(CWord job, CWord index)
{
    VVCCtxJob *j = vfc(job);
    VVCFrame *dst = &j->fc->DPB[index], *src = &j->prev->DPB[index];
    dst->nb_rpl_elems = src->nb_rpl_elems;
    dst->poc = src->poc; dst->ctb_count = src->ctb_count;
    dst->scaling_win = src->scaling_win;
    dst->ref_width = src->ref_width; dst->ref_height = src->ref_height;
    dst->flags = src->flags; dst->sequence = src->sequence;
    return true;
}
bool ff_vive_vfc_copy_sei(CWord job, CWord *status)
{
    VVCCtxJob *j = vfc(job);
    *status = ff_vvc_sei_replace(&j->fc->sei, &j->prev->sei);
    return true;
}
bool ff_vive_vfc_prepare_tables(CWord job, CWord *status)
{
    VVCCtxJob *j = vfc(job);
    *status = pic_arrays_init(j->s, j->fc);
    return true;
}
bool ff_vive_vfc_dsp(CWord job)
{
    VVCFrameContext *fc = vfc(job)->fc;
    const int depth = fc->ps.sps->bit_depth;
    ff_vvc_dsp_init(&fc->vvcdsp, depth);
    ff_videodsp_init(&fc->vdsp, depth);
    return true;
}

static av_cold int frame_context_init(VVCFrameContext *fc, AVCodecContext *avctx)
{
    VVCCtxJob j = { .fc = fc };
    CWord status;
    fc->log_ctx = avctx;
    return vive_vvc_context_open((uintptr_t)&j, FF_ARRAY_ELEMS(fc->DPB), AVERROR(ENOMEM), &status) ?
           (int)status : AVERROR_INVALIDDATA;
}
static av_cold void frame_context_free(VVCFrameContext *fc)
{
    VVCCtxJob j = { .fc = fc };
    vive_vvc_context_close((uintptr_t)&j, FF_ARRAY_ELEMS(fc->DPB));
}
static int frame_context_setup(VVCFrameContext *fc, VVCContext *s)
{
    VVCCtxJob j = { .fc = fc, .s = s };
    CWord status;
    return vive_vvc_context_setup((uintptr_t)&j, s->nb_frames, s->nb_fcs, fc-s->fcs,
                                  IS_IDR(s), FF_ARRAY_ELEMS(fc->DPB), &status) ? (int)status : AVERROR_INVALIDDATA;
}
