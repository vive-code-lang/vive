/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#ifdef VIVE_HEVC_INTER_UNIT_LOCAL
#include VIVE_HEVC_INTER_UNIT_LOCAL
#else
#include "hevc_inter_unit.h"
#endif

typedef struct FFViveInter {
    HEVCLocalContext *lc;
    const HEVCPPS *pps;
    const HEVCSPS *sps;
    int x, y, w, h, log_cb, part;
    MvField mv;
    const HEVCFrame *ref[2];
} FFViveInter;

#define INTER(j) ((FFViveInter *)(uintptr_t)(j))

bool ff_vive_inter_unit_merge_flag(uint64_t job, uint64_t *flag)
{
    HEVCLocalContext *lc = INTER(job)->lc;
    *flag = lc->pu.merge_flag = ff_hevc_merge_flag_decode(lc);
    return true;
}
bool ff_vive_inter_unit_merge_index(uint64_t job, uint64_t *index)
{
    *index = ff_hevc_merge_idx_decode(INTER(job)->lc);
    return true;
}
bool ff_vive_inter_unit_merge(uint64_t job, uint64_t index)
{
    FFViveInter *p = INTER(job);
    ff_hevc_luma_mv_merge_mode(p->lc,p->pps,p->x,p->y,p->w,p->h,p->log_cb,p->part,index,&p->mv);
    return true;
}
bool ff_vive_inter_unit_neighbours(uint64_t job)
{
    FFViveInter *p = INTER(job);
    ff_hevc_set_neighbour_available(p->lc,p->x,p->y,p->w,p->h,p->sps->log2_ctb_size);
    return true;
}
bool ff_vive_inter_unit_direction(uint64_t job, uint64_t *direction)
{
    FFViveInter *p = INTER(job);
    *direction = ff_hevc_inter_pred_idc_decode(p->lc,p->w,p->h);
    return true;
}
bool ff_vive_inter_unit_reference_index(uint64_t job, uint64_t count, uint64_t *index)
{
    *index = ff_hevc_ref_idx_lx_decode(INTER(job)->lc,count);
    return true;
}
bool ff_vive_inter_unit_difference(uint64_t job, uint64_t list, uint64_t *x, uint64_t *y)
{
    FFViveInter *p = INTER(job);
    ff_hevc_hls_mvd_coding(p->lc,p->x,p->y,list);
    *x = (int64_t)p->lc->pu.mvd.x;
    *y = (int64_t)p->lc->pu.mvd.y;
    return true;
}
bool ff_vive_inter_unit_zero_difference(uint64_t job)
{
    INTER(job)->lc->pu.mvd = (Mv){0};
    return true;
}
bool ff_vive_inter_unit_predictor(uint64_t job, uint64_t *flag)
{
    *flag = ff_hevc_mvp_lx_flag_decode(INTER(job)->lc);
    return true;
}
bool ff_vive_inter_unit_vector(uint64_t job, uint64_t list, uint64_t index, uint64_t flags,
                          uint64_t mvp, uint64_t *x, uint64_t *y)
{
    FFViveInter *p = INTER(job);
    p->mv.ref_idx[list] = index;
    p->mv.pred_flag = flags;
    ff_hevc_luma_mv_mvp_mode(p->lc,p->pps,p->x,p->y,p->w,p->h,p->log_cb,p->part,0,&p->mv,mvp,list);
    *x = (int64_t)p->mv.mv[list].x;
    *y = (int64_t)p->mv.mv[list].y;
    return true;
}
bool ff_vive_inter_unit_put_vector(uint64_t job, uint64_t list, uint64_t x, uint64_t y)
{
    INTER(job)->mv.mv[list] = (Mv){x,y};
    return true;
}
bool ff_vive_inter_unit_publish(uint64_t job, uint64_t *flags, uint64_t *y0, uint64_t *y1)
{
    FFViveInter *p = INTER(job);
    const size_t count = (size_t)p->sps->min_pu_width * p->sps->min_pu_height;
    MvField *grid = p->lc->parent->cur_frame->tab_mvf;
    *flags = p->mv.pred_flag;
    *y0 = (int64_t)p->mv.mv[0].y;
    *y1 = (int64_t)p->mv.mv[1].y;
    return vive_hevc_inter_grid((const uint8_t *)&p->mv,sizeof(p->mv),(uint8_t *)grid,count*sizeof(*grid),
                                p->x,p->y,p->w,p->h,p->sps->log2_min_pu_size,p->sps->min_pu_width);
}
bool ff_vive_inter_unit_bind(uint64_t job, uint64_t list, uint64_t *available)
{
    FFViveInter *p = INTER(job);
    p->ref[list] = p->lc->parent->cur_frame->refPicList[list].ref[p->mv.ref_idx[list]];
    *available = p->ref[list] && p->ref[list]->f;
    return true;
}
bool ff_vive_inter_unit_wait(uint64_t job, uint64_t list, uint64_t row)
{
    ff_progress_frame_await(&INTER(job)->ref[list]->tf,row);
    return true;
}

static inline uint8_t *ff_vive_inter_unit_dst(const FFViveInter *p, int plane, int x, int y)
{
    AVFrame *frame = p->lc->parent->cur_frame->f;
    return frame->data[plane] ? frame->data[plane]+y*frame->linesize[plane]+(x<<p->sps->pixel_shift) : NULL;
}
bool ff_vive_inter_unit_luma_uni(uint64_t job, uint64_t list, uint64_t x, uint64_t y, uint64_t w, uint64_t h)
{
    FFViveInter *p = INTER(job);
    const HEVCContext *s = p->lc->parent;
    const int i = p->mv.ref_idx[list];
    const int weight = list ? s->sh.luma_weight_l1[i] : s->sh.luma_weight_l0[i];
    const int offset = list ? s->sh.luma_offset_l1[i] : s->sh.luma_offset_l0[i];
    luma_mc_uni(p->lc,p->pps,p->sps,ff_vive_inter_unit_dst(p,0,x,y),s->cur_frame->f->linesize[0],
                p->ref[list]->f,&p->mv.mv[list],x,y,w,h,weight,offset);
    return true;
}
bool ff_vive_inter_unit_chroma_uni(uint64_t job, uint64_t list, uint64_t plane, uint64_t x, uint64_t y,
                              uint64_t w, uint64_t h)
{
    FFViveInter *p = INTER(job);
    const HEVCContext *s = p->lc->parent;
    const int i = p->mv.ref_idx[list], c = plane - 1;
    const int weight = list ? s->sh.chroma_weight_l1[i][c] : s->sh.chroma_weight_l0[i][c];
    const int offset = list ? s->sh.chroma_offset_l1[i][c] : s->sh.chroma_offset_l0[i][c];
    const AVFrame *ref = p->ref[list]->f;
    chroma_mc_uni(p->lc,p->pps,p->sps,ff_vive_inter_unit_dst(p,plane,x,y),s->cur_frame->f->linesize[plane],
                  ref->data[plane],ref->linesize[plane],list,x,y,w,h,&p->mv,weight,offset);
    return true;
}
bool ff_vive_inter_unit_luma_bi(uint64_t job, uint64_t x, uint64_t y, uint64_t w, uint64_t h)
{
    FFViveInter *p = INTER(job);
    const AVFrame *dst = p->lc->parent->cur_frame->f;
    luma_mc_bi(p->lc,p->pps,p->sps,ff_vive_inter_unit_dst(p,0,x,y),dst->linesize[0],p->ref[0]->f,
               &p->mv.mv[0],x,y,w,h,p->ref[1]->f,&p->mv.mv[1],&p->mv);
    return true;
}
bool ff_vive_inter_unit_chroma_bi(uint64_t job, uint64_t plane, uint64_t x, uint64_t y, uint64_t w, uint64_t h)
{
    FFViveInter *p = INTER(job);
    const AVFrame *dst = p->lc->parent->cur_frame->f;
    chroma_mc_bi(p->lc,p->pps,p->sps,ff_vive_inter_unit_dst(p,plane,x,y),dst->linesize[plane],
                 p->ref[0]->f,p->ref[1]->f,x,y,w,h,&p->mv,plane-1);
    return true;
}

static void ff_vive_prediction_unit(HEVCLocalContext *lc, const HEVCLayerContext *layer,
                                    const HEVCPPS *pps, const HEVCSPS *sps, int x, int y,
                                    int w, int h, int log_cb, int part, int idx)
{
    const HEVCContext *s = lc->parent;
    FFViveInter p = { .lc=lc,.pps=pps,.sps=sps,.x=x,.y=y,.w=w,.h=h,.log_cb=log_cb,.part=part };
    av_assert0(vive_hevc_inter_unit((uintptr_t)&p,layer->skip_flag,(size_t)sps->min_cb_width*sps->min_cb_height,
        x,y,w,h,sps->log2_min_cb_size,sps->min_cb_width,s->sh.max_num_merge_cand,
        s->sh.slice_type==HEVC_SLICE_B,s->sh.nb_refs[0],s->sh.nb_refs[1],s->sh.mvd_l1_zero_flag,
        s->avctx->active_thread_type==FF_THREAD_FRAME,sps->chroma_format_idc,sps->hshift[1],sps->vshift[1]));
}
#undef INTER
