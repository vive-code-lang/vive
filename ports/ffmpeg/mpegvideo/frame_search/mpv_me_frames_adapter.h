/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_mpv_me_frames.h>

typedef struct PictureSearch {
    MPVEncContext *s;
    int x, y, xy;
} PictureSearch;

static inline PictureSearch *picture_job(uint64_t h)
{
    return (PictureSearch *)(uintptr_t)h;
}

bool ff_vive_mf_shape(uint64_t h, uint64_t *shift, uint64_t *first, uint64_t *stride, uint64_t *b8,
                      uint64_t *mbx, uint64_t *mby, uint64_t *width, uint64_t *height, uint64_t *big)
{
    PictureSearch *j = picture_job(h);
    MPVEncContext *s = j->s;
    *shift = 1+s->c.quarter_sample;
    *first = s->c.first_slice_line;
    *stride = s->c.mb_stride;
    *b8 = s->c.b8_stride;
    *mbx = j->x;
    *mby = j->y;
    *width = s->c.width;
    *height = s->c.height;
    *big = HAVE_BIGENDIAN;
    return true;
}

bool ff_vive_mf_modes(uint64_t h, uint64_t *enabled, uint64_t *mpeg4, uint64_t *h263, uint64_t *high,
                      uint64_t *four, uint64_t *field, uint64_t *mv0, uint64_t *sse, uint64_t *mismatch)
{
    MPVEncContext *s = picture_job(h)->s;
    AVCodecContext *av = s->me.avctx;
    *enabled = s->me.motion_est != FF_ME_ZERO;
    *mpeg4 = s->c.codec_id == AV_CODEC_ID_MPEG4;
    *h263 = s->c.out_format == FMT_H263;
    *high = av->mb_decision > FF_MB_DECISION_SIMPLE;
    *four = !!(av->flags & AV_CODEC_FLAG_4MV);
    *field = !!(av->flags & AV_CODEC_FLAG_INTERLACED_ME);
    *mv0 = !!(s->mpv_flags & FF_MPV_FLAG_MV0);
    *sse = (av->mb_cmp & 255) == FF_CMP_SSE;
    *mismatch = av->me_sub_cmp != av->mb_cmp;
    return true;
}

bool ff_vive_mf_coding(uint64_t h, uint64_t *fc, uint64_t *bc, uint64_t *lambda,
                       uint64_t *intra, uint64_t *q, uint64_t *pp, uint64_t *pb)
{
    MPVEncContext *s = picture_job(h)->s;
    *fc = s->f_code;
    *bc = s->b_code;
    *lambda = s->lambda2 >> FF_LAMBDA_SHIFT;
    *intra = s->intra_penalty;
    *q = s->c.qscale;
    *pp = s->c.pp_time;
    *pb = s->c.pb_time;
    return true;
}

bool ff_vive_mf_begin(uint64_t h, uint64_t b, uint64_t x, uint64_t y)
{
    MPVEncContext *s = picture_job(h)->s;
    init_ref(&s->me, s->new_pic->data, s->c.last_pic.data, b ? s->c.next_pic.data : NULL, x, y, b ? 2 : 0);
    return true;
}

bool ff_vive_mf_limits(uint64_t h, uint64_t b, uint64_t x, uint64_t y,
                       uint64_t *l, uint64_t *r, uint64_t *t, uint64_t *u)
{
    MPVEncContext *s = picture_job(h)->s;
    get_limits(s,x,y,b);
    *l=s->me.xmin;
    *r=s->me.xmax;
    *t=s->me.ymin;
    *u=s->me.ymax;
    return true;
}

bool ff_vive_mf_factor(uint64_t h, uint64_t which, uint64_t *value)
{
    MPVEncContext *s = picture_job(h)->s;
    MotionEstContext *c = &s->me;
    int cmp[] = { c->avctx->me_cmp, c->avctx->me_sub_cmp, c->avctx->mb_cmp, c->avctx->me_pre_cmp };
    int *dst[] = { &c->penalty_factor, &c->sub_penalty_factor, &c->mb_penalty_factor, &c->pre_penalty_factor };
    *value = *dst[which] = get_penalty_factor(s->lambda,s->lambda2,cmp[which]);
    return true;
}

bool ff_vive_mf_penalty(uint64_t h,uint64_t fcode)
{
    MotionEstContext *c = &picture_job(h)->s->me;
    c->current_mv_penalty = c->mv_penalty[fcode]+MAX_DMV;
    return true;
}

bool ff_vive_mf_predictor(uint64_t h,uint64_t x,uint64_t y)
{
    MotionEstContext *c = &picture_job(h)->s->me;
    c->pred_x=x;
    c->pred_y=y;
    return true;
}
bool ff_vive_mf_reset_skip(uint64_t h) { picture_job(h)->s->me.skip=0; return true; }
bool ff_vive_mf_skipped(uint64_t h,uint64_t *skip) { *skip=picture_job(h)->s->me.skip; return true; }

bool ff_vive_mf_next(uint64_t h,uint64_t *partition,uint64_t *skip)
{
    PictureSearch *j = picture_job(h);
    *partition=!!IS_8X8(j->s->c.next_pic.mb_type[j->xy]);
    *skip=j->s->c.next_pic.mbskip_table[j->xy];
    return true;
}

static int16_t *picture_mv(PictureSearch *j, int table, int offset)
{
    MPVEncContext *s=j->s;
    switch(table) {
    case 0: return s->c.cur_pic.motion_val[0][s->c.block_index[0]+offset];
    case 1: return s->p_mv_table[j->xy+offset];
    case 2: return s->b_forw_mv_table[j->xy+offset];
    case 3: return s->b_back_mv_table[j->xy+offset];
    case 4: return s->b_direct_mv_table[j->xy+offset];
    default:return s->c.next_pic.motion_val[0][s->c.block_index[offset]];
    }
}

bool ff_vive_mf_read(uint64_t h,uint64_t table,uint64_t offset,uint64_t *x,uint64_t *y)
{
    int16_t *v=picture_mv(picture_job(h),table,offset);
    *x=v[0];
    *y=v[1];
    return true;
}

bool ff_vive_mf_write(uint64_t h,uint64_t table,uint64_t offset,uint64_t x,uint64_t y)
{
    int16_t *v=picture_mv(picture_job(h),table,offset);
    v[0]=x;
    v[1]=y;
    return true;
}

bool ff_vive_mf_full(uint64_t h,uint64_t ref,uint64_t table,uint64_t scale,uint8_t *preds,size_t len,
                     uint64_t *mx,uint64_t *my,uint64_t *cost)
{
    MPVEncContext *s=picture_job(h)->s;
    int x=0,y=0;
    *cost=ff_epzs_motion_search(s,&x,&y,(int (*)[2])preds,0,ref,
                                table==4 ? s->b_direct_mv_table : s->p_mv_table,scale,0,16);
    *mx=x;
    *my=y;
    return true;
}

bool ff_vive_mf_sub(uint64_t h,uint64_t kind,uint64_t ref,uint64_t vx,uint64_t vy,uint64_t d,
                    uint64_t *mx,uint64_t *my,uint64_t *cost)
{
    MPVEncContext *s=picture_job(h)->s;
    int x=vx,y=vy;
    if (!kind)
        *cost=s->me.sub_motion_search(s,&x,&y,d,0,ref,0,16);
    else if (s->me.sub_flags & FLAG_QPEL)
        *cost=qpel_motion_search(s,&x,&y,d,0,ref,0,16);
    else
        *cost=hpel_motion_search(s,&x,&y,d,0,ref,0,16);
    *mx=x;
    *my=y;
    return true;
}

bool ff_vive_mf_mb(uint64_t h,uint64_t ref,uint64_t x,uint64_t y,uint64_t *cost)
{
    *cost=get_mb_score(picture_job(h)->s,x,y,0,ref,0,16,1);
    return true;
}

bool ff_vive_mf_four(uint64_t h,uint64_t x,uint64_t y,uint64_t shift,uint64_t *cost)
{
    *cost=h263_mv4_search(picture_job(h)->s,x,y,shift);
    return true;
}

bool ff_vive_mf_fields(uint64_t h,uint64_t ref,uint64_t b,uint64_t x,uint64_t y,uint64_t *cost)
{
    MPVEncContext *s=picture_job(h)->s;
    *cost=interlaced_search(s,ref,b?s->b_field_mv_table[ref/2]:s->c.p_field_mv_table,
                            b?s->b_field_select_table[ref/2]:s->p_field_select_table,x,y,0);
    return true;
}

bool ff_vive_mf_bidir(uint64_t h,uint64_t *cost)
{
    PictureSearch *j=picture_job(h);
    *cost=bidir_refine(j->s,j->x,j->y);
    return true;
}

bool ff_vive_mf_moments(uint64_t h,uint64_t *sum,uint64_t *squares)
{
    MPVEncContext *s=picture_job(h)->s;
    const uint8_t *src=s->me.src[0][0];
    *sum=s->mpvencdsp.pix_sum(src,s->c.linesize);
    *squares=s->mpvencdsp.pix_norm1(src,s->c.linesize);
    return true;
}

bool ff_vive_mf_residual(uint64_t h,uint64_t x,uint64_t y,uint64_t *sse)
{
    MPVEncContext *s=picture_job(h)->s;
    const uint8_t *pred=s->me.ref[0][0]+(int)y*s->c.linesize+(int)x;
    *sse=s->me.sse(NULL,s->me.src[0][0],pred,s->c.linesize,16);
    return true;
}

bool ff_vive_mf_intra(uint64_t h,uint64_t mean,uint64_t *cost)
{
    MPVEncContext *s=picture_job(h)->s;
    for (int i=0;i<16;i++)
        memset(s->me.scratchpad+i*s->c.linesize,mean,16);
    *cost=s->me.mb_cmp[0](s,s->me.scratchpad,s->me.src[0][0],s->c.linesize,16);
    return true;
}

bool ff_vive_mf_scene(uint64_t h,uint64_t p,uint64_t i)
{
    picture_job(h)->s->me.scene_change_score += ff_sqrt(p)-ff_sqrt(i);
    return true;
}

bool ff_vive_mf_statistics(uint64_t h,uint64_t which,uint64_t value)
{
    PictureSearch *j=picture_job(h);
    MPVEncContext *s=j->s;
    if (which==0) {
        s->mb_mean[j->xy]=value;
    } else if (which==1) {
        s->mb_var[j->xy]=value;
        s->me.mb_var_sum_temp+=value;
    } else {
        s->mc_mb_var[j->xy]=value;
        s->me.mc_mb_var_sum_temp+=value;
    }
    return true;
}

bool ff_vive_mf_mark(uint64_t h,uint64_t picture,uint64_t type)
{
    PictureSearch *j=picture_job(h);
    if (picture) j->s->c.cur_pic.mb_type[j->xy]=type;
    else j->s->mb_type[j->xy]=type;
    return true;
}

bool ff_vive_mf_basis(uint64_t h,uint64_t block,uint64_t x,uint64_t y,uint64_t fx,uint64_t fy)
{
    MotionEstContext *c=&picture_job(h)->s->me;
    c->co_located_mv[block][0]=x;
    c->co_located_mv[block][1]=y;
    c->direct_basis_mv[block][0]=fx;
    c->direct_basis_mv[block][1]=fy;
    return true;
}

bool ff_vive_mf_partition(uint64_t h,uint64_t part)
{
    picture_job(h)->s->c.mv_type = part ? MV_TYPE_8X8 : MV_TYPE_16X16;
    return true;
}

bool ff_vive_mf_direct_scope(uint64_t h,uint64_t enter,uint64_t xmin,uint64_t xmax,uint64_t ymin,uint64_t ymax)
{
    MotionEstContext *c=&picture_job(h)->s->me;
    if (enter) {
        c->xmin=xmin;
        c->xmax=xmax;
        c->ymin=ymin;
        c->ymax=ymax;
        c->flags|=FLAG_DIRECT;
        c->sub_flags|=FLAG_DIRECT;
    } else {
        c->flags&=~FLAG_DIRECT;
        c->sub_flags&=~FLAG_DIRECT;
    }
    return true;
}

void ff_estimate_p_frame_motion(MPVEncContext *s,int x,int y)
{
    PictureSearch j={s,x,y,y*s->c.mb_stride+x};
    int preds[10][2]={0};
    av_assert0(vive_mpv_me_p_frame((uintptr_t)&j,(uint8_t*)preds,sizeof(preds)));
}

int ff_pre_estimate_p_frame_motion(MPVEncContext *s,int x,int y)
{
    PictureSearch j={s,x,y,y*s->c.mb_stride+x};
    int preds[10][2]={0};
    uint64_t score;
    av_assert0(vive_mpv_me_pre_frame((uintptr_t)&j,(uint8_t*)preds,sizeof(preds),&score));
    return (int)score;
}

void ff_estimate_b_frame_motion(MPVEncContext *s,int x,int y)
{
    PictureSearch j={s,x,y,y*s->c.mb_stride+x};
    int preds[10][2]={0};
    av_assert0(vive_mpv_me_b_frame((uintptr_t)&j,(uint8_t*)preds,sizeof(preds)));
}
