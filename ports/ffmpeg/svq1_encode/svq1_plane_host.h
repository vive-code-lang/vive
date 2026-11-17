/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct SVQ1Plane {
    SVQ1EncContext *s;
    PutBitContext *out;
    uint8_t *ref_plane, *dst_plane, *src;
    int plane, stride;
    uint8_t *ref, *dst, *block;
    int16_t *motion;
    uint8_t reordered[2][6][7*32];
    int count[2][6];
} SVQ1Plane;
static SVQ1Plane *svq1_plane_job(uint64_t job) { return (SVQ1Plane *)(uintptr_t)job; }
bool ff_vive_svq1_me_setup(uint64_t h,uint64_t w,uint64_t height,uint64_t bw,uint64_t bh,uint64_t ms,uint64_t bs,uint64_t q,uint64_t l2)
{
    SVQ1Plane *j=svq1_plane_job(h); SVQ1EncContext *s=j->s; MpegEncContext *c=&s->m.c;
    c->last_pic.data[0]=j->ref_plane;c->last_pic.linesize[0]=s->m.new_pic->linesize[0]=c->cur_pic.linesize[0]=c->linesize=j->stride;
    c->width=w;c->height=height;c->mb_width=bw;c->mb_height=bh;c->mb_stride=ms;c->b8_stride=bs;
    s->m.f_code=1;c->pict_type=s->pict_type;s->m.me.scene_change_score=0;
    s->m.lambda=s->quality;c->qscale=q;s->m.lambda2=l2;s->m.mb_type=s->mb_type;
    s->m.mb_mean=(uint8_t*)s->dummy;s->m.mb_var=(uint16_t*)s->dummy;s->m.mc_mb_var=(uint16_t*)s->dummy;c->cur_pic.mb_type=s->dummy;
    c->cur_pic.motion_val[0]=s->motion_val8[j->plane]+2;s->m.p_mv_table=s->motion_val16[j->plane]+ms+1;
    ff_me_init_pic(&s->m);s->m.me.dia_size=s->avctx->dia_size;c->first_slice_line=1;
    return true;
}
bool ff_vive_svq1_me_row(uint64_t h,uint64_t y)
{
    SVQ1Plane *j=svq1_plane_job(h);j->s->m.new_pic->data[0]=(uint8_t*)((uintptr_t)j->src-y*16*j->stride);j->s->m.c.mb_y=y;return true;
}
bool ff_vive_svq1_estimate(uint64_t h,uint64_t x,uint64_t y)
{ ff_estimate_p_frame_motion(&svq1_plane_job(h)->s->m,x,y);return true; }
bool ff_vive_svq1_me_finish(uint64_t h)
{
    MPVEncContext *m=&svq1_plane_job(h)->s->m;
    ff_fix_long_p_mvs(m,CANDIDATE_MB_TYPE_INTRA);
    ff_fix_long_mvs(m,NULL,0,m->p_mv_table,m->f_code,CANDIDATE_MB_TYPE_INTER,0);return true;
}
bool ff_vive_svq1_plane_row(uint64_t h,uint64_t y,uint64_t first)
{
    MpegEncContext *c=&svq1_plane_job(h)->s->m.c;c->mb_y=y;c->first_slice_line=first;return true;
}
bool ff_vive_svq1_plane_mb(uint64_t h,uint64_t x,uint64_t y,uint64_t base)
{
    SVQ1Plane *j=svq1_plane_job(h);MpegEncContext *c=&j->s->m.c;
    c->mb_x=x;c->block_index[0]=base;c->block_index[1]=base+1;
    c->block_index[2]=base+c->b8_stride;c->block_index[3]=base+c->b8_stride+1;
    j->ref=j->ref_plane+(16*y*j->stride+16*x);j->dst=j->dst_plane+(16*y*j->stride+16*x);j->block=j->src+16*x;
    return true;
}
bool ff_vive_svq1_space(uint64_t h,uint64_t *n) { *n=put_bytes_left(svq1_plane_job(h)->out,0);return true; }
bool ff_vive_svq1_no_space(uint64_t h) { av_log(svq1_plane_job(h)->s->avctx,AV_LOG_ERROR,"encoded frame too large\n");return true;}
bool ff_vive_svq1_candidates(uint64_t h,uint64_t *intra,uint64_t *inter)
{
    MPVEncContext *m=&svq1_plane_job(h)->s->m;unsigned t=m->mb_type[m->c.mb_x+m->c.mb_y*m->c.mb_stride];
    *intra=!!(t&CANDIDATE_MB_TYPE_INTRA);*inter=!!(t&CANDIDATE_MB_TYPE_INTER);return true;
}
bool ff_vive_svq1_begin_writer(uint64_t h,uint64_t cand)
{
    SVQ1Plane *j=svq1_plane_job(h);for(int i=0;i<6;i++)init_put_bits(&j->s->reorder_pb[i],j->reordered[cand][i],sizeof(j->reordered[cand][i]));return true;
}
bool ff_vive_svq1_mode(uint64_t h,uint64_t cand,uint64_t w,uint64_t code)
{ put_bits(&svq1_plane_job(h)->s->reorder_pb[5],w,code);return true; }
bool ff_vive_svq1_vq(uint64_t h,uint64_t intra,uint64_t lambda,uint64_t *cost)
{
    SVQ1Plane *j=svq1_plane_job(h);
    uint8_t *ref=intra?j->block:j->s->scratchbuf+16*j->stride;
    uint8_t *dst=intra?j->s->scratchbuf:j->dst;
    *cost=encode_block(j->s,j->block,ref,dst,j->stride,5,64,lambda,intra);return true;
}
bool ff_vive_svq1_end_writer(uint64_t h,uint64_t cand)
{
    SVQ1Plane *j=svq1_plane_job(h);
    for(int i=0;i<6;i++){j->count[cand][i]=put_bits_count(&j->s->reorder_pb[i]);flush_put_bits(&j->s->reorder_pb[i]);}
    return true;
}
bool ff_vive_svq1_motion(uint64_t h,uint64_t *x,uint64_t *y,uint64_t *px,uint64_t *py)
{
    SVQ1Plane *j=svq1_plane_job(h);int a,b;
    j->motion=ff_h263_pred_motion(&j->s->m.c,0,0,&a,&b);*x=j->motion[0];*y=j->motion[1];*px=a;*py=b;return true;
}
bool ff_vive_svq1_motion_bits(uint64_t h,uint64_t dx,uint64_t dy,uint64_t *n)
{
    PutBitContext *b=&svq1_plane_job(h)->s->reorder_pb[5];
    ff_h263_encode_motion(b,(int)dx,1);ff_h263_encode_motion(b,(int)dy,1);*n=put_bits_count(b);return true;
}
bool ff_vive_svq1_interpolate(uint64_t h,uint64_t x,uint64_t y,uint64_t phase)
{
    SVQ1Plane *j=svq1_plane_job(h);
    j->s->m.c.hdsp.put_pixels_tab[0][phase](j->s->scratchbuf+16*j->stride,j->ref+(ptrdiff_t)x+(ptrdiff_t)y*j->stride,j->stride,16);return true;
}
bool ff_vive_svq1_square_error(uint64_t h,uint64_t *v)
{
    SVQ1Plane *j=svq1_plane_job(h);*v=j->s->mecc.sse[0](NULL,j->block,j->ref,j->stride,16);return true;
}
bool ff_vive_svq1_clear_motion(uint64_t h)
{
    SVQ1Plane *j=svq1_plane_job(h);
    memset(j->motion,0,4*sizeof(*j->motion));memset(j->motion+2*j->s->m.c.b8_stride,0,4*sizeof(*j->motion));return true;
}
bool ff_vive_svq1_skip(uint64_t h)
{
    SVQ1Plane *j=svq1_plane_job(h);j->s->m.c.hdsp.put_pixels_tab[0][0](j->dst,j->ref,j->stride,16);
    put_bits(j->out,SVQ1_BLOCK_SKIP_LEN,SVQ1_BLOCK_SKIP_CODE);return true;
}
bool ff_vive_svq1_finish_block(uint64_t h,uint64_t best,uint64_t score)
{
    SVQ1Plane *j=svq1_plane_job(h);j->s->rd_total+=(int64_t)score;
    if(best!=2)for(int i=5;i>=0;--i)ff_copy_bits(j->out,j->reordered[best][i],j->count[best][i]);
    if(best==0)j->s->m.c.hdsp.put_pixels_tab[0][0](j->dst,j->s->scratchbuf,j->stride,16);
    return true;
}

static int svq1_encode_plane(SVQ1EncContext *s,int plane,PutBitContext *out,const uint8_t *source,
                             uint8_t *ref,uint8_t *dst,int w,int h,int ss,int stride)
{
    SVQ1Plane job={.s=s,.out=out,.ref_plane=ref,.dst_plane=dst,.plane=plane,.stride=stride,.src=s->scratchbuf+32*stride};
    ptrdiff_t delta=h?(ptrdiff_t)(h-1)*ss:0, low=FFMIN(delta,0);
    uint64_t ret;
    av_assert0(vive_svq1_plane((uintptr_t)&job,source+low,FFABS(delta)+(size_t)w,job.src,16*(size_t)stride,
               -low,ss,stride,w,h,s->pict_type==AV_PICTURE_TYPE_P,s->quality,&ret));
    return (int)ret;
}
