/* SPDX-License-Identifier: LGPL-2.1-or-later */
static SVQ3Context *svq3_start_context(uint64_t job) { return (SVQ3Context *)(uintptr_t)job; }

bool ff_vive_svq3_frame_slots(uint64_t job)
{
    SVQ3Context *s=svq3_start_context(job);
    s->cur_pic=s->frames; s->last_pic=s->frames+1; s->next_pic=s->frames+2;
    return true;
}
bool ff_vive_svq3_new_frame(uint64_t job,uint64_t slot,uint64_t *ok)
{
    SVQ3Frame *p=&svq3_start_context(job)->frames[slot];
    p->f=av_frame_alloc(); *ok=!!p->f; return true;
}
bool ff_vive_svq3_default_context(uint64_t job)
{
    SVQ3Context *s=svq3_start_context(job); AVCodecContext *a=s->avctx;
    ff_h264dsp_init(&s->h264dsp,8,1);
    ff_h264_pred_init(&s->hpc,AV_CODEC_ID_SVQ3,8,1);
    ff_videodsp_init(&s->vdsp,8);
    a->bits_per_raw_sample=8;
    ff_hpeldsp_init(&s->hdsp,a->flags);
    ff_tpeldsp_init(&s->tdsp);
    a->pix_fmt=AV_PIX_FMT_YUVJ420P; a->color_range=AVCOL_RANGE_JPEG;
    s->halfpel_flag=s->thirdpel_flag=1; s->has_watermark=0;
    return true;
}
bool ff_vive_svq3_extra(uint64_t job,uint64_t *ret,uint64_t *w,uint64_t *h)
{
    SVQ3Context *s=svq3_start_context(job); AVCodecContext *a=s->avctx;
    uint64_t found,at;
    if(!vive_svq3_seqh(a->extradata,a->extradata?a->extradata_size:0,&found,&at)) return false;
    *ret=found?svq3_decode_extradata(a,s,at):0;
    *w=a->width; *h=a->height; return true;
}
bool ff_vive_svq3_geometry(uint64_t job,uint64_t w,uint64_t h,uint64_t stride,uint64_t blocks,uint64_t bstride)
{
    SVQ3Context *s=svq3_start_context(job);
    s->mb_width=w;s->mb_height=h;s->mb_stride=stride;s->mb_num=blocks;s->b_stride=bstride;
    s->h_edge_pos=w*16;s->v_edge_pos=h*16;return true;
}
bool ff_vive_svq3_allocate(uint64_t job,uint64_t target,uint64_t count,uint64_t *ok)
{
    SVQ3Context *s=svq3_start_context(job);
    switch(target) {
    case 0: s->mb_type_buf=av_calloc(count,sizeof(*s->mb_type_buf)); *ok=!!s->mb_type_buf; break;
    case 1: s->motion_val_buf=av_calloc(count,sizeof(*s->motion_val_buf)); *ok=!!s->motion_val_buf; break;
    case 2: s->intra4x4_pred_mode=av_mallocz(count); *ok=!!s->intra4x4_pred_mode; break;
    default: s->mb2br_xy=av_calloc(count,sizeof(*s->mb2br_xy)); *ok=!!s->mb2br_xy;
    }
    return true;
}
bool ff_vive_svq3_map_picture(uint64_t job,uint64_t slot,uint64_t type,uint64_t f,uint64_t b)
{
    SVQ3Context *s=svq3_start_context(job);SVQ3Frame *p=s->frames+slot;
    p->mb_type=s->mb_type_buf+type;p->motion_val[0]=s->motion_val_buf+f;p->motion_val[1]=s->motion_val_buf+b;
    return true;
}
bool ff_vive_svq3_init_tables(uint64_t job)
{
    SVQ3Context *s=svq3_start_context(job);
    return vive_svq3_row_layout((uint8_t*)s->mb2br_xy,4ULL*s->mb_stride*(s->mb_height+1),
               s->mb_width,s->mb_height,s->mb_stride,HAVE_BIGENDIAN) &&
           vive_svq3_dequant((uint8_t*)s->dequant4_coeff,sizeof(s->dequant4_coeff),HAVE_BIGENDIAN);
}
bool ff_vive_svq3_release_frame(uint64_t job,uint64_t i)
{
    av_frame_free(&svq3_start_context(job)->frames[i].f);return true;
}
bool ff_vive_svq3_release_buffer(uint64_t job,uint64_t i)
{
    SVQ3Context *s=svq3_start_context(job);
    switch(i) {
    case 0: av_freep(&s->motion_val_buf);break;
    case 1: av_freep(&s->mb_type_buf);break;
    case 2: av_freep(&s->slice_buf);break;
    case 3: av_freep(&s->intra4x4_pred_mode);break;
    case 4: av_freep(&s->edge_emu_buffer);break;
    default: av_freep(&s->mb2br_xy);
    }
    return true;
}
static av_cold int svq3_decode_init(AVCodecContext *avctx)
{
    SVQ3Context *s=avctx->priv_data;uint64_t ret;
    s->avctx=avctx;
    av_assert0(vive_svq3_start((uintptr_t)s,AVERROR(ENOMEM),&ret));return ret;
}
static av_cold int svq3_decode_end(AVCodecContext *avctx)
{
    av_assert0(vive_svq3_end((uintptr_t)avctx->priv_data));return 0;
}
