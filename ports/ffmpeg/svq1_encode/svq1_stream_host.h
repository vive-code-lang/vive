/* SPDX-License-Identifier: LGPL-2.1-or-later */
static SVQ1EncContext *svq1_encoder(uint64_t token) { return (SVQ1EncContext *)(uintptr_t)token; }
bool ff_vive_svq1_dimensions_error(uint64_t h)
{
    av_log(svq1_encoder(h)->avctx,AV_LOG_ERROR,"Dimensions too large, maximum is 4095x4095\n");return true;
}
bool ff_vive_svq1_me_init(uint64_t h,uint64_t *ret)
{
    SVQ1EncContext *s=svq1_encoder(h);
    ff_hpeldsp_init(&s->m.c.hdsp,s->avctx->flags);
    ff_me_cmp_init(&s->mecc,s->avctx);
    int rc=ff_me_init(&s->m.me,s->avctx,&s->mecc,0);*ret=rc;
    if(rc>=0)ff_mpegvideoencdsp_init(&s->m.mpvencdsp,s->avctx);
    return true;
}
bool ff_vive_svq1_pictures(uint64_t h,uint64_t *ok)
{
    SVQ1EncContext *s=svq1_encoder(h);s->current_picture=av_frame_alloc();s->last_picture=av_frame_alloc();
    *ok=s->current_picture&&s->last_picture;return true;
}
bool ff_vive_svq1_picture_buffer(uint64_t h,uint64_t n,uint64_t *ret)
{
    SVQ1EncContext *s=svq1_encoder(h);*ret=ff_encode_alloc_frame(s->avctx,n?s->last_picture:s->current_picture);return true;
}
bool ff_vive_svq1_scratch(uint64_t h,uint64_t *ok)
{
    SVQ1EncContext *s=svq1_encoder(h);s->scratchbuf=av_malloc_array(s->current_picture->linesize[0],48);*ok=!!s->scratchbuf;return true;
}
bool ff_vive_svq1_layout(uint64_t h,uint64_t width,uint64_t height,uint64_t bw,uint64_t bh)
{
    SVQ1EncContext *s=svq1_encoder(h);s->frame_width=width;s->frame_height=height;
    s->y_block_width=bw;s->y_block_height=bh;s->m.c.avctx=s->avctx;return true;
}
bool ff_vive_svq1_motion_buffers(uint64_t h,uint64_t p,uint64_t small,uint64_t large,uint64_t *ok)
{
    SVQ1EncContext *s=svq1_encoder(h);
    s->motion_val8[p]=av_calloc(small,sizeof(*s->motion_val8[p]));
    s->motion_val16[p]=av_calloc(large,sizeof(*s->motion_val16[p]));
    *ok=s->motion_val8[p]&&s->motion_val16[p];return true;
}
bool ff_vive_svq1_work_buffers(uint64_t h,uint64_t words,uint64_t bytes,uint64_t *ok)
{
    SVQ1EncContext *s=svq1_encoder(h);
    s->m.c.picture_structure=PICT_FRAME;
    s->m.me.temp=s->m.me.scratchpad=av_mallocz(bytes);
    s->mb_type=av_calloc(words,sizeof(*s->mb_type));s->dummy=av_calloc(words,sizeof(*s->dummy));
    s->m.new_pic=av_frame_alloc();*ok=s->m.me.scratchpad&&s->mb_type&&s->dummy&&s->m.new_pic;return true;
}
bool ff_vive_svq1_complete_start(uint64_t h,uint64_t *ret)
{
    SVQ1EncContext *s=svq1_encoder(h);AVCodecContext *a=s->avctx;
    s->m.me.mv_penalty=ff_h263_get_mv_penalty();
    const char *ident=a->flags&AV_CODEC_FLAG_BITEXACT?"Lavc":LIBAVCODEC_IDENT;
    size_t length=strlen(ident);
    a->extradata=av_malloc(length+8);
    if(!a->extradata){*ret=AVERROR(ENOMEM);return true;}
    if(!vive_svq1_ident((const uint8_t*)ident,length,a->extradata,length+8))return false;
    a->extradata_size=length+8;*ret=0;return true;
}
bool ff_vive_svq1_report(uint64_t h)
{
    SVQ1EncContext *s=svq1_encoder(h);AVCodecContext *a=s->avctx;
    av_log(a,AV_LOG_DEBUG,"RD: %f\n",s->rd_total/(double)(a->width*a->height*a->frame_num));return true;
}
bool ff_vive_svq1_free_base(uint64_t h,uint64_t slot)
{
    SVQ1EncContext *s=svq1_encoder(h);
    switch(slot){
    case 0: av_freep(&s->m.me.scratchpad);break;case 1: av_freep(&s->mb_type);break;
    case 2: av_freep(&s->dummy);break;default: av_freep(&s->scratchbuf);
    }return true;
}
bool ff_vive_svq1_free_motion(uint64_t h,uint64_t p)
{
    SVQ1EncContext *s=svq1_encoder(h);av_freep(&s->motion_val8[p]);av_freep(&s->motion_val16[p]);return true;
}
bool ff_vive_svq1_free_picture(uint64_t h,uint64_t n)
{
    SVQ1EncContext *s=svq1_encoder(h);
    av_frame_free(n==0?&s->current_picture:n==1?&s->last_picture:&s->m.new_pic);return true;
}
typedef struct SVQ1Output {
    SVQ1EncContext *s;
    const AVFrame *input;
    AVPacket *pkt;
    int *got;
    PutBitContext bits;
} SVQ1Output;
static SVQ1Output *svq1_output(uint64_t id) { return (SVQ1Output *)(uintptr_t)id; }
bool ff_vive_svq1_packet_buffer(uint64_t id,uint64_t capacity,uint64_t *ret)
{
    SVQ1Output *o=svq1_output(id);*ret=ff_alloc_packet(o->s->avctx,o->pkt,capacity);return true;
}
bool ff_vive_svq1_select_picture(uint64_t id,uint64_t inter)
{
    SVQ1Output *o=svq1_output(id);SVQ1EncContext *s=o->s;
    FFSWAP(AVFrame*,s->current_picture,s->last_picture);
    s->pict_type=inter?AV_PICTURE_TYPE_P:AV_PICTURE_TYPE_I;s->quality=o->input->quality;
    ff_encode_add_stats_side_data(o->pkt,s->quality,NULL,0,s->pict_type);return true;
}
bool ff_vive_svq1_begin_packet(uint64_t id)
{
    SVQ1Output *o=svq1_output(id);init_put_bits(&o->bits,o->pkt->data,o->pkt->size);return true;
}
bool ff_vive_svq1_put_field(uint64_t id,uint64_t bits,uint64_t value)
{put_bits(&svq1_output(id)->bits,bits,value);return true;}
bool ff_vive_svq1_plane(uint64_t id,uint64_t p,uint64_t w,uint64_t h,uint64_t *result)
{
    SVQ1Output *o=svq1_output(id);SVQ1EncContext *s=o->s;
    *result=svq1_encode_plane(s,p,&o->bits,o->input->data[p],s->last_picture->data[p],s->current_picture->data[p],
                              w,h,o->input->linesize[p],s->current_picture->linesize[p]);
    emms_c();return true;
}
bool ff_vive_svq1_bits_used(uint64_t id,uint64_t *bits) {*bits=put_bits_count(&svq1_output(id)->bits);return true;}
bool ff_vive_svq1_complete_packet(uint64_t id,uint64_t key)
{
    SVQ1Output *o=svq1_output(id);flush_put_bits(&o->bits);o->pkt->size=put_bytes_output(&o->bits);
    if(key)o->pkt->flags|=AV_PKT_FLAG_KEY;
    *o->got=1;return true;
}

static av_cold int svq1_encode_init(AVCodecContext *a)
{
    SVQ1EncContext *s=a->priv_data;uint64_t ret;s->avctx=a;
    av_assert0(vive_svq1_start((uintptr_t)s,a->width,a->height,AVERROR(EINVAL),AVERROR(ENOMEM),&ret));return (int)ret;
}
static av_cold int svq1_encode_end(AVCodecContext *a)
{
    av_assert0(vive_svq1_end((uintptr_t)a->priv_data,a->frame_num));return 0;
}
static int svq1_encode_frame(AVCodecContext *a,AVPacket *pkt,const AVFrame *input,int *got)
{
    SVQ1EncContext *s=a->priv_data;SVQ1Output out={.s=s,.input=input,.pkt=pkt,.got=got};uint64_t ret;
    av_assert0(vive_svq1_encode((uintptr_t)&out,s->frame_width,s->frame_height,s->y_block_width,s->y_block_height,
               a->frame_num,a->gop_size,MAX_MB_BYTES,FF_INPUT_BUFFER_MIN_SIZE,&ret));return (int)ret;
}
