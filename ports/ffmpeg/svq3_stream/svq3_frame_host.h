/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct SVQ3Packet {
    AVCodecContext *a;
    SVQ3Context *s;
    AVFrame *out;
    int *got;
    AVPacket *pkt;
} SVQ3Packet;

static SVQ3Packet *svq3_job(uint64_t job) { return (SVQ3Packet *)(uintptr_t)job; }

bool ff_vive_svq3_refs(uint64_t job,uint64_t *last,uint64_t *next)
{
    SVQ3Context *s=svq3_job(job)->s;
    *last=!!s->last_pic->f->data[0];*next=!!s->next_pic->f->data[0];return true;
}
bool ff_vive_svq3_move_pending(uint64_t job)
{
    SVQ3Packet *j=svq3_job(job);
    av_frame_move_ref(j->out,j->s->next_pic->f);*j->got=1;return true;
}
bool ff_vive_svq3_position(uint64_t job,uint64_t x,uint64_t y,uint64_t at)
{
    SVQ3Context *s=svq3_job(job)->s;s->mb_x=x;s->mb_y=y;s->mb_xy=at;return true;
}
bool ff_vive_svq3_packet_bits(uint64_t job,uint64_t *ret)
{
    SVQ3Packet *j=svq3_job(job);*ret=init_get_bits8(&j->s->gb,j->pkt->data,j->pkt->size);return true;
}
bool ff_vive_svq3_slice(uint64_t job,uint64_t *ret,uint64_t *kind,uint64_t *num)
{
    SVQ3Packet *j=svq3_job(job);*ret=svq3_decode_slice_header(j->a);
    *kind=j->s->slice_type;*num=j->s->slice_num;return true;
}
bool ff_vive_svq3_picture_type(uint64_t job,uint64_t kind) { svq3_job(job)->s->pict_type=kind;return true; }
bool ff_vive_svq3_swap_references(uint64_t job)
{
    SVQ3Context *s=svq3_job(job)->s;FFSWAP(SVQ3Frame*,s->next_pic,s->last_pic);return true;
}
static int svq3_frame_buffer(SVQ3Packet *j,SVQ3Frame *p)
{
    SVQ3Context *s=j->s;
    int ret=ff_get_buffer(j->a,p->f,s->pict_type!=AV_PICTURE_TYPE_B?AV_GET_BUFFER_FLAG_REF:0);
    if(ret<0)return ret;
    if(!s->edge_emu_buffer) {
        s->edge_emu_buffer=av_calloc(p->f->linesize[0],17);
        if(!s->edge_emu_buffer)return AVERROR(ENOMEM);
    }
    return 0;
}
bool ff_vive_svq3_prepare_picture(uint64_t job,uint64_t kind,uint64_t *ret)
{
    SVQ3Packet *j=svq3_job(job);SVQ3Context *s=j->s;AVFrame *f=s->cur_pic->f;
    av_frame_unref(f);f->pict_type=kind;
    if(kind==AV_PICTURE_TYPE_I) f->flags|=AV_FRAME_FLAG_KEY;else f->flags&=~AV_FRAME_FLAG_KEY;
    int result=svq3_frame_buffer(j,s->cur_pic);*ret=result;
    if(result<0)return true;
    return vive_svq3_offsets((uint8_t*)s->block_offset,sizeof(s->block_offset),f->linesize[0],f->linesize[1],HAVE_BIGENDIAN);
}
bool ff_vive_svq3_dummy(uint64_t job,uint64_t which,uint64_t *result)
{
    SVQ3Packet *j=svq3_job(job);
    SVQ3Frame *p=which==1?j->s->last_pic:j->s->next_pic;
    av_log(j->a,AV_LOG_ERROR,"Missing reference frame.\n");
    av_frame_unref(p->f);
    int ret=svq3_frame_buffer(j,p);*result=ret;
    if(ret<0)return true;
    for(int c=0;c<3;c++) {
        size_t rows=c?j->a->height/2:j->a->height;
        if(!vive_svq3_blank(p->f->data[c],rows*p->f->linesize[c],c?128:0))return false;
    }
    return true;
}
bool ff_vive_svq3_picture_info(uint64_t job)
{
    SVQ3Packet *j=svq3_job(job);SVQ3Context *s=j->s;
    if(j->a->debug & FF_DEBUG_PICT_INFO)
        av_log(j->a,AV_LOG_DEBUG,"%c hpel:%d, tpel:%d aqp:%d qp:%d, slice_num:%02X\n",
               av_get_picture_type_char(s->pict_type),s->halfpel_flag,s->thirdpel_flag,s->adaptive_quant,s->qscale,s->slice_num);
    return true;
}
bool ff_vive_svq3_previous(uint64_t job,uint64_t *cur,uint64_t *prev,uint64_t *delta)
{
    SVQ3Context *s=svq3_job(job)->s;*cur=s->frame_num;*prev=s->prev_frame_num;*delta=s->prev_frame_num_offset;return true;
}
bool ff_vive_svq3_offsets(uint64_t job,uint64_t b,uint64_t cur,uint64_t prev,uint64_t delta)
{
    SVQ3Context *s=svq3_job(job)->s;
    if(b)s->frame_num_offset=delta;
    else {s->prev_frame_num=prev;s->frame_num=cur;s->prev_frame_num_offset=delta;}
    return true;
}
bool ff_vive_svq3_bad_number(uint64_t job)
{
    av_log(svq3_job(job)->a,AV_LOG_ERROR,"error in B-frame picture id\n");return true;
}
bool ff_vive_svq3_ref_cache(uint64_t job)
{
    SVQ3Context *s=svq3_job(job)->s;
    return vive_svq3_references((uint8_t*)s->ref_cache,sizeof(s->ref_cache),(uint8_t)PART_NOT_AVAILABLE);
}
bool ff_vive_svq3_tail(uint64_t job,uint64_t *left,uint64_t *at,uint64_t *bits,uint64_t *kind)
{
    GetBitContext *gb=&svq3_job(job)->s->gb_slice;int n=get_bits_left(gb);
    *kind=svq3_job(job)->s->slice_type;*left=n;*at=get_bits_count(gb);*bits=n<=7&&(*at&7)&& (n&7)?show_bits(gb,n&7):0;
    return true;
}
bool ff_vive_svq3_type_warning(uint64_t job)
{
    avpriv_request_sample(svq3_job(job)->a,"non constant slice type");return true;
}
bool ff_vive_svq3_mb_type(uint64_t job,uint64_t *raw)
{
    GetBitContext *gb=&svq3_job(job)->s->gb_slice;
    uint8_t state[24]={0};vive_ff_load_bits(state,gb);
    if(!vive_svq3_mb_type_code(gb->buffer,svq3_reader_span(gb),state,sizeof(state),raw))return false;
    vive_ff_store_bits(gb,state);return true;
}
bool ff_vive_svq3_mb(uint64_t job,uint64_t kind,uint64_t *ret,uint64_t *coded)
{
    SVQ3Context *s=svq3_job(job)->s;*ret=svq3_decode_mb(s,kind);*coded=s->cbp;return true;
}
bool ff_vive_svq3_reconstruct(uint64_t job) { hl_decode_mb(svq3_job(job)->s);return true; }
bool ff_vive_svq3_save_type(uint64_t job,uint64_t value)
{
    SVQ3Context *s=svq3_job(job)->s;s->cur_pic->mb_type[s->mb_xy]=(uint32_t)value;return true;
}
bool ff_vive_svq3_bad_mb(uint64_t job)
{
    SVQ3Packet *j=svq3_job(job);
    av_log(j->a,AV_LOG_ERROR,"error while decoding MB %d %d\n",j->s->mb_x,j->s->mb_y);return true;
}
bool ff_vive_svq3_band(uint64_t job,uint64_t y)
{
    SVQ3Packet *j=svq3_job(job);SVQ3Context *s=j->s;
    ff_draw_horiz_band(j->a,s->cur_pic->f,s->last_pic->f->data[0]?s->last_pic->f:NULL,
                       16*y,16,PICT_FRAME,0,s->low_delay);return true;
}
bool ff_vive_svq3_used_bits(uint64_t job,uint64_t *bits)
{
    *bits=get_bits_count(&svq3_job(job)->s->gb_slice);return true;
}
bool ff_vive_svq3_bad_tail(uint64_t job,uint64_t left)
{
    AVCodecContext *a=svq3_job(job)->a;av_log(a,AV_LOG_ERROR,"frame num %"PRId64" left %d\n",a->frame_num,(int)left);return true;
}
bool ff_vive_svq3_output(uint64_t job,uint64_t picture,uint64_t *ret)
{
    SVQ3Packet *j=svq3_job(job);*ret=av_frame_ref(j->out,picture?j->s->last_pic->f:j->s->cur_pic->f);return true;
}
bool ff_vive_svq3_got(uint64_t job) { *svq3_job(job)->got=1;return true; }
bool ff_vive_svq3_finish_picture(uint64_t job,uint64_t b)
{
    SVQ3Context *s=svq3_job(job)->s;
    if(b)av_frame_unref(s->cur_pic->f);else FFSWAP(SVQ3Frame*,s->cur_pic,s->next_pic);
    return true;
}
static int svq3_decode_frame(AVCodecContext *avctx, AVFrame *out, int *got_frame, AVPacket *packet)
{
    SVQ3Context *s=avctx->priv_data;
    SVQ3Packet j={avctx,s,out,got_frame,packet};
    uint64_t ret;
    av_assert0(vive_svq3_frame((uintptr_t)&j,packet->size,s->mb_width,s->mb_height,s->mb_stride,s->low_delay,
               avctx->skip_frame,AVDISCARD_NONREF,AVDISCARD_NONKEY,AVDISCARD_ALL,AVERROR_INVALIDDATA,&ret));
    return (int)ret;
}
