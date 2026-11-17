/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_MXF_INSPECT_LOCAL
#include VIVE_MXF_INSPECT_LOCAL
#else
#include "mxf_inspect.h"
#endif
#include "vive_ff_bitstream_state.h"

typedef struct MXFInspect {
    AVFormatContext *format;
    AVStream *stream;
    AVPacket *packet;
} MXFInspect;

static MXFInspect *mxfi_job(uint64_t job) { return (MXFInspect *)(uintptr_t)job; }
static MXFStreamContext *mxfi_sc(uint64_t job) { return mxfi_job(job)->stream->priv_data; }
static AVCodecParameters *mxfi_par(uint64_t job) { return mxfi_job(job)->stream->codecpar; }
bool ff_vive_mxfi_aspect(uint64_t job,uint64_t num,uint64_t den,uint64_t limit)
{
    AVRational *a=&mxfi_sc(job)->aspect_ratio;
    av_reduce(&a->num,&a->den,(int32_t)num,(int32_t)den,limit);
    return true;
}
bool ff_vive_mxfi_geometry(uint64_t job,uint64_t *width,uint64_t *height)
{ *width=mxfi_par(job)->width; *height=mxfi_par(job)->height; return true; }
bool ff_vive_mxfi_mpeg_state(uint64_t job,uint64_t *profile,uint64_t *level,uint64_t *closed,uint64_t *sequence)
{
    AVCodecParameters *p=mxfi_par(job); MXFStreamContext *sc=mxfi_sc(job);
    *profile=p->profile; *level=p->level; *closed=sc->closed_gop; *sequence=sc->seq_closed_gop; return true;
}
bool ff_vive_mxfi_mpeg_sequence(uint64_t job,uint64_t profile,uint64_t level,uint64_t delay)
{ mxfi_par(job)->profile=profile; mxfi_par(job)->level=level; mxfi_sc(job)->low_delay=delay; return true; }
bool ff_vive_mxfi_mpeg_picture(uint64_t job,uint64_t fields,uint64_t dominance)
{ MXFStreamContext *sc=mxfi_sc(job); sc->interlaced=fields; if (fields) sc->field_dominance=dominance; return true; }
bool ff_vive_mxfi_mpeg_gop(uint64_t job,uint64_t sequence,uint64_t closed)
{ MXFStreamContext *sc=mxfi_sc(job); sc->seq_closed_gop=sequence; sc->closed_gop=closed; return true; }
bool ff_vive_mxfi_mpeg_ordering(uint64_t job) { mxfi_sc(job)->temporal_reordering=-1; return true; }
bool ff_vive_mxfi_fields(uint64_t job,uint64_t fields) { mxfi_sc(job)->interlaced=fields; return true; }
bool ff_vive_mxfi_profile(uint64_t job,uint64_t profile,uint64_t level,uint64_t has_level)
{ mxfi_par(job)->profile=profile; if (has_level) mxfi_par(job)->level=level; return true; }
bool ff_vive_mxfi_avc_label(uint64_t i,uint64_t *size,uint64_t *profile,uint64_t *fields,uint64_t *intra)
{
    *size=mxf_h264_codec_uls[i].frame_size; *profile=mxf_h264_codec_uls[i].profile;
    *fields=mxf_h264_codec_uls[i].interlaced; *intra=mxf_h264_codec_uls[i].intra_only; return true;
}
bool ff_vive_mxfi_sps(uint64_t job,uint64_t offset,uint64_t n,uint64_t *valid,uint64_t *fields,uint64_t *sar)
{
    const uint8_t *src=mxfi_job(job)->packet->data+offset;
    uint8_t *scratch=av_malloc(n+AV_INPUT_BUFFER_PADDING_SIZE);
    *valid=*fields=*sar=0;
    if (scratch) {
        bool ok=vive_mxfi_sps(src,n,scratch,n+AV_INPUT_BUFFER_PADDING_SIZE,AV_INPUT_BUFFER_PADDING_SIZE,UNCHECKED_BITSTREAM_READER,valid,fields,sar);
        av_free(scratch);
        return ok;
    }
    return true;
}
bool ff_vive_mxfi_slice(uint64_t job,uint64_t offset,uint64_t *kind)
{
    AVPacket *pkt=mxfi_job(job)->packet;
    int n=pkt->size-offset;
    GetBitContext gb;
    init_get_bits8(&gb,pkt->data+offset,n);
    uint8_t layout[24]={0};
    vive_ff_load_bits(layout,&gb);
    return vive_mxfi_slice(pkt->data+offset,(size_t)n+AV_INPUT_BUFFER_PADDING_SIZE,layout,sizeof(layout),kind);
}
bool ff_vive_mxfi_ffv1_fields(uint64_t job,uint64_t *order,uint64_t *w,uint64_t *h,uint64_t *sn,uint64_t *sd,uint64_t *rgb)
{
    AVCodecParameters *p=mxfi_par(job); *order=p->field_order; *w=p->width; *h=p->height;
    *sn=p->sample_aspect_ratio.num; *sd=p->sample_aspect_ratio.den;
    *rgb=!!(av_pix_fmt_desc_get(p->format)->flags&AV_PIX_FMT_FLAG_RGB); return true;
}
bool ff_vive_mxfi_ffv1_finish(uint64_t job,uint64_t v,uint64_t micro,uint64_t has_micro,uint64_t ordered,uint64_t dominance,uint64_t num,uint64_t den,uint64_t rgba)
{
    MXFStreamContext *sc=mxfi_sc(job); sc->codec_ul=&mxf_ffv1_codec_uls[v]; sc->sub_descriptor=FFV1SubDescriptor;
    if (has_micro) sc->micro_version=micro;
    if (ordered) { sc->interlaced=1; sc->field_dominance=dominance; }
    if (rgba) sc->picture_descriptor_key=&mxf_rgba_descriptor_key;
    return ff_vive_mxfi_aspect(job,num,den,INT_MAX);
}
static int mxfi_prores(AVFormatContext *s,AVStream *st,AVPacket *pkt)
{
    MXFContext *m=s->priv_data; MXFStreamContext *sc=st->priv_data; uint64_t status,index;
    av_assert0(vive_mxfi_prores(m->header_written,st->codecpar->profile,&status,&index));
    if (index) { sc->codec_ul=&mxf_prores_codec_uls[index-1].codec_ul; sc->frame_size=pkt->size; }
    return status;
}
static int mxfi_dnxhd(AVFormatContext *s,AVStream *st,AVPacket *pkt)
{
    MXFContext *m=s->priv_data; MXFStreamContext *sc=st->priv_data; uint64_t status,cid,index,ratio,rgba;
    av_assert0(vive_mxfi_dnxhd(pkt->data,(size_t)pkt->size+AV_INPUT_BUFFER_PADDING_SIZE,pkt->size,m->header_written,
        (const uint8_t *)mxf_dnxhd_codec_uls,sizeof(mxf_dnxhd_codec_uls),sizeof(mxf_dnxhd_codec_uls[0]),HAVE_BIGENDIAN,&status,&cid,&index,&ratio,&rgba));
    if (!m->header_written && pkt->size>=43) sc->cid=cid;
    if (index) {
        sc->codec_ul=&mxf_dnxhd_codec_uls[index-1].codec_ul; sc->interlaced=mxf_dnxhd_codec_uls[index-1].interlaced;
        if (ratio) av_reduce(&sc->aspect_ratio.num,&sc->aspect_ratio.den,st->codecpar->width,st->codecpar->height,INT_MAX);
        else sc->aspect_ratio=(AVRational){16,9};
        sc->frame_size=pkt->size;
        if (rgba) sc->picture_descriptor_key=&mxf_rgba_descriptor_key;
    }
    return status;
}
static int mxfi_dv(AVFormatContext *s,AVStream *st,AVPacket *pkt)
{
    MXFContext *m=s->priv_data; MXFStreamContext *sc=st->priv_data; uint64_t status,index,wide,fields,warn;
    av_assert0(vive_mxfi_dv(pkt->data,pkt->size,m->header_written,&status,&index,&wide,&fields,&warn));
    if (index) {
        if (warn) av_log(s,AV_LOG_ERROR,"source marked as interlaced but codec profile is progressive\n");
        sc->aspect_ratio=wide?(AVRational){16,9}:(AVRational){4,3}; sc->interlaced=fields;
        sc->container_ul=&mxf_dv_uls[index-1].container_ul; sc->codec_ul=&mxf_dv_uls[index-1].codec_ul; sc->frame_size=pkt->size;
    }
    return (int)status;
}
static int mxfi_mpeg2(AVFormatContext *s,AVStream *st,AVPacket *pkt,MXFIndexEntry *e)
{
    MXFInspect j={s,st,pkt}; MXFStreamContext *sc=st->priv_data; uint64_t status,index,flags,temporal;
    av_assert0(vive_mxfi_mpeg2(pkt->data,(size_t)pkt->size+AV_INPUT_BUFFER_PADDING_SIZE,pkt->size,(uintptr_t)&j,IS_D10(s),e->flags,e->temporal_ref,&status,&index,&flags,&temporal));
    e->flags=flags; e->temporal_ref=temporal;
    if (status==2) { av_log(s,AV_LOG_ERROR,"error parsing mpeg2 frame\n"); return 0; }
    if (index) { sc->codec_ul=&mxf_mpeg2_codec_uls[index]; sc->picture_descriptor_key=&mxf_mpegvideo_descriptor_key; }
    return status;
}
static int mxfi_h264(AVFormatContext *s,AVStream *st,AVPacket *pkt,MXFIndexEntry *e)
{
    MXFInspect j={s,st,pkt}; MXFContext *m=s->priv_data; MXFStreamContext *sc=st->priv_data; uint64_t status,flags,index,broadcast;
    av_assert0(vive_mxfi_avc(pkt->data,pkt->size,(uintptr_t)&j,m->header_written,e->flags,st->codecpar->field_order==AV_FIELD_PROGRESSIVE,FF_ARRAY_ELEMS(mxf_h264_codec_uls),&status,&flags,&index,&broadcast));
    e->flags=flags;
    if (status!=1) { av_log(s,AV_LOG_ERROR,status==2?"error parsing sps\n":"h264 profile not supported\n"); return 0; }
    if (index) {
        sc->codec_ul=&mxf_h264_codec_uls[index-1].uid;
        if (broadcast) {
            m->cbr_index=1; sc->frame_size=pkt->size;
            if (sc->interlaced) sc->field_dominance=1;
            sc->picture_descriptor_key=&mxf_mpegvideo_descriptor_key;
        } else sc->sub_descriptor=AVCSubDescriptor;
    }
    return 1;
}
static int mxfi_ffv1(AVFormatContext *s,AVStream *st,AVPacket *pkt)
{
    MXFInspect j={s,st,pkt}; MXFContext *m=s->priv_data; MXFStreamContext *sc=st->priv_data; uint64_t status,v;
    int config=!!st->codecpar->extradata;
    uint8_t *src=config?st->codecpar->extradata:pkt->data;
    size_t size=config?st->codecpar->extradata_size:pkt->size;
    uint8_t work[49+512];
    sc->frame_size=pkt->size;
    av_assert0(vive_mxfi_ffv1(src,size+AV_INPUT_BUFFER_PADDING_SIZE,size,m->header_written,config,work,sizeof(work),(uint32_t)AVERROR_INVALIDDATA,(uintptr_t)&j,&status,&v));
    av_assert0(status!=2);
    if (!status) av_log(s,AV_LOG_ERROR,"unsupported ffv1 version %d\n",(int)v);
    return status;
}
static int mxfi_jpeg2000(AVFormatContext *s,AVStream *st,AVPacket *pkt)
{
    MXFContext *m=s->priv_data; MXFStreamContext *sc=st->priv_data; uint64_t stage;
    const AVPixFmtDescriptor *pix=av_pix_fmt_desc_get(st->codecpar->format);
    av_assert0(vive_mxfi_jpeg2000(pkt->data,(size_t)pkt->size+AV_INPUT_BUFFER_PADDING_SIZE,pkt->size,m->header_written,pix?pix->nb_components:0,(uint8_t *)&sc->j2k_info,sizeof(sc->j2k_info),HAVE_BIGENDIAN,&stage));
    if (stage && stage<4) {
        static const char *const error[]={NULL,"Mandatory SOC marker is not present","Mandatory SIZ marker is not present","Incoherence about components image number."};
        av_log(s,AV_LOG_ERROR,"%s\n",error[stage]); return AVERROR_INVALIDDATA;
    }
    if (stage==4) { sc->frame_size=pkt->size; sc->sub_descriptor=JPEG2000SubDescriptor; }
    return 1;
}
