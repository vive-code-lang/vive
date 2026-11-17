/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "alac_exports.h"
#include "libavutil/intreadwrite.h"

typedef struct {
    AVClass *class;
    unsigned max_samples,depth,mult,initial,rice;
    int channels,direct_output,extra_bit_bug;
    int32_t *errors[2],*scratch[2],*extra[2];
} ALACContext;

typedef struct {
    AVCodecContext *ctx;
    ALACContext *s;
    const AVPacket *packet;
    AVFrame *frame;
    int *got;
    size_t physical;
    uint64_t channels,index,count,bps,extra,field_width;
    uint8_t params[40],coeffs[128];
} ALACJob;

typedef struct { uint8_t *data; size_t bytes; } ALACSpan;
static ALACJob *alac_job(uint64_t v){return (void *)(uintptr_t)v;}

static ALACSpan frame_plane(ALACJob *j,unsigned ch)
{
    AVFrame *f=j->frame;
    if(!f->extended_data)return (ALACSpan){0};
    uint8_t *p=f->extended_data[j->index+ch];
    AVBufferRef *b=av_frame_get_plane_buffer(f,j->index+ch);
    if(!p || !b)return (ALACSpan){0};
    uintptr_t off=(uintptr_t)p-(uintptr_t)b->data;
    if(off>b->size)return (ALACSpan){0};
    size_t n=FFMIN(b->size-off,(size_t)f->linesize[0]);
    return (ALACSpan){p,n};
}

static ALACSpan scratch_plane(ALACJob *j,unsigned ch)
{
    if(ch>=j->channels)return (ALACSpan){0};
    if(j->s->direct_output)return frame_plane(j,ch);
    return (ALACSpan){(uint8_t *)j->s->scratch[ch],(size_t)j->s->max_samples*4+AV_INPUT_BUFFER_PADDING_SIZE};
}
static ALACSpan extra_plane(ALACJob *j,unsigned ch)
{
    if(ch>=j->channels)return (ALACSpan){0};
    size_t n=(size_t)j->s->max_samples*4+AV_INPUT_BUFFER_PADDING_SIZE;
    return (ALACSpan){(uint8_t *)j->s->extra[ch],n};
}
static size_t packet_span(const AVPacket *p)
{
    if(p->size<0 || !p->data)return 0;
    if(!p->buf)return (size_t)p->size+AV_INPUT_BUFFER_PADDING_SIZE;
    uintptr_t off=(uintptr_t)p->data-(uintptr_t)p->buf->data;
    return off<=p->buf->size?p->buf->size-off:0;
}

bool ff_vive_alac_setup(uint64_t raw,uint64_t *channels,uint64_t *depth,uint64_t *maximum,uint64_t *status)
{
    ALACJob *j=alac_job(raw);ALACContext *s=j->s;AVCodecContext *c=j->ctx;
    uint8_t layout[40];uint64_t format,why,note;
    if(!vive_alac_cookie(c->extradata,c->extradata_size,layout,sizeof(layout),c->ch_layout.nb_channels,AV_SAMPLE_FMT_S16P,AV_SAMPLE_FMT_S32P,&format,&why,&note))return false;
    unsigned phase=AV_RL32(layout+32);
    s->max_samples=AV_RL32(layout);
    if(phase){
        s->depth=AV_RL32(layout+4);s->mult=AV_RL32(layout+8);s->initial=AV_RL32(layout+12);
        s->rice=AV_RL32(layout+16);s->channels=AV_RL32(layout+20);
    }
    if(phase==2){
        c->sample_fmt=format;
        c->bits_per_raw_sample=s->depth;c->sample_rate=(int32_t)AV_RL32(layout+24);
        s->channels=AV_RL32(layout+28);
        if(AV_RL32(layout+36))av_log(c,AV_LOG_WARNING,"Invalid channel count\n");
    }
    *status=0;
    switch(why){
    case 1:av_log(c,AV_LOG_ERROR,"extradata is too small\n");*status=AVERROR_INVALIDDATA;break;
    case 2:av_log(c,AV_LOG_ERROR,"max samples per frame invalid: %"PRIu32"\n",(uint32_t)note);
           av_log(c,AV_LOG_ERROR,"set_info failed\n");*status=AVERROR_INVALIDDATA;break;
    case 3:avpriv_request_sample(c,"Sample depth %d",(int)note);*status=AVERROR_PATCHWELCOME;break;
    case 4:*status=AVERROR(EINVAL);break;
    case 5:avpriv_report_missing_feature(c,"Channel count %d",(int)note);*status=AVERROR_PATCHWELCOME;break;
    default:av_channel_layout_uninit(&c->ch_layout);c->ch_layout=ff_alac_ch_layouts[s->channels-1];break;
    }
    *channels=s->channels;*depth=s->depth;*maximum=s->max_samples;return true;
}

static int32_t **slot(ALACContext *s,unsigned ch,unsigned kind)
{
    if(!kind)return &s->errors[ch];
    return kind==1?&s->scratch[ch]:&s->extra[ch];
}
bool ff_vive_alac_allocate(uint64_t raw,uint64_t ch,uint64_t kind,uint64_t bytes,uint64_t *code)
{
    int32_t **p=slot(alac_job(raw)->s,ch,kind);*p=av_malloc(bytes);
    *code=*p?0:AVERROR(ENOMEM);return true;
}
bool ff_vive_alac_direct(uint64_t raw,uint64_t value){alac_job(raw)->s->direct_output=value;return true;}
bool ff_vive_alac_alloc_error(uint64_t raw)
{
    av_log(alac_job(raw)->ctx,AV_LOG_ERROR,"Error allocating buffers\n");return true;
}
bool ff_vive_alac_free(uint64_t raw,uint64_t ch,uint64_t kind)
{
    av_freep(slot(alac_job(raw)->s,ch,kind));return true;
}

bool ff_vive_alac_tag(uint64_t raw,uint64_t pos,uint64_t limit,uint64_t ch,uint64_t *next,uint64_t *action,
                      uint64_t *count,uint64_t *index,uint64_t *code)
{
    ALACJob *j=alac_job(raw);uint64_t why,note;
    if(!vive_alac_element(j->packet->data,j->physical,(const uint8_t *)ff_alac_channel_layout_offsets,
                          sizeof(ff_alac_channel_layout_offsets),pos,limit,j->s->channels,ch,next,action,count,index,&why,&note))return false;
    *code=0;
    if(why==1){avpriv_report_missing_feature(j->ctx,"Syntax element %d",(int)note);*code=AVERROR_PATCHWELCOME;}
    if(why==2){av_log(j->ctx,AV_LOG_ERROR,"invalid element channel count\n");*code=AVERROR_INVALIDDATA;}
    return true;
}
bool ff_vive_alac_prefix(uint64_t raw,uint64_t pos,uint64_t limit,uint64_t ch,uint64_t index,uint64_t previous,
                         uint64_t *next,uint64_t *count,uint64_t *extra,uint64_t *compressed,uint64_t *code)
{
    ALACJob *j=alac_job(raw);uint64_t why,note;
    j->channels=ch;j->index=index;
    if(!vive_alac_prefix(j->packet->data,j->physical,pos,limit,ch,j->s->depth,j->s->max_samples,previous,next,count,
                          extra,&j->bps,compressed,&j->field_width,&why,&note))return false;
    j->count=*count;j->extra=*extra;*code=why?AVERROR_INVALIDDATA:0;
    if(why==2){avpriv_report_missing_feature(j->ctx,"bps %d",(int)note);*code=AVERROR_PATCHWELCOME;}
    if(why==3)av_log(j->ctx,AV_LOG_ERROR,"invalid samples per frame: %"PRIu32"\n",(uint32_t)note);
    if(why==4)av_log(j->ctx,AV_LOG_ERROR,"sample count mismatch: %"PRIu32" != %d\n",(uint32_t)note,(int)previous);
    return true;
}
bool ff_vive_alac_acquire(uint64_t raw,uint64_t count,uint64_t *code)
{
    ALACJob *j=alac_job(raw);j->frame->nb_samples=count;*code=ff_thread_get_buffer(j->ctx,j->frame,0);return true;
}
bool ff_vive_alac_description(uint64_t raw,uint64_t pos,uint64_t limit,uint64_t *next,uint64_t *code)
{
    ALACJob *j=alac_job(raw);uint64_t why;size_t n=sizeof(j->coeffs);
    if(!vive_alac_describe(j->packet->data,j->physical,j->params,sizeof(j->params),j->coeffs,n,pos,limit,j->channels,j->s->max_samples,
                           j->s->rice,next,&why))return false;
    *code=why?AVERROR_INVALIDDATA:0;
    if(why==2){avpriv_request_sample(j->ctx,"Compression with rice limit 0");*code=AVERROR(ENOSYS);}
    return true;
}
static bool unpack_fields(ALACJob *j,ALACSpan l,ALACSpan r,uint64_t pos,uint64_t limit,
                          uint64_t signed_fields,uint64_t *next,uint64_t *code)
{
    uint64_t why;
    if(!vive_alac_unpack(j->packet->data,j->physical,l.data,l.bytes,r.data,r.bytes,pos,limit,j->channels,j->count,
                         j->field_width,signed_fields,next,&why))return false;
    *code=why?AVERROR_INVALIDDATA:0;return true;
}
bool ff_vive_alac_unpack_pcm(uint64_t raw,uint64_t pos,uint64_t limit,uint64_t signed_fields,uint64_t *next,uint64_t *code)
{
    ALACJob *j=alac_job(raw);
    return unpack_fields(j,scratch_plane(j,0),scratch_plane(j,1),pos,limit,signed_fields,next,code);
}
bool ff_vive_alac_unpack_extra(uint64_t raw,uint64_t pos,uint64_t limit,uint64_t signed_fields,uint64_t *next,uint64_t *code)
{
    ALACJob *j=alac_job(raw);
    return unpack_fields(j,extra_plane(j,0),extra_plane(j,1),pos,limit,signed_fields,next,code);
}
bool ff_vive_alac_channel(uint64_t raw,uint64_t ch,uint64_t pos,uint64_t limit,uint64_t *next,uint64_t *code)
{
    ALACJob *j=alac_job(raw);ALACSpan samples=scratch_plane(j,ch);uint64_t why,run,idx,unknown;
    size_t n=(size_t)j->s->max_samples*4;
    if(!vive_alac_channel(j->packet->data,j->physical,j->params,sizeof(j->params),(uint8_t *)j->s->errors[ch],n,samples.data,samples.bytes,
                           j->coeffs+ch*64,64,pos,limit,ch,j->count,j->bps,j->s->mult,j->s->initial,j->s->rice,
                           next,&why,&run,&idx,&unknown))return false;
    if(run)av_log(j->ctx,AV_LOG_ERROR,"invalid zero block size of %d %d %d\n",(int)run,(int)j->count,(int)idx);
    if(unknown)av_log(j->ctx,AV_LOG_WARNING,"unknown prediction type: %i\n",(int)unknown);
    *code=why?AVERROR_INVALIDDATA:0;return true;
}
bool ff_vive_alac_finish(uint64_t raw)
{
    ALACJob *j=alac_job(raw);ALACSpan l=scratch_plane(j,0),r=scratch_plane(j,1),el=extra_plane(j,0),er=extra_plane(j,1);
    return vive_alac_post(l.data,l.bytes,r.data,r.bytes,el.data,el.bytes,er.data,er.bytes,j->count,j->channels,
                          j->extra,AV_RL32(j->params),AV_RL32(j->params+4),j->s->extra_bit_bug);
}
bool ff_vive_alac_scale(uint64_t raw,uint64_t ch)
{
    ALACJob *j=alac_job(raw);ALACSpan f=frame_plane(j,ch),s={0};
    if(!j->s->direct_output)s=scratch_plane(j,ch);
    return vive_alac_scale(s.data,s.bytes,f.data,f.bytes,j->count,j->s->depth,HAVE_BIGENDIAN);
}
bool ff_vive_alac_missing_end(uint64_t raw)
{
    av_log(alac_job(raw)->ctx,AV_LOG_ERROR,"no end tag found. incomplete packet.\n");return true;
}
bool ff_vive_alac_remaining(uint64_t raw,uint64_t bits)
{
    av_log(alac_job(raw)->ctx,AV_LOG_ERROR,"Error : %d bits left\n",(int)bits);return true;
}
bool ff_vive_alac_incomplete(uint64_t raw)
{
    av_log(alac_job(raw)->ctx,AV_LOG_WARNING,"Failed to decode all channels\n");return true;
}
bool ff_vive_alac_publish(uint64_t raw){*alac_job(raw)->got=1;return true;}

static av_cold int alac_decode_init(AVCodecContext *ctx)
{
    ALACJob j={.ctx=ctx,.s=ctx->priv_data};uint64_t rc;
    return vive_alac_init((uintptr_t)&j,AV_INPUT_BUFFER_PADDING_SIZE,AVERROR_EXTERNAL,&rc)?(int)(int64_t)rc:AVERROR_EXTERNAL;
}
static int alac_decode_frame(AVCodecContext *ctx,AVFrame *f,int *got,AVPacket *p)
{
    ALACJob j={.ctx=ctx,.s=ctx->priv_data,.packet=p,.frame=f,.got=got,.physical=packet_span(p)};uint64_t rc;
    return vive_alac_receive((uintptr_t)&j,p->size,!!p->data,j.s->channels,AVERROR_INVALIDDATA,AVERROR_EXTERNAL,&rc)?(int)(int64_t)rc:AVERROR_EXTERNAL;
}
static av_cold int alac_decode_close(AVCodecContext *ctx)
{
    ALACJob j={.ctx=ctx,.s=ctx->priv_data};
    return vive_alac_close((uintptr_t)&j,j.s->channels,j.s->direct_output)?0:AVERROR_EXTERNAL;
}
